// Resolve variables to (how many Envs up, which slot), so evaluating them doesn't hash the name in
// every Env on the way up. This happens right before evaluating, against the Env the code will be
// evaluated in (see parse_and_resolve_in), so every variable can be resolved, including the top
// level's and builtins.
//
// Scoping is strict: a name declared anywhere in a scope means that scope's variable throughout
// it, and using it before the declaration has run is an error. We reject that here when it's
// visible in the source order (outside a lambda, which might be called later), and at runtime
// otherwise (e.g. conditional declarations). Envs inside the code have fixed layouts, so this has
// to find every declaration in a scope; that's why import is resolved here, by splicing the file
// in.
//
// The outermost scope is the live Env the code is evaluated in (or for eval, a new scope inside
// it). If that's the root Env, we make empty slots in it for everything the code declares at its
// top level. Using a name that isn't declared anywhere (in the code or the Envs it's evaluated in)
// is an error, even in a REPL, where a later line might have declared it.
//
// The other thing that has to stay in sync with eval.rs is which nodes create Envs, and which of
// their parts are evaluated in them:
//
// - Lambda: the params and body, in a new Env per call
// - For: each iteration's pattern, later iterations and guards, and the body, in a new Env per
//   element; the first iteratee and the `into` are outside
// - While: the condition and body, in a new Env per iteration
// - Switch: each case's pattern and body, in a new Env per case tried; the scrutinee is outside
// - Try: the catch pattern and body, in a new Env; the try body is outside
//
// Within an Env, code outside lambdas runs in source order, except that an assignment's RHS runs
// before its declarations take effect. That's what the "declared so far" check relies on.

use std::collections::{HashMap, HashSet};

use crate::core::*;
use crate::lex::CodeLoc;
use crate::rc::*;

struct Scope {
    // what the code declares in this scope -> its slot. For a scope inside the code, whose Envs
    // don't exist yet, this is the layout they'll get when created.
    slots: HashMap<String, usize>,
    // whether this is the live scope: the outermost scope we track, which is the existing Env the
    // code is being resolved for (beyond it, outside() looks through that Env's parents). That Env
    // can also have variables the code doesn't declare (builtins, earlier REPL lines), and some of
    // the code's own can already be filled (a REPL line redeclaring one).
    live: bool,
    // what's been declared so far in the rewriting pass, which goes in source order, for rejecting
    // uses before declarations
    declared: HashSet<String>,
    // whether this is a lambda's scope, whose code can run after its outer scopes' later code
    lambda: bool,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct ResolveOptions {
    // print warnings about things that look wrong
    pub warn: bool,
}

// What a scope declares, in order of first declaration; slots[name] is name's index in names.
#[derive(Default)]
struct Collected {
    names: Vec<String>,
    slots: HashMap<String, usize>,
}

// The code gets resolved in passes. Each scope gets two: collecting everything it declares, then
// rewriting names into SlotRefs. Then, if there's anything to optimize, the whole code gets one
// more, which can use everything rewriting found out about it.
enum Pass {
    // holding what's been collected
    Collecting(Collected),
    Rewriting,
    Optimizing,
}

impl Collected {
    fn add(&mut self, name: &str) {
        if !self.slots.contains_key(name) {
            self.slots.insert(name.to_string(), self.names.len());
            self.names.push(name.to_string());
        }
    }
}

struct Resolver {
    env: REnv,
    opts: ResolveOptions,
    // scopes we're inside, innermost last
    scopes: Vec<Scope>,
    pass: Pass,
    // declarations in the current statement, which take effect after its RHS
    pending: Vec<String>,
    // the files we're inside, to catch import cycles
    imports: Vec<Rc<String>>,
    // where we are, for errors
    loc: (CodeLoc, CodeLoc),
    error: Option<ParseError>,
    // whether the expr we're about to resolve is somewhere an underscore makes sense
    underscore_ok: bool,
    // Whether to inline builtins in the optimizing pass: replace reads of variables the root Env
    // already had filled before this code (builtins, argv, __file__) with their values, unless the
    // code assigns to them anywhere. Off when the root Env allows redeclaration (the REPL), where
    // a later line could assign to one; eval assigning to one won't update code that inlined it.
    inline_builtins: bool,
    // what the code assigns to (rather than declares) in the live Env, found while rewriting
    assigned: HashSet<String>,
}

impl Resolver {
    fn new(env: &REnv, expr: &LocExpr) -> Resolver {
        Resolver {
            env: Rc::clone(env),
            opts: ResolveOptions::default(),
            scopes: Vec::new(),
            pass: Pass::Rewriting,
            pending: Vec::new(),
            imports: Vec::new(),
            loc: (expr.start, expr.end),
            error: None,
            underscore_ok: false,
            inline_builtins: false,
            assigned: HashSet::new(),
        }
    }

    // Err if anything so far has failed
    fn check(&mut self) -> Result<(), ParseError> {
        match self.error.take() {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
}

// Resolve code to be evaluated directly in env.
pub fn resolve(env: &REnv, expr: &mut LocExpr, opts: ResolveOptions) -> Result<(), ParseError> {
    let mut r = Resolver::new(env, expr);
    r.opts = opts;
    r.inline_builtins = match cell_try_borrow(env) {
        Ok(e) => e.parent.is_err() && !e.allow_redeclaration,
        Err(_) => false,
    };
    // collecting pass over the top level, like scope() but for the live Env
    let declares = r.collect(|r| r.expr(expr)).names;
    r.check()?;
    let slots = r.make_room(&declares);
    r.check()?;
    // rewriting pass, now that the live Env has slots for everything the top level declares
    r.scopes.push(Scope {
        slots,
        live: true,
        declared: HashSet::new(),
        lambda: false,
    });
    r.expr(expr);
    r.check()?;
    if r.inline_builtins {
        r.pass = Pass::Optimizing;
        r.expr(expr);
    }
    r.check()
}

// Resolve code to be evaluated in a new Env whose parent is env (which is what eval does, so
// what it declares stays inside it), and return that Env's layout.
pub fn resolve_in_new_scope(env: &REnv, expr: &mut LocExpr) -> Result<SlotLayout, ParseError> {
    let mut r = Resolver::new(env, expr);
    r.scopes.push(Scope {
        slots: HashMap::new(),
        live: true,
        declared: HashSet::new(),
        lambda: false,
    });
    let layout = r.scope(false, |r| r.expr(expr));
    r.check()?;
    Ok(layout.unwrap())
}

impl Resolver {
    // Only during the rewriting pass, which visits everything exactly once.
    fn warning_at(&self, msg: String, start: CodeLoc, end: CodeLoc) {
        if self.opts.warn && matches!(self.pass, Pass::Rewriting) {
            let file = match self.imports.last() {
                Some(path) => format!("{}:", path),
                None => String::new(),
            };
            eprintln!(
                "\x1b[1;33mWARNING\x1b[0;33m: {} (at {}{})\x1b[0m",
                msg,
                file,
                FmtCodeLocRange(&start, &end)
            );
        }
    }

    fn warning(&self, msg: String) {
        self.warning_at(msg, self.loc.0, self.loc.1)
    }

    fn fail(&mut self, msg: String) {
        if self.error.is_none() {
            self.error = Some(ParseError::expr(msg, self.loc.0, self.loc.1));
        }
    }

    // make sure the live Env has slots for what the top level declares, and return them
    fn make_room(&mut self, names: &[String]) -> HashMap<String, usize> {
        let mut slots = HashMap::new();
        let live = Rc::clone(&self.env);
        let mut env = match cell_try_borrow_mut(&live) {
            Ok(e) => e,
            Err(_) => {
                self.fail(format!("BUG: resolving while the Env is borrowed"));
                return slots;
            }
        };
        for name in names {
            let slot = if env.parent.is_err() {
                env.reserve_root_slot(name)
            } else {
                match env.vars.get(name) {
                    Some(slot) => slot,
                    None => {
                        std::mem::drop(env);
                        self.fail(format!(
                            "Can't declare {:?} here: this scope's variables were fixed when it \
                             was parsed",
                            name
                        ));
                        return slots;
                    }
                }
            };
            slots.insert(name.clone(), slot);
        }
        slots
    }

    // the live Env's slot for name, and whether it's been declared
    fn live_slot(&mut self, name: &str) -> Option<(usize, bool)> {
        let live = Rc::clone(&self.env);
        match cell_try_borrow(&live) {
            Ok(env) => env.vars.get(name).map(|i| (i, env.slots[i].is_some())),
            Err(_) => {
                self.fail(format!("BUG: resolving while the Env is borrowed"));
                None
            }
        }
    }

    // The value to inline for a read of r, if it's a builtin (see inline_builtins). This is what
    // makes constant folding safe: an operator that's still a Slot might not be the builtin.
    fn builtin(&self, r: &SlotRef) -> Option<Obj> {
        if !matches!(self.pass, Pass::Optimizing)
            || !self.inline_builtins
            || r.depth != self.scopes.len() - 1
            || self.scopes[0].slots.contains_key(&*r.name)
            || self.assigned.contains(&*r.name)
        {
            return None;
        }
        let env = cell_try_borrow(&self.env).ok()?;
        let (_, v) = env.slots.get(r.slot)?.as_ref()?;
        Some(cell_try_borrow(v).ok()?.clone())
    }

    // Replace e with its value if it's made of constants (see fold_arithmetic etc. in core.rs).
    fn fold(&self, e: &mut LocExpr) {
        let v = match &e.expr {
            Expr::List(xs) => fold_list(xs),
            Expr::Dict(def, xs) => fold_dict(def, xs),
            Expr::Call(..) | Expr::Chain(..) => fold_arithmetic(&self.env, e),
            _ => None,
        };
        if let Some(v) = v {
            e.expr = Expr::Frozen(v);
        }
    }

    // " Did you mean ...?" with the closest name in scope, for a name that isn't
    fn suggestion(&self, name: &str) -> String {
        let mut names: Vec<String> = Vec::new();
        for s in &self.scopes {
            names.extend(s.slots.keys().cloned());
        }
        let mut env = Some(Rc::clone(&self.env));
        while let Some(e) = env {
            env = match cell_try_borrow(&e) {
                Ok(e) => {
                    names.extend(e.vars.names().map(str::to_string));
                    e.parent.as_ref().ok().map(Rc::clone)
                }
                Err(_) => None,
            };
        }
        match names
            .iter()
            .min_by_key(|k| fast_edit_distance(k.as_bytes(), name.as_bytes()))
        {
            Some(k) => format!(" Did you mean: {:?}?", k),
            None => String::new(),
        }
    }

    // name isn't in any scope in the code, so look in the Envs above the live one, and if it's
    // not anywhere, it's an error
    fn outside(&mut self, name: &str) -> Option<SlotRef> {
        let mut depth = self.scopes.len() - 1;
        let mut env = Rc::clone(&self.env);
        loop {
            let parent = match cell_try_borrow(&env) {
                Ok(e) => {
                    if let Some(slot) = e.vars.get(name) {
                        return Some(SlotRef {
                            name: Rc::new(name.to_string()),
                            depth,
                            slot,
                        });
                    }
                    match &e.parent {
                        Ok(p) => Rc::clone(p),
                        Err(_) => break,
                    }
                }
                Err(_) => {
                    self.fail(format!("BUG: resolving while an Env is borrowed"));
                    return None;
                }
            };
            env = parent;
            depth += 1;
        }
        let msg = format!("No such variable: {:?}.{}", name, self.suggestion(name));
        self.fail(msg);
        None
    }

    fn reference(&mut self, name: &str) -> Option<SlotRef> {
        if !matches!(self.pass, Pass::Rewriting) {
            return None;
        }
        let n = self.scopes.len();
        for i in (0..n).rev() {
            // the slot, and whether it's this scope's own variable that hasn't been declared yet
            let scope = &self.scopes[i];
            let (own, live) = (scope.slots.get(name).copied(), scope.live);
            let undeclared_so_far = !scope.declared.contains(name);
            let (slot, undeclared) = match own {
                // in the live Env, it might be filled already
                Some(slot) if live => (
                    slot,
                    undeclared_so_far && !self.live_slot(name).map_or(false, |(_, filled)| filled),
                ),
                Some(slot) => (slot, undeclared_so_far),
                None if live => match self.live_slot(name) {
                    Some((slot, _)) => (slot, false),
                    None => continue,
                },
                None => continue,
            };
            if undeclared && !self.scopes[i + 1..].iter().any(|s| s.lambda) {
                self.fail(format!(
                    "{} is used before it's declared (later in the same scope)",
                    name
                ));
            }
            return Some(SlotRef {
                name: Rc::new(name.to_string()),
                depth: n - 1 - i,
                slot,
            });
        }
        self.outside(name)
    }

    fn declaration(&mut self, name: &str) -> Option<SlotRef> {
        match &mut self.pass {
            Pass::Collecting(c) => {
                c.add(name);
                return None;
            }
            Pass::Rewriting => {}
            Pass::Optimizing => return None,
        }
        let slot = *self.scopes.last()?.slots.get(name)?;
        if self.opts.warn {
            let (outer, this) = self.scopes.split_at(self.scopes.len() - 1);
            let redeclared =
                this[0].declared.contains(name) || self.pending.iter().any(|p| p == name);
            let shadows = outer.iter().any(|s| s.slots.contains_key(name));
            if redeclared || shadows {
                self.warning(format!("rebinding variable: {}", name));
            }
        }
        self.pending.push(name.to_string());
        Some(SlotRef {
            name: Rc::new(name.to_string()),
            depth: 0,
            slot,
        })
    }

    // the declarations so far take effect
    fn commit(&mut self) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.declared.extend(self.pending.drain(..));
        } else {
            self.pending.clear();
        }
    }

    // Run a collecting pass over what f resolves, and return what it declares.
    fn collect(&mut self, f: impl FnOnce(&mut Self)) -> Collected {
        let outer = std::mem::replace(&mut self.pass, Pass::Collecting(Collected::default()));
        f(self);
        match std::mem::replace(&mut self.pass, outer) {
            Pass::Collecting(c) => c,
            _ => panic!("BUG: resolver pass changed while collecting"),
        }
    }

    // Resolve the parts of a node that run in a new Env. When rewriting, takes two passes:
    // collecting everything the scope declares (including later in it, so e.g. a closure can call
    // a function declared after it), then rewriting. Does nothing in an outer scope's collecting
    // pass, since declarations in here don't go there. When optimizing, the layout's already
    // there, and the scope is only tracked for depths.
    fn scope(&mut self, lambda: bool, mut f: impl FnMut(&mut Self)) -> Option<SlotLayout> {
        match self.pass {
            Pass::Collecting(_) => return None,
            Pass::Rewriting => {}
            Pass::Optimizing => {
                self.scopes.push(Scope {
                    slots: HashMap::new(),
                    live: false,
                    declared: HashSet::new(),
                    lambda,
                });
                f(self);
                self.scopes.pop();
                return None;
            }
        }
        let slots = self.collect(|r| f(r)).slots;
        let outer_pending = std::mem::take(&mut self.pending);
        self.scopes.push(Scope {
            slots,
            live: false,
            declared: HashSet::new(),
            lambda,
        });
        f(self);
        self.pending = outer_pending;
        Some(SlotLayout::new(self.scopes.pop().unwrap().slots))
    }

    // Read and parse an imported file. Its code is resolved as if it were written in place of
    // the import (so it's like C's #include, declarations and all).
    //
    // FIXME: this is relative to the working directory. We'd like it to be relative to the
    // importing file.
    fn load(&mut self, path: &Rc<String>) -> Option<ImportedFile> {
        if self.imports.iter().any(|p| p == path) {
            self.fail(format!("import cycle: {:?} imports itself", path));
            return None;
        }
        let source = match read_import_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                self.fail(format!("import {:?} failed: {}", path, e));
                return None;
            }
        };
        let body = match parse(&source) {
            Ok(Some(body)) => body,
            Ok(None) => LocExpr {
                start: self.loc.0,
                end: self.loc.1,
                expr: Expr::Null,
            },
            Err(e) => {
                self.fail(format!("in import {:?}: {}", path, e.render(&source)));
                return None;
            }
        };
        Some(ImportedFile {
            path: Rc::clone(path),
            source: Rc::new(source),
            body,
        })
    }

    fn imported(&mut self, f: &mut ImportedFile) {
        let had_error = self.error.is_some();
        self.imports.push(Rc::clone(&f.path));
        self.expr(&mut f.body);
        self.imports.pop();
        // errors in there have locations in its source
        if !had_error {
            if let Some(e) = self.error.take() {
                self.fail(format!("in import {:?}: {}", f.path, e.render(&f.source)));
            }
        }
    }

    fn ident(&mut self, id: &mut Ident, declaring: bool) {
        if let Ident::Ident(name) = id {
            let resolved = if declaring {
                self.declaration(name)
            } else {
                self.reference(name)
            };
            if let Some(r) = resolved {
                if !declaring && r.depth == self.scopes.len() - 1 {
                    self.assigned.insert(name.clone());
                }
                *id = Ident::Slot(r);
            }
        }
    }

    // Resolve the code in an Rc, which has to be the only reference to it: resolving can depend on
    // where the code is, so the parser never shares these, and nothing else can have them yet.
    fn rc<'a, T>(&mut self, e: &'a mut Rc<T>) -> Option<&'a mut T> {
        let r = Rc::get_mut(e);
        if r.is_none() {
            self.fail(format!("BUG: resolving code that's shared"));
        }
        r
    }

    fn opt(&mut self, e: &mut Option<Box<LocExpr>>) {
        if let Some(e) = e {
            self.expr(e)
        }
    }

    fn ios(&mut self, ios: &mut IndexOrSlice) {
        match ios {
            IndexOrSlice::Index(i) => self.expr_underscore_ok(i),
            IndexOrSlice::Slice(a, b) => {
                if let Some(a) = a {
                    self.expr_underscore_ok(a);
                }
                if let Some(b) = b {
                    self.expr_underscore_ok(b);
                }
            }
            IndexOrSlice::Symbol(_) => {}
        }
    }

    // declaring mirrors whether eval.rs's assign gets Some(type): true in patterns, and inside
    // annotations (which is what := is)
    fn lvalue(&mut self, lv: &mut Lvalue, declaring: bool) {
        match lv {
            Lvalue::Underscore | Lvalue::Literal(_) => {}
            Lvalue::IndexedIdent(id, ioses) => {
                for ios in ioses {
                    self.ios(ios);
                }
                self.ident(id, declaring);
            }
            Lvalue::Annotation(x, t) => {
                self.lvalue(x, true);
                if let Some(t) = t.as_mut().and_then(|t| self.rc(t)) {
                    self.expr(t);
                }
            }
            Lvalue::WithDefault(x, d) => {
                self.lvalue(x, declaring);
                if let Some(d) = self.rc(d) {
                    self.expr(d);
                }
            }
            Lvalue::CommaSeq(xs, _) => {
                for x in xs {
                    self.lvalue(x, declaring);
                }
            }
            Lvalue::Splat(x) => self.lvalue(x, declaring),
            Lvalue::Or(a, b) | Lvalue::And(a, b) => {
                self.lvalue(a, declaring);
                self.lvalue(b, declaring);
            }
            Lvalue::Destructure(f, args) => {
                self.expr(f);
                for x in args {
                    self.lvalue(x, declaring);
                }
            }
            Lvalue::ChainDestructure(x, ops) => {
                self.lvalue(x, declaring);
                for (op, x) in ops {
                    self.expr(op);
                    self.lvalue(x, declaring);
                }
            }
            Lvalue::Literally(e) => self.expr(e),
        }
    }

    // each iteration's Env contains all the later iterations and the body
    fn for_iterations(&mut self, its: &mut [ForIteration], body: &mut dyn FnMut(&mut Self)) {
        match its.split_first_mut() {
            None => body(self),
            Some((ForIteration::Guard(g), rest)) => {
                self.expr(g);
                self.for_iterations(rest, body);
            }
            Some((ForIteration::Iteration(_, pat, iteratee, layout), rest)) => {
                self.expr(iteratee);
                if let Some(l) = self.scope(false, |r| {
                    r.lvalue(pat, true);
                    r.commit();
                    r.for_iterations(rest, body);
                }) {
                    *layout = l;
                }
            }
        }
    }

    fn for_body(&mut self, its: &mut [ForIteration], body: &mut ForBody) {
        match body {
            ForBody::Execute(b) => self.for_iterations(its, &mut |r| r.expr(b)),
            ForBody::Yield(b, into) => {
                if let Some(into) = into {
                    self.expr(into);
                }
                self.for_iterations(its, &mut |r| r.expr(b));
            }
            ForBody::YieldItem(k, v, into) => {
                if let Some(into) = into {
                    self.expr(into);
                }
                self.for_iterations(its, &mut |r| {
                    r.expr(k);
                    r.expr(v);
                });
            }
        }
    }

    fn expr(&mut self, e: &mut LocExpr) {
        let underscore_ok = std::mem::take(&mut self.underscore_ok);
        let outer_loc = std::mem::replace(&mut self.loc, (e.start, e.end));
        self.expr_inner(e, underscore_ok);
        if matches!(self.pass, Pass::Optimizing) {
            // e's parts have been optimized, so if they're constants now, e might be too
            self.fold(e);
        }
        self.loc = outer_loc;
    }

    // where an underscore makes a section, like _ + 1 or f(_)
    fn expr_underscore_ok(&mut self, e: &mut LocExpr) {
        self.underscore_ok = true;
        self.expr(e);
    }

    fn expr_inner(&mut self, e: &mut LocExpr, underscore_ok: bool) {
        match &mut e.expr {
            Expr::Ident(name) => {
                if let Some(r) = self.reference(name) {
                    e.expr = Expr::Slot(r);
                }
            }
            Expr::Slot(r) => {
                if let Some(v) = self.builtin(r) {
                    e.expr = Expr::Frozen(v);
                }
            }
            Expr::Null
            | Expr::IntLit64(_)
            | Expr::IntLit(_)
            | Expr::RatLit(_)
            | Expr::FloatLit(_)
            | Expr::ImaginaryFloatLit(_)
            | Expr::StringLit(_)
            | Expr::BytesLit(_)
            | Expr::Symbol(_)
            | Expr::Backref(_)
            | Expr::Frozen(_)
            | Expr::Continue(_) => {}
            Expr::FormatString(parts) => {
                for part in parts {
                    if let Err((e, _)) = part {
                        self.expr(e);
                    }
                }
            }
            Expr::Underscore => {
                if !underscore_ok {
                    self.warning(format!("underscore outside a section"));
                }
            }
            Expr::Call(f, args, _) => {
                self.expr_underscore_ok(f);
                for a in args {
                    self.expr_underscore_ok(a);
                }
            }
            Expr::SymbolAccess(e, _) => self.expr(e),
            Expr::List(xs) => {
                for x in xs {
                    self.expr_underscore_ok(x);
                }
            }
            Expr::CommaSeq(xs) => {
                for x in xs {
                    self.expr(x);
                }
            }
            Expr::Dict(def, pairs) => {
                self.opt(def);
                for (k, v) in pairs {
                    self.expr(k);
                    self.opt(v);
                }
            }
            Expr::Index(x, ios) => {
                self.expr_underscore_ok(x);
                self.ios(ios);
            }
            Expr::Update(x, pairs) => {
                self.expr_underscore_ok(x);
                for (k, v) in pairs {
                    self.expr(k);
                    self.expr(v);
                }
            }
            Expr::Chain(x, ops) => {
                self.expr_underscore_ok(x);
                for (op, y) in ops {
                    self.expr(op);
                    self.expr_underscore_ok(y);
                }
            }
            Expr::And(a, b) | Expr::Or(a, b) | Expr::Coalesce(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            Expr::Annotation(x, t) => {
                self.expr(x);
                if let Some(t) = t.as_mut().and_then(|t| self.rc(t)) {
                    self.expr(t);
                }
            }
            Expr::Consume(lv) | Expr::Pop(lv) | Expr::Remove(lv) => {
                self.lvalue(lv, false);
                self.commit();
            }
            Expr::Swap(a, b) => {
                self.lvalue(a, false);
                self.lvalue(b, false);
                self.commit();
            }
            Expr::Assign(_, lv, rhs) => {
                self.lvalue(lv, false);
                self.expr(rhs);
                self.commit();
            }
            Expr::OpAssign(_, lv, op, rhs) => {
                self.lvalue(lv, false);
                self.expr(op);
                self.expr(rhs);
                self.commit();
            }
            Expr::If(c, a, b) => {
                self.expr(c);
                self.expr(a);
                self.opt(b);
            }
            Expr::For(its, body) => {
                if let ForBody::Yield(
                    LocExpr {
                        expr: Expr::Sequence(_, true),
                        ..
                    },
                    _,
                ) = &**body
                {
                    self.warning(format!("for loop yields semicolon-terminated sequence"));
                }
                self.for_body(its, body);
            }
            Expr::While(cond, body, layout) => {
                if let Some(l) = self.scope(false, |r| {
                    r.expr(cond);
                    r.expr(body);
                }) {
                    *layout = l;
                }
            }
            Expr::Switch(scrutinee, cases) => {
                let mut seen = HashSet::new();
                for (pat, body, _) in cases.iter() {
                    for t in to_archetypes(pat) {
                        if seen.contains(&LvalueArchetype::Anything) {
                            self.warning_at(
                                format!("unreachable pattern in switch after a catch-all pattern"),
                                body.start,
                                body.end,
                            );
                        } else if !seen.insert(t) {
                            self.warning_at(
                                format!("unreachable pattern in switch, already saw same pattern"),
                                body.start,
                                body.end,
                            );
                        }
                    }
                }
                self.expr(scrutinee);
                for (pat, body, layout) in cases {
                    if let Some(l) = self.scope(false, |r| {
                        r.lvalue(pat, true);
                        r.commit();
                        r.expr(body);
                    }) {
                        *layout = l;
                    }
                }
            }
            Expr::Try(body, pat, catcher, layout) => {
                self.expr(body);
                if let Some(l) = self.scope(false, |r| {
                    r.lvalue(pat, true);
                    r.commit();
                    r.expr(catcher);
                }) {
                    *layout = l;
                }
            }
            Expr::Break(_, e) | Expr::Return(e) => self.opt(e),
            Expr::Throw(e) | Expr::Freeze(e) | Expr::Literally(e) => self.expr(e),
            Expr::Import(path) => {
                let path = Rc::clone(path);
                if let Some(f) = self.load(&path) {
                    e.expr = Expr::Imported(Box::new(f));
                    if let Expr::Imported(f) = &mut e.expr {
                        self.imported(f);
                    }
                }
            }
            Expr::Imported(f) => self.imported(f),
            Expr::Splat(e) => self.expr(e),
            Expr::Sequence(xs, _) => {
                for x in xs {
                    self.expr(x);
                }
            }
            Expr::Struct(_, fields, ids) => {
                // the defaults are evaluated first
                for (_, def) in fields.iter_mut() {
                    self.opt(def);
                }
                for id in ids {
                    self.ident(id, true);
                }
                self.commit();
            }
            Expr::Lambda(params, body) => {
                let (Some(LambdaParams { lvalues, layout }), Some(body)) =
                    (self.rc(params), self.rc(body))
                else {
                    return;
                };
                if let Some(l) = self.scope(true, |r| {
                    for p in lvalues.iter_mut() {
                        r.lvalue(p, true);
                    }
                    r.commit();
                    r.expr(body);
                }) {
                    *layout = l;
                }
            }
            // 🐉 syntax for the internal stack. These evaluate everything in the current Env...
            Expr::InternalPop | Expr::InternalPeek(_) => {}
            Expr::InternalFrame(e) | Expr::InternalPush(e) | Expr::InternalCall(_, e) => {
                self.expr(e)
            }
            Expr::InternalWhile(a, b) | Expr::InternalFor(a, b) => {
                self.expr(a);
                self.expr(b);
            }
            // ...including an InternalLambda's body, which really runs in whatever Env calls it, but
            // we resolve it as if it were written inline. So it only works when called from the
            // Env it's written in, and anywhere else it'll find the wrong variables (or a BUG
            // error).
            Expr::InternalLambda(caps, _, body) => {
                if let Some(caps) = self.rc(caps) {
                    for c in caps {
                        self.expr(c);
                    }
                }
                if let Some(body) = self.rc(body) {
                    self.expr(body);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{simple_env, simple_eval};

    // code resolved like a script, or its last expression if it's a sequence
    fn resolved(code: &str) -> Expr {
        let env = simple_env();
        match parse_and_resolve_in(&env, code).unwrap().unwrap().expr {
            Expr::Sequence(mut xs, _) => xs.pop().unwrap().expr,
            e => e,
        }
    }

    fn assert_folds(code: &str, value: &str) {
        match resolved(code) {
            Expr::Frozen(x) => assert_eq!(x, simple_eval(value), "{}", code),
            e => panic!("{} wasn't folded: {:?}", code, e),
        }
    }

    fn assert_not_folded(code: &str) {
        if let Expr::Frozen(x) = resolved(code) {
            panic!("{} was folded to {}", code, x);
        }
    }

    #[test]
    fn folds_constants() {
        assert_folds("-1", "0 - 1");
        assert_folds("[1, -2, 'a']", "[1, 0 - 2, 'a']");
        assert_folds("{1: [-2], 3}", "{1: [0 - 2], 3: null}");
        assert_folds("1/2 + 1", "3/2");
        assert_folds("7 % 3", "1");
        assert_folds("1 + 2 * 3 - 4", "3");
        assert_folds("2^20 - 1", "1048575");
        assert_folds("2^20 + 2^10 + 1", "1049601");
        assert_folds("1 << 20 | 1 << 10 | 1", "1049601");
        // inside out
        assert_folds("2^(3^2)", "512");
        assert_folds("[2^(1 + 1)]", "[4]");
    }

    #[test]
    fn doesnt_fold() {
        // not constants
        assert_not_folded("x := 1; x + 1");
        assert_not_folded("[1, ...[2]]");
        // not pure arithmetic on numbers
        assert_not_folded("max(1, 2)");
        assert_not_folded("+(1)");
        // not the builtin
        assert_not_folded("(+) = \\a, b -> 9; 1 + 2");
        // errors, which should happen at runtime
        assert_not_folded("-'a'");
        assert_not_folded("5 % 0");
        assert_not_folded("0 ^ (-1)");
        // adjacent ^, <<, >>, whose operands the guard can't see
        assert_not_folded("2^3^2");
        assert_not_folded("1 << 3 >> 1");
        // too big
        assert_not_folded("3^(10^9)");
        assert_not_folded("1 << (10^12)");
        assert_not_folded("1 + 3^(10^9) + 2^2");
    }
}
