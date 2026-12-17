extern crate noulith;
use noulith::Env;
use noulith::Obj;
use noulith::Rc;
use noulith::RefCell;
use noulith::simple_eval;
use noulith::{evaluate, parse_and_resolve_in};
use num::bigint::BigInt;

fn i(n: i64) -> Obj {
    Obj::i64(n)
}

#[test]
fn demos() {
    // unoptimized stack frames are so large that this overflows the default 2MB test thread
    std::thread::Builder::new()
        .stack_size(16 << 20)
        .spawn(|| {
            assert_eq!(
                simple_eval("fact := \\n -> if (n == 0) 1 else n * fact(n - 1); fact 10"),
                i(3628800)
            );
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(
        simple_eval(
            "(for (x <- 1 to 15) yield (o := ''; for (f, s <- [[3, 'Fizz'], [5, 'Buzz']]) if (x % f == 0) o $= s; if (o == '') x else o)) join ';'"
        ),
        Obj::from("1;2;Fizz;4;Buzz;Fizz;7;8;Fizz;Buzz;11;Fizz;13;14;FizzBuzz")
    );
}

#[test]
fn quick_operators() {
    assert_eq!(simple_eval("2 + 3"), i(5));
    assert_eq!(simple_eval("+(2, 3)"), i(5));
    assert_eq!(simple_eval("plus := +; 2 plus 3"), i(5));
    assert_eq!(simple_eval("plus := \\x, y -> x + y; 2 plus 3"), i(5));
}

#[test]
fn big_operators() {
    let a = BigInt::from(314).pow(159);
    let b = BigInt::from(271).pow(828);
    assert_eq!(simple_eval("314^159"), Obj::from(a.clone()));
    assert_eq!(simple_eval("271^828"), Obj::from(b.clone()));
    assert_eq!(simple_eval("314^159 + 271^828"), Obj::from(&a + &b));
    assert_eq!(simple_eval("314^159 - 271^828"), Obj::from(&a - &b));
    assert_eq!(simple_eval("314^159 * 271^828"), Obj::from(&a * &b));
    assert_eq!(simple_eval("314^159 // 271^828"), Obj::from(&a / &b));
    assert_eq!(simple_eval("314^159 % 271^828"), Obj::from(&a % &b));
    assert_eq!(simple_eval("314^159 & 271^828"), Obj::from(&a & &b));
    assert_eq!(simple_eval("314^159 | 271^828"), Obj::from(&a | &b));
    assert_eq!(simple_eval("314^159 ~ 271^828"), Obj::from(&a ^ &b));
    assert_eq!(simple_eval("314 ^ 159 // 314 ^ 158 == 314"), i(1));
}

#[test]
fn splat_call() {
    assert_eq!(simple_eval("f := \\...x -> len(x); f()"), i(0));
    assert_eq!(simple_eval("f := \\...x -> len(x); f(1)"), i(1));
    assert_eq!(simple_eval("f := \\...x -> len(x); f(1, 2)"), i(2));
    assert_eq!(simple_eval("f := \\...x -> len(x); f(...[1, 2])"), i(2));
    assert_eq!(simple_eval("f := \\...x -> len(x); f(1, ...[2])"), i(2));
    assert_eq!(
        simple_eval("f := \\a, ...x, b -> [a, x, b]; f(1, 2)"),
        simple_eval("[1, [], 2]")
    );
    assert!(eval_error("f := \\a, ...x, b -> x; f(1)").contains("expected at least 2"));
    assert!(eval_error("a, b, ...x, c := [1]").contains("expected at least 3"));
}

#[test]
fn modifications() {
    assert_eq!(simple_eval("x := 2; x += 3; x"), i(5));
    assert_eq!(simple_eval("x := 2; x max= 3; x"), i(3));
    assert_eq!(simple_eval("x := 2; x .= +3; x"), i(5));
    assert_eq!(
        simple_eval("x := [2, 5, 3]; x!zip+= [1, 1, 1]; sum x"),
        i(13)
    );
}

#[test]
fn weird_assignments() {
    assert_eq!(simple_eval("every x, y := 2; x + y"), i(4));
    assert_eq!(simple_eval("x := 1 to 10; every x[2:4] = -1; sum x"), i(46));
    assert_eq!(simple_eval("x := 1 to 10; every x[2:4] -= 1; sum x"), i(53));
    assert_eq!(
        simple_eval("a, b, ...x, c := 1 to 6; [a, b, x join '', c] join ','"),
        Obj::from("1,2,345,6")
    );
    assert_eq!(simple_eval("[x] := [2]; x"), i(2));
    assert_eq!(simple_eval("x, := 2,; x"), i(2));
    assert_eq!(simple_eval("x, := [2]; x"), i(2));
    assert_eq!(simple_eval("[x] := 2,; x"), i(2));
    assert_eq!(simple_eval("x, : int = [2]; x"), i(2));
    assert_eq!(simple_eval("[x]: list = [2]; x"), i(2));
}

#[test]
fn ranges() {
    assert_eq!(simple_eval("1 til 3 join ','"), Obj::from("1,2"));
    assert_eq!(simple_eval("1 to 3 join ','"), Obj::from("1,2,3"));
    assert_eq!(simple_eval("1 til 7 by 3 join ','"), Obj::from("1,4"));
    assert_eq!(simple_eval("1 to 7 by 3 join ','"), Obj::from("1,4,7"));
}

#[test]
fn normal_precedence() {
    assert_eq!(simple_eval("2 + 5 * 3"), i(17));
    assert_eq!(simple_eval("2 < 5 * 3"), i(1));
    assert_eq!(simple_eval("2 + 5 < 3"), i(0));
    assert_eq!(simple_eval("0.1 < 2 < 5 + 3"), i(1));
    assert_eq!(simple_eval("0.1 < 2 < 5 - 3"), i(0));
    assert_eq!(simple_eval("0.1 < 2 * 5 < 3"), i(0));
    assert_eq!(simple_eval("0.1 < 2 / 5 < 3"), i(1));
    assert_eq!(simple_eval("0.1 - 2 < 5 > 3"), i(1));
    assert_eq!(simple_eval("0.1 * 2 < 5 * 3"), i(1));
    assert_eq!(simple_eval("0.1 + 2 < 5 - 3"), i(0));
}

#[test]
fn evil_operators() {
    assert_eq!(simple_eval("2 + 5 * 3"), i(17));
    assert_eq!(simple_eval("+, * = *, +; 2 + 5 * 3"), i(13));
    assert_eq!(
        simple_eval("+::precedence, *::precedence = *::precedence, +::precedence; 2 + 5 * 3"),
        i(21)
    );
    assert_eq!(
        simple_eval(
            "+, * = *, +; +::precedence, *::precedence = *::precedence, +::precedence; 2 + 5 * 3"
        ),
        i(16)
    );
}

#[test]
fn math() {
    assert_eq!(simple_eval("7 + 4"), i(11));
    assert_eq!(simple_eval("7 - 4"), i(3));
    assert_eq!(simple_eval("7 * 4"), i(28));
    assert_eq!(simple_eval("7 / 4"), Obj::from(1.75));
    assert_eq!(simple_eval("7 % 4"), i(3));
    assert_eq!(simple_eval("7 // 4"), i(1));
    assert_eq!(simple_eval("7 %% 4"), i(3));
}

#[test]
fn number_theory() {
    assert_eq!(simple_eval("is_prime 35"), i(0));
    assert_eq!(simple_eval("is_prime 37"), i(1));
    assert_eq!(simple_eval("6 lcm 10"), i(30));
    assert_eq!(simple_eval("6 gcd 10"), i(2));
}

#[test]
fn fractions() {
    assert_eq!(simple_eval("numerator! 35 / 28"), i(5));
    assert_eq!(simple_eval("denominator! 35 / 28"), i(4));
    assert_eq!(simple_eval("x / y := 35 / 28; x * y"), i(20));
}

#[test]
fn bitwise() {
    assert_eq!(simple_eval("7 & 4"), i(4));
    assert_eq!(simple_eval("7 | 4"), i(7));
    assert_eq!(simple_eval("7 ~ 4"), i(3));
    assert_eq!(simple_eval("7 ⊕ 4"), i(3));
    assert_eq!(simple_eval("~4"), i(-5));
    assert_eq!(simple_eval("7 << 4"), i(112));
    assert_eq!(simple_eval("7 >> 4"), i(0));
}

#[test]
fn len() {
    assert_eq!(simple_eval("len([2, 5, 3])"), i(3));
    assert_eq!(simple_eval("len(1 to 10)"), i(10));
}

#[test]
fn lists() {
    assert_eq!(simple_eval("[1, 2] ++ [3, 4] join ''"), Obj::from("1234"));
    assert_eq!(simple_eval("[1, 2, 3] +. 4 join ''"), Obj::from("1234"));
    assert_eq!(simple_eval("1 .+ [2, 3, 4] join ''"), Obj::from("1234"));
    assert_eq!(simple_eval("[1, 2] ** 3 join ''"), Obj::from("121212"));
    assert_eq!(simple_eval("1 .* 3 join ''"), Obj::from("111"));
    assert_eq!(simple_eval("1 .. 2 join ''"), Obj::from("12"));
    assert_eq!(
        simple_eval("[1, 2] ** [3, 4] then flatten join ''"),
        Obj::from("13142324")
    );
    assert_eq!(simple_eval("sort([2, 5, 3]) join ''"), Obj::from("235"));
    assert_eq!(simple_eval("reverse([2, 5, 3]) join ''"), Obj::from("352"));
    assert_eq!(
        simple_eval("uncons([2, 5, 3]) join ''"),
        Obj::from("2[5, 3]")
    );
    assert_eq!(
        simple_eval("unsnoc([2, 5, 3]) join ''"),
        Obj::from("[2, 5]3")
    );
    assert_eq!(
        simple_eval("uncons?([2, 5, 3]) join ''"),
        Obj::from("2[5, 3]")
    );
    assert_eq!(
        simple_eval("unsnoc?([2, 5, 3]) join ''"),
        Obj::from("[2, 5]3")
    );
    assert_eq!(simple_eval("uncons?([])"), Obj::Null);
    assert_eq!(simple_eval("unsnoc?([])"), Obj::Null);
}

#[test]
fn more_lists() {
    assert_eq!(
        simple_eval("[1,2,3,4,5,6,7] group 3 map (join '') join ','"),
        Obj::from("123,456,7")
    );
    assert_eq!(
        simple_eval("[1,2,3,4,5].prefixes map (join '') join ','"),
        Obj::from(",1,12,123,1234,12345")
    );
    assert_eq!(
        simple_eval("[1,2,3,4,5].suffixes map (join '') join ','"),
        Obj::from(",5,45,345,2345,12345")
    );
    assert_eq!(
        simple_eval("[1,3,5,7,2,4,6] sort >=< join ''"),
        Obj::from("7654321")
    );
    assert_eq!(
        simple_eval("[1,3,5,7,2,4,6] sort_on - join ''"),
        Obj::from("7654321")
    );
    assert_eq!(
        simple_eval("[1,2,3,4,5,6,7] window 3 map (join '') join ','"),
        Obj::from("123,234,345,456,567")
    );
}

#[test]
fn lambdas() {
    assert_eq!(simple_eval("(\\x -> x $ x)('make')"), Obj::from("makemake"));
    assert_eq!(
        simple_eval("\\x -> x $ x\\\\ 'make'"),
        Obj::from("makemake")
    );
    assert_eq!(simple_eval("1 to 10 map (\\x -> x + x) then sum"), i(110));
    assert_eq!(simple_eval("1 to 10 map \\x -> x + x\\\\ then sum"), i(110));
}

#[test]
fn strings() {
    assert_eq!(simple_eval("'1234'[2]"), Obj::from("3"));
    assert_eq!(simple_eval("ord('β')"), i(946));
    assert_eq!(simple_eval("chr(946)"), Obj::from("β"));
}

#[test]
fn split() {
    assert_eq!(
        simple_eval("'1-3-5' split '-' join '+'"),
        Obj::from("1+3+5")
    );
    assert_eq!(
        simple_eval("'1-3-5' split '-' by 2 join '+'"),
        Obj::from("1+3-5")
    );
    assert_eq!(
        simple_eval("'1-3-5' rsplit '-' join '+'"),
        Obj::from("5+3+1")
    );
    assert_eq!(
        simple_eval("'1-3-5' rsplit '-' by 2 join '+'"),
        Obj::from("5+1-3")
    );
}

#[test]
fn streams() {
    assert_eq!(
        simple_eval("[1, 2] ^^ 3 map (join '') join ','"),
        Obj::from("111,112,121,122,211,212,221,222")
    );
    assert_eq!(simple_eval("len([] ^^ 3)"), i(0));
    assert_eq!(
        simple_eval("permutations([1, 2, 3]) map (join '') join ','"),
        Obj::from("123,132,213,231,312,321")
    );
    assert_eq!(
        simple_eval("combinations([1, 2, 3, 4, 5], 2) map (join '') join ','"),
        Obj::from("12,13,14,15,23,24,25,34,35,45")
    );
    assert_eq!(
        simple_eval("subsequences([1, 2, 3]) map (join '') join ','"),
        Obj::from(",3,2,23,1,13,12,123")
    );
    assert_eq!(simple_eval("len! (1 to 6) ^^ 7 drop 12345"), i(267591));
    assert_eq!(
        simple_eval("len! permutations(1 to 10) drop 12345"),
        i(3616455)
    );
    assert_eq!(
        simple_eval("len! combinations(1 to 10, 5) drop 100"),
        i(152)
    );
    assert_eq!(simple_eval("len! subsequences(1 to 10) drop 100"), i(924));
    assert_eq!(
        simple_eval("multicombinations([1, 2, 3], 2) map (join '') join ','"),
        Obj::from("11,12,13,22,23,33")
    );
    assert_eq!(
        simple_eval("len! multicombinations(1 to 10, 5) drop 100"),
        i(1902)
    );
    assert_eq!(
        simple_eval("partial_permutations([1, 2, 3], 2) map (join '') join ','"),
        Obj::from("12,13,21,23,31,32")
    );
    assert_eq!(
        simple_eval("list(partial_permutations(1 to 4, 4)) == list(permutations(1 to 4))"),
        i(1)
    );
    assert_eq!(
        simple_eval("len! partial_permutations(1 to 10, 5) drop 12345"),
        i(17895)
    );
    // closed-form lengths agree with counting, at every point in the stream
    for s in [
        "partial_permutations(1 to 5, 3)",
        "partial_permutations(1 to 4, 4)",
        "partial_permutations(1 to 6, 1)",
        "combinations(1 to 7, 3)",
        "combinations(1 to 7, 7)",
        "multicombinations(1 to 5, 3)",
        "multicombinations(1 to 2, 6)",
        "multicombinations([1], 4)",
    ] {
        assert_eq!(
            simple_eval(&format!(
                "s := {}; n := len(list(s)); (0 to n) all (\\i -> len(s drop i) == n - i)",
                s
            )),
            i(1)
        );
    }
    // degenerate sizes
    for (s, n) in [
        ("permutations([])", 1),
        ("partial_permutations([], 0)", 1),
        ("partial_permutations([1, 2], 0)", 1),
        ("partial_permutations([1, 2], 3)", 0),
        ("combinations([], 0)", 1),
        ("combinations([1, 2], 0)", 1),
        ("combinations([1, 2], 3)", 0),
        ("subsequences([])", 1),
        ("multicombinations([], 0)", 1),
        ("multicombinations([1, 2], 0)", 1),
        ("multicombinations([], 2)", 0),
        ("[] ^^ 0", 1),
        ("[1, 2] ^^ 0", 1),
    ] {
        assert_eq!(simple_eval(&format!("len({})", s)), i(n), "len {}", s);
        assert_eq!(
            simple_eval(&format!("len(list({}))", s)),
            i(n),
            "list {}",
            s
        );
    }
}

#[test]
fn indexing() {
    assert_eq!(simple_eval("(1 to 10)[2]"), i(3));
    assert_eq!(simple_eval("(1 to 10)[-2]"), i(9));
    assert_eq!(simple_eval("(1 to 10)[2:4] join ''"), Obj::from("34"));
    assert_eq!(simple_eval("(1 to 10)[-4:-2] join ''"), Obj::from("78"));
    assert_eq!(simple_eval("(1 to 10)[4:2] join ''"), Obj::from(""));
    assert_eq!(simple_eval("x := 1 to 10; x[2] = 4; x[2]"), i(4));
    assert_eq!(
        simple_eval("x := [[0] ** 10] ** 10; x[1][2] = 3; x[2][2] = 4; x[1][2] $ x[2][2]"),
        Obj::from("34")
    );
    assert_eq!(
        simple_eval("[1, 2, 3] |.. 1 .. 4 then unwords"),
        Obj::from("1 4 3")
    );
    assert_eq!(
        simple_eval("[1, 2, 3] |.. (-1) .. 4 then unwords"),
        Obj::from("1 2 4")
    );
}

#[test]
fn updating() {
    assert_eq!(simple_eval("(1 to 10){2 = 11}[2]"), i(11));
    assert_eq!(simple_eval("{1: 2, 3: 4}{2 = 11}[1]"), i(2));
    assert_eq!(simple_eval("{1: 2, 3: 4}{2 = 11}[2]"), i(11));
}

#[test]
fn dicts() {
    assert_eq!(simple_eval("len({1, 2} || {3, 4})"), i(4));
    assert_eq!(simple_eval("len({1, 2} || {3, 2})"), i(3));
    assert_eq!(simple_eval("len({1, 2} && {3, 4})"), i(0));
    assert_eq!(simple_eval("len({1, 2} && {3, 2})"), i(1));
    assert_eq!(simple_eval("len({1, 2} -- {3, 4})"), i(2));
    assert_eq!(simple_eval("len({1, 2} -- {3, 2})"), i(1));
    assert_eq!(simple_eval("len({1, 2} -. 2)"), i(1));
    assert_eq!(simple_eval("len({1, 2} -. 3)"), i(2));
    assert_eq!(simple_eval("len({1, 2} |. 3)"), i(3));
    assert_eq!(simple_eval("len({1, 2} |. 2)"), i(2));
    assert_eq!(simple_eval("{1: 2, 3: 4}[1]"), i(2));
    assert_eq!(simple_eval("{:5, 1: 2, 3: 4}[1]"), i(2));
    assert_eq!(simple_eval("{:5, 1: 2, 3: 4}[2]"), i(5));
    assert_eq!(simple_eval("({1: 2, 3: 4} |.. [5, 6])[5]"), i(6));
    assert_eq!(simple_eval("({1: 2, 3: 4} |.. [5, 6])[1]"), i(2));
    assert_eq!(simple_eval("({1: 2, 3: 4} |.. [1, 7])[1]"), i(7));
    assert_eq!(simple_eval("({1: 2, 3: 4} |.. [1, 7])[3]"), i(4));
    assert_eq!(simple_eval("{1: 2, 3: 4} !? 4"), Obj::Null);
    assert_eq!(simple_eval("1 ∈ {1: 2}"), i(1));
    assert_eq!(simple_eval("1 ∉ {1: 2}"), i(0));
    assert_eq!(simple_eval("2 ∈ {1: 2}"), i(0));
    assert_eq!(simple_eval("2 ∉ {1: 2}"), i(1));
}

#[test]
fn more_dicts() {
    assert_eq!(
        simple_eval("({'a': 1, 'b': 2} || {'a': 4, 'b': 8})['a']"),
        i(4)
    );
    assert_eq!(
        simple_eval("({'a': 1, 'b': 2} ||+ {'a': 4, 'b': 8})['a']"),
        i(5)
    );
    assert_eq!(
        simple_eval("({'a': 1, 'b': 2} ||- {'a': 4, 'b': 8})['a']"),
        i(-3)
    );
    assert_eq!(
        simple_eval("({'a': 1, 'b': 2} ||+ {'A': 4, 'b': 8})['a']"),
        i(1)
    );
    assert_eq!(
        simple_eval("({'a': 1, 'b': 2} ||- {'A': 4, 'b': 8})['a']"),
        i(1)
    );
    assert_eq!(
        simple_eval("({'A': 1, 'b': 2} ||+ {'a': 4, 'b': 8})['a']"),
        i(4)
    );
    assert_eq!(
        simple_eval("({'A': 1, 'b': 2} ||- {'a': 4, 'b': 8})['a']"),
        i(-4)
    );
}

#[test]
fn fast_append_pop() {
    assert_eq!(
        simple_eval(
            "x := []; for (i <- 1 to 10000) x append= i; y := 0; for (i <- 1 to 10000) y += pop x; y"
        ),
        i(50005000)
    );
}

#[test]
fn short_circuit() {
    assert_eq!(simple_eval("3 or (throw 'no')"), i(3));
    assert_eq!(simple_eval("0 and (throw 'no')"), i(0));
    assert_eq!(simple_eval("3 ∨ (throw 'no')"), i(3));
    assert_eq!(simple_eval("0 ∧ (throw 'no')"), i(0));
    assert_eq!(simple_eval("0 or 4"), i(4));
    assert_eq!(simple_eval("3 and 4"), i(4));
}

#[test]
fn comparisons() {
    assert_eq!(simple_eval("1 < 2"), i(1));
    assert_eq!(simple_eval("1 > 2"), i(0));
    assert_eq!(simple_eval("1 == 2"), i(0));
    assert_eq!(simple_eval("1 != 2"), i(1));
    assert_eq!(simple_eval("1 <= 2"), i(1));
    assert_eq!(simple_eval("1 >= 2"), i(0));
    assert_eq!(simple_eval("1 ≤ 2"), i(1));
    assert_eq!(simple_eval("1 ≥ 2"), i(0));
    assert_eq!(simple_eval("1 < 1.1"), i(1));
    assert_eq!(simple_eval("1.1 < 1"), i(0));
    assert_eq!(simple_eval("1 == 1.0"), i(1));
    assert_eq!(simple_eval("1 > 0.9"), i(1));
    assert_eq!(simple_eval("1 == 1 == 1"), i(1));
    assert_eq!(simple_eval("0 == 0 == 1"), i(0));
    assert_eq!(simple_eval("1 == 1 < 2 ≤ 3 <= 3 < 4 == 4"), i(1));
    assert_eq!(
        simple_eval("1 == 1 > 0 ≥ (-1) >= (-2) > (-3) == (-3)"),
        i(1)
    );
    assert_eq!(simple_eval("1 < 2 == 2"), i(1));
    assert_eq!(simple_eval("1 < (2 == 2)"), i(0));
    assert_eq!(simple_eval("(1 < 2) == 2"), i(0));
    assert_eq!(simple_eval("1 < 2 < 3"), i(1));
    assert_eq!(simple_eval("3 > 2 > 1"), i(1));
    assert_eq!(simple_eval("(-1) < 2 < 2"), i(0));
    assert_eq!(simple_eval("((-1) < 2) < 2"), i(1));
    assert_eq!(simple_eval("(-1) < (2 < 2)"), i(1));
}
#[test]
fn minmax() {
    assert_eq!(simple_eval("3 min 4"), i(3));
    assert_eq!(simple_eval("3 max 4"), i(4));
    assert_eq!(simple_eval("min(3 to 5)"), i(3));
    assert_eq!(simple_eval("max(3 to 5)"), i(5));
}

#[test]
fn opassigns() {
    assert_eq!(simple_eval("x := 3; x += 4; x"), i(7));
    assert_eq!(simple_eval("x := 3; x min= 2; x"), i(2));
    assert_eq!(
        simple_eval("x: list = [4, 6]; x map= (+1); product x"),
        i(35)
    );
    assert_eq!(
        simple_eval("x: str = 'foo'; x[0] .= upper; x"),
        Obj::from("Foo")
    );
    assert_eq!(
        simple_eval("x: vector = V(4, 6); x .= (+1) >>> vector; product x"),
        i(35)
    );
    assert_eq!(
        simple_eval("x: vector = V(4, 6); x[0] += 1; product x"),
        i(30)
    );
}

#[test]
fn sections_etc() {
    assert_eq!(simple_eval("(+4) 7"), i(11));
    assert_eq!(simple_eval("(7-) 4"), i(3));
    assert_eq!(simple_eval("(_[1])([2, 5, 3])"), i(5));
    assert_eq!(simple_eval("(_[1:3])([2, 5, 3, 9, 9, 9]).sum"), i(8));
    assert_eq!(
        simple_eval("[0, 2] map [7, 8, 9][_] join ''"),
        Obj::from("79")
    );
    assert_eq!(simple_eval("_[_]([7, 8, 9], 1)"), i(8));
    for s in [
        "x[_:](1)",
        "x[:_](3)[1:] ++ x[_:](3)",
        "x[_:_](1, 5)",
        "x[1:_](5)",
        "x[_:5](1)",
        "_[_:](x, 1)",
        "_[:_](x, 5)[1:]",
        "_[_:_](x, 1, 5)",
        "_[1:](x)",
        "_[:5](x)[1:]",
    ] {
        assert_eq!(
            simple_eval(&format!("x := [2, 5, 3, 9, 9]; {} join ''", s)),
            Obj::from("5399"),
            "{}",
            s
        );
    }
    assert_eq!(
        simple_eval("[4, 5] map [_, 3] map (apply ^) then sum"),
        i(189)
    );
    assert_eq!(simple_eval("sum! (_{1=10})([2, 5, 3])"), i(15));
}

#[test]
fn for_loops() {
    assert_eq!(
        simple_eval("x := 0; for (y <- 1 to 5) x += y + 1; x"),
        i(20)
    );
    assert_eq!(simple_eval("sum (for (y <- 1 to 5) yield y + 1)"), i(20));
    assert_eq!(
        simple_eval("x := 0; for (i, y <<- 1 to 5) x += i * y; x"),
        i(40)
    );
    assert_eq!(
        simple_eval("sum (for (i, x <<- 1 to 5) yield i * x)"),
        i(40)
    );
    assert_eq!(
        simple_eval("for (i, x <<- 1 to 5) yield i * x into sum"),
        i(40)
    );
    assert_eq!(
        simple_eval("for (i, x <<- 1 to 5) yield i * x into \\s -> sum s"),
        i(40)
    );
    assert_eq!(simple_eval("x := 0; for (y := 5) x += y + 1; x"), i(6));
}

#[test]
fn yield_into() {
    assert_eq!(
        simple_eval("(for (i <- 1 to 10) yield i: i)[3]"),
        Obj::from(3)
    );
    assert_eq!(
        simple_eval("(for (i <- 1 to 10) yield i % 2: i into sum)[0]"),
        Obj::from(30)
    );
    assert_eq!(
        simple_eval("(for (i <- 1 to 10) yield i % 2: i into join ',')[0]"),
        Obj::from("2,4,6,8,10")
    );
    assert_eq!(
        simple_eval("(for (i <- 1 to 10) yield i % 2: i into first)[0]"),
        Obj::from(2)
    );
    assert_eq!(
        simple_eval("(for (i <- 1 to 10) yield i % 2: i into last)[0]"),
        Obj::from(10)
    );
}

#[test]
fn function_stuff() {
    assert_eq!(
        simple_eval("1 to 3 map (*3) >>> (2).subtract >>> (%5) >>> (+1) join '' then ($*2)"),
        Obj::from("253253")
    );
}

#[test]
fn basic_hofs() {
    assert_eq!(
        simple_eval("1 to 10 map - join ''"),
        Obj::from("-1-2-3-4-5-6-7-8-9-10")
    );
    assert_eq!(
        simple_eval("1 to 10 filter even join ''"),
        Obj::from("246810")
    );
}

#[test]
fn more_hofs() {
    assert_eq!(
        simple_eval("1 to 10 filter ((%3) equals 2) then unwords"),
        Obj::from("2 5 8")
    );
    assert_eq!(
        simple_eval("1 to 3 zip (4 to 6) with * then unwords"),
        Obj::from("4 10 18")
    );
    assert_eq!(
        simple_eval("1 to 3 `zip*` (4 to 6) then unwords"),
        Obj::from("4 10 18")
    );
    assert_eq!(simple_eval("1 `+ >>> -` 2"), i(-3));
    assert_eq!(simple_eval("1 `- <<< +` 2"), i(-3));
}

#[test]
fn dict_hofs() {
    assert_eq!(
        simple_eval("set(1 to 10) map_keys (//2) then sort then unwords"),
        Obj::from("0 1 2 3 4 5")
    );
    assert_eq!(
        simple_eval(
            "(for (k <- 1 to 5) yield k: k) map_values (//2) then items then sort then flatten then unwords"
        ),
        Obj::from("1 0 2 1 3 1 4 2 5 2")
    );
    assert_eq!(
        simple_eval("{1: 2, 2: 3, 3: 4} filter_keys (>2) then items then flatten then unwords"),
        Obj::from("3 4")
    );
    assert_eq!(
        simple_eval("{1: 2, 2: 3, 3: 4} filter_values (<3) then items then flatten then unwords"),
        Obj::from("1 2")
    );
}

#[test]
fn lazy_hofs() {
    assert_eq!(
        simple_eval("iota(1) lazy_map (*2) take 4 then unwords"),
        Obj::from("2 4 6 8")
    );
    assert_eq!(
        simple_eval("iota(1) lazy_filter even take 4 then unwords"),
        Obj::from("2 4 6 8")
    );
}

#[test]
fn folds() {
    assert_eq!(simple_eval("1 to 10 fold +"), i(55));
    assert_eq!(simple_eval("1 to 10 fold + from 1000"), i(1055));
    assert_eq!(simple_eval("1 to 10 then sum"), i(55));
    assert_eq!(simple_eval("1 to 10 sum (+1)"), i(65));
    assert_eq!(simple_eval("1 to 10 then product"), i(3628800));
    assert_eq!(simple_eval("1 to 10 product (+1)"), i(39916800));
    assert_eq!(simple_eval("1 to 5 count even"), i(2));
    assert_eq!(simple_eval("1 to 5 any even"), i(1));
    assert_eq!(simple_eval("1 to 5 all even"), i(0));
    assert_eq!(simple_eval("1 to 10 by 2 any even"), i(0));
    assert_eq!(simple_eval("1 to 10 by 2 any odd"), i(1));
    assert_eq!(simple_eval("1 to 10 by 2 all even"), i(0));
    assert_eq!(simple_eval("1 to 10 by 2 all odd"), i(1));

    assert_eq!(
        simple_eval("for (i <- 1 to 10) yield even(i) into count"),
        i(5)
    );
    assert_eq!(simple_eval("for (i <- 1 to 10) yield i into sum"), i(55));
    assert_eq!(
        simple_eval("for (i <- 1 to 10) yield i into product"),
        i(3628800)
    );
}

#[test]
fn short_circuiting_folds() {
    assert_eq!(
        simple_eval("its := 0; [1 to 10 all \\i -> (its += 1; i < 3), its] join ','"),
        Obj::from("0,3")
    );
    assert_eq!(
        simple_eval("its := 0; [1 to 10 any \\i -> (its += 1; i >= 3), its] join ','"),
        Obj::from("1,3")
    );
    assert_eq!(
        simple_eval(
            "its := 0; [for (i <- 1 to 10) yield (its += 1; i < 3) into all, its] join ','"
        ),
        Obj::from("0,3")
    );
    assert_eq!(
        simple_eval(
            "its := 0; [for (i <- 1 to 10) yield (its += 1; i >= 3) into any, its] join ','"
        ),
        Obj::from("1,3")
    );
    assert_eq!(
        simple_eval(
            "its := 0; [for (i <- 1 to 10) yield (its += 1; i < 3) into count, its] join ','"
        ),
        Obj::from("2,10")
    );
}

#[test]
fn bases() {
    assert_eq!(simple_eval("int_radix('105', 8)"), i(69));
    assert_eq!(simple_eval("str_radix(105, 16)"), Obj::from("69"));
    assert_eq!(simple_eval("base64_encode B'aaa'"), Obj::from("YWFh"));
    assert_eq!(
        simple_eval("utf8_decode! base64_decode 'YWFh'"),
        Obj::from("aaa")
    );
    assert_eq!(simple_eval("hex_encode B'lox'"), Obj::from("6c6f78"));
    assert_eq!(
        simple_eval("utf8_decode! hex_decode '6c6f78'"),
        Obj::from("lox")
    );
}

#[test]
fn random() {
    assert_eq!(simple_eval("0 <= random() < 1"), i(1));
    assert_eq!(simple_eval("random() != random()"), i(1));
    assert_eq!(simple_eval("5 <= random_range(5, 10) < 10"), i(1));
    assert_eq!(simple_eval("choose B'aaa'"), i(0x61));
    assert_eq!(
        simple_eval("sort(shuffle([5,3,1,4,2])) == [1,2,3,4,5]"),
        i(1)
    );
}

#[test]
fn try_() {
    assert_eq!(simple_eval("try throw 3 catch x -> x + 4"), i(7));
    assert_eq!(simple_eval("try throw 3 catch x: int -> x + 4"), i(7));
    assert_eq!(simple_eval("try throw [4, 5] catch x, y -> x + y"), i(9));
}

#[test]
fn switch() {
    assert_eq!(simple_eval("switch (2) case 2 -> 8"), i(8));
    assert_eq!(
        simple_eval("switch (2) case 5 -> 3 case _ -> null"),
        Obj::Null
    );
    assert_eq!(simple_eval("switch (2) case 4 -> 6 case 2 -> 1"), i(1));
    assert_eq!(simple_eval("switch (2) case _ < 3 -> 8"), i(8));
    assert_eq!(
        simple_eval("switch (3) case _ < 3 -> 8 case _ -> null"),
        Obj::Null
    );
    assert_eq!(
        simple_eval("switch (2) case _: str -> 1 case _: vector -> 3 case x: int -> x * 2"),
        i(4)
    );
    assert_eq!(
        simple_eval(
            "switch ([1, 2, 3]) case a, b -> 1 case a, 1, b -> 2 case a, 2, 2 -> 3 case a, 2, b -> a + b"
        ),
        i(4)
    );
    assert_eq!(
        simple_eval(
            "struct Foo(bar, baz); switch (Foo(3, 4)) case a, b -> 0 case Foo(0, _) -> 0 case Foo(a, b) -> a + b"
        ),
        i(7)
    );
    assert_eq!(
        simple_eval(
            "struct Foo(bar, baz); switch (Foo(3, 4)) case a, b -> 0 case Foo(3, b) -> b case Foo(a, b) -> a + b"
        ),
        i(4)
    );
}

#[test]
fn backrefs() {
    let env = Env::empty();
    env.mut_top_env(|v| v.backrefs.push(i(1337)));
    let env = Rc::new(RefCell::new(env));
    assert_eq!(
        evaluate(&env, &parse_and_resolve_in(&env, "\\1").unwrap().unwrap()).unwrap(),
        i(1337)
    );
}

#[test]
fn structs() {
    assert_eq!(simple_eval("struct Foo(bar, baz); bar(Foo(7, 9))"), i(7));
    assert_eq!(simple_eval("struct Foo(bar, baz); baz(Foo(7, 9))"), i(9));
    assert_eq!(simple_eval("struct Foo(bar, baz=5); baz(Foo(7, 9))"), i(9));
    assert_eq!(simple_eval("struct Foo(bar, baz=5); baz(Foo(7))"), i(5));
    assert_eq!(
        simple_eval("struct Foo(bar, baz); baz(Foo(7, 9){baz=20})"),
        i(20)
    );
}

#[test]
fn struct_symbols() {
    assert_eq!(
        simple_eval("struct Foo(bar, baz); foo := Foo(7, 9); foo::baz += 2; foo::baz"),
        i(11)
    );
}

#[test]
fn namespace_poc() {
    assert_eq!(
        simple_eval("struct Foo(bar); foo := Foo(+); 2 foo::bar 3"),
        i(5)
    );
}

#[test]
fn scopes() {
    assert_eq!(
        simple_eval("a, b := 1, 2; c := \\a, c -> (b := 3; 100 * a + 10 * b + c);  c(b, a)"),
        i(231)
    );
}

// Returns the rendered error, whether from parsing or evaluation.
fn eval_error(code: &str) -> String {
    let mut vars = noulith::RootVars::default();
    noulith::initialize(&mut vars);
    let env = Rc::new(RefCell::new(Env::new(
        noulith::TopEnv {
            backrefs: Vec::new(),
            input: Box::new(std::io::empty()),
            output: Box::new(std::io::sink()),
        },
        false,
        vars,
    )));
    match parse_and_resolve_in(&env, code) {
        Err(e) => e.render(code),
        Ok(expr) => match evaluate(&env, &expr.unwrap()) {
            Ok(x) => panic!("expected an error from {}, got {}", code, x),
            Err(e) => e.render(code),
        },
    }
}

// resolve.rs turns variables into slot references, and scoping is strict
#[test]
fn resolved_scopes() {
    // closures can refer to things declared later in the same scope
    assert_eq!(
        simple_eval("f := \\ -> (h := \\ -> k(); k := \\ -> 10; h()); f()"),
        i(10)
    );
    // each iteration gets its own Env
    assert_eq!(
        simple_eval("fs := []; for (i <- 1 to 3) fs = fs ++ [\\ -> i]; fs map (\\f -> f())"),
        simple_eval("[1, 2, 3]")
    );
    assert_eq!(
        simple_eval(
            "fs := []; for (i <- 1 to 2; j <- (m := i * 5; 1 to 2)) fs = fs ++ [\\ -> i + j + m]; fs map (\\f -> f())"
        ),
        simple_eval("[7, 8, 13, 14]")
    );
    assert_eq!(
        simple_eval("f := \\ -> (xs := [1, 2, 3]; every xs[:] += 1; xs); f()"),
        simple_eval("[2, 3, 4]")
    );
    // vars() shouldn't include b, which is in f's layout but not declared yet
    assert_eq!(
        simple_eval("f := \\ -> (a := 1; v := vars(); b := 2; v); f()"),
        simple_eval("{'a': 1}")
    );
    // eval can read locals, but runs in its own scope, so its declarations stay inside it
    assert_eq!(simple_eval("f := \\a -> eval('a + 1'); f(41)"), i(42));
    assert_eq!(simple_eval("eval('w := 3; w + 1')"), i(4));
    assert!(eval_error("eval('w := 3'); w").contains("No such variable: \"w\""));
    assert_eq!(simple_eval("f := \\ -> (eval('q := 2'); 0); f()"), i(0));
    // it can still assign to what's outside
    assert_eq!(simple_eval("x := 1; eval('x = 5'); x"), i(5));

    // using a local before its declaration ran, visibly in the source...
    assert!(
        eval_error("x := 1; f := \\ -> (x := x + 1; x); f()")
            .contains("x is used before it's declared")
    );
    assert!(
        eval_error("f := \\ -> (for (i <- 1 to 2) i + y; y := 1); f()")
            .contains("y is used before it's declared")
    );
    // ...or only at runtime
    assert!(
        eval_error("x := 1; f := \\c -> (if (c) x := 5; x); f(false)")
            .contains("\"x\" used before it was declared")
    );
    assert!(
        eval_error("x := 'outer'; f := \\ -> (g := \\ -> x; g(); x := 'inner'); f()")
            .contains("\"x\" used before it was declared")
    );
    // the top level is just as strict
    assert!(eval_error("print(x); x := 1").contains("x is used before it's declared"));
    assert!(eval_error("if (0) (x := 1); x").contains("\"x\" used before it was declared"));
    assert_eq!(simple_eval("f := \\ -> later; later := 3; f()"), i(3));
    // a closure's names are resolved by scope, not by what's declared when it's created
    assert_eq!(
        simple_eval("f := \\ -> (h := \\ -> max(1, 2); max := \\a, b -> 99; h()); f()"),
        i(99)
    );
    // names declared nowhere are errors before anything runs, even where they'd never be evaluated
    assert!(
        eval_error("print(1); if (0) undeclared_thing")
            .contains("No such variable: \"undeclared_thing\"")
    );
    assert!(eval_error("y = 3").contains("No such variable: \"y\""));
    assert!(eval_error("foo := 1; f := \\ -> fooo; f()").contains("Did you mean: \"foo\""));
    // eval resolves against the Env it's called in
    assert_eq!(
        simple_eval("f := \\ -> (a := 5; g := \\ -> eval('a * max(2, 3)'); g()); f()"),
        i(15)
    );
}

// reads of builtins are inlined, except for ones the code declares or assigns to
#[test]
fn builtin_inlining() {
    assert_eq!(simple_eval("f := \\ -> max(1, 2); f()"), i(2));
    assert_eq!(
        simple_eval("f := \\ -> max(1, 2); max = \\a, b -> 99; f()"),
        i(99)
    );
    assert_eq!(
        simple_eval("g := \\ -> (max = \\a, b -> 7); g(); max(1, 2)"),
        i(7)
    );
    assert_eq!(
        simple_eval("f := \\ -> (max := \\a, b -> 5; max(1, 2)); f()"),
        i(5)
    );
    // assigning to a local with the same name doesn't stop inlining (or change the builtin)
    assert_eq!(
        simple_eval("f := \\ -> (g := \\ -> (max = 2); max := 1; g(); max); [f(), max(1, 2)]"),
        simple_eval("[2, 2]")
    );
    // which we can tell because inlined reads don't see eval assigning to the builtin
    assert_eq!(
        simple_eval(
            "f := \\ -> (max := 1; max = 2); g := \\ -> max(1, 2); eval('max = \\\\a, b -> 9'); g()"
        ),
        i(2)
    );
    assert_eq!(
        simple_eval("f := \\ -> (max = 1); g := \\ -> max(1, 2); eval('max = \\\\a, b -> 9'); g()"),
        i(9)
    );
    // user variables are never inlined
    assert_eq!(simple_eval("x := 3; eval('x = 4'); x"), i(4));
}

// constant lists, dicts, and arithmetic on numbers (+, -, *, ^, <<, and so on) are computed once
// when resolving, but only when the operator is the builtin
#[test]
fn constant_folding() {
    assert_eq!(
        simple_eval("[-1, 2 + 3, 4 - 5, -(-6), 1/2 + 1]"),
        simple_eval("[0 - 1, 5, 0 - 1, 6, 3/2]")
    );
    assert_eq!(simple_eval("{1: [-2], 3}[1]"), simple_eval("[0 - 2]"));
    // folded values are still values
    assert_eq!(
        simple_eval("f := \\ -> [-1]; a := f(); a[0] = 9; [a, f()]"),
        simple_eval("[[9], [0 - 1]]")
    );
    assert_eq!(
        simple_eval("f := \\ -> 1 + 2; (+) = \\a, b -> 99; f()"),
        i(99)
    );
    assert_eq!(
        simple_eval("f := \\ -> ((+) := \\a, b -> 42; 1 + 2); [f(), 1 + 2]"),
        simple_eval("[42, 3]")
    );
    assert_eq!(
        simple_eval("[2^20 - 1, 1 << 20 | 1, 7 // 2, 7 %% 2, 6 & 3, 6 ~ 3, ~5, 1 + 2 * 3 - 4]"),
        simple_eval("[1048575, 1048577, 3, 1, 2, 5, 0 - 6, 3]")
    );
    assert_eq!(
        simple_eval("[2^20 + 2^10 + 1, 1 << 20 | 1 << 10 | 1]"),
        simple_eval("[1049601, 1049601]")
    );
    // adjacent ^, <<, >> aren't folded, but still work
    assert_eq!(simple_eval("[2^3^2, 1 << 3 >> 1]"), simple_eval("[512, 4]"));
    // errors still happen at runtime
    assert_eq!(simple_eval("try -'a' catch _ -> 5"), i(5));
    assert_eq!(simple_eval("if (0) 0 ^ (-1) else 5"), i(5));
    assert_eq!(simple_eval("if (0) 1 / 0 else 5"), i(5));
    assert_eq!(
        simple_eval("[7 % 3, if (0) 5 % 0 else 5]"),
        simple_eval("[1, 5]")
    );
    // and huge numbers aren't computed in advance
    assert_eq!(simple_eval("if (0) 1 << (10^12) else 5"), i(5));
    assert_eq!(simple_eval("if (0) 3^(10^9) else 5"), i(5));
    assert_eq!(simple_eval("if (0) 1 + 3^(10^9) + 2^2 else 5"), i(5));
}

#[test]
fn division_by_zero() {
    for code in [
        "1 / 0",
        "1.5 / 0",
        "1 / 0.0",
        "1i / 0",
        "V(1, 2) / 0",
        "5 % 0",
        "1.5 % 0",
        "V(1, 2) % 0",
        "5 // 0",
        "5 %% 0",
        "0 ^ (-1)",
        "0.0 ^ (-1)",
        "0 ^ (0 - 1i)",
        "0 ^ 1i",
    ] {
        assert!(
            eval_error(code).contains("division by zero"),
            "{}: {}",
            code,
            eval_error(code)
        );
    }
}

// freeze replaces variables from outside the frozen code with their current values
#[test]
fn freezing() {
    assert_eq!(simple_eval("x := 1; f := freeze \\ -> x; x = 2; f()"), i(1));
    assert_eq!(simple_eval("x := 1; f := \\ -> x; x = 2; f()"), i(2));
    // including from enclosing scopes, at any depth
    assert_eq!(
        simple_eval("f := \\k -> (y := k; freeze \\ -> y + k); g := f(3); g()"),
        i(6)
    );
    // but not what it declares itself, in any scope inside it
    assert_eq!(simple_eval("freeze (q := 3; q * 2)"), i(6));
    assert_eq!(
        simple_eval("g := freeze \\a -> (b := a * 2; for (i <- 1 to a) b += i; b); g(3)"),
        i(12)
    );
    assert_eq!(
        simple_eval(
            "x := 10; g := freeze \\a -> switch (a) case 0 -> x case y -> y + x; [g(0), g(1)]"
        ),
        simple_eval("[10, 11]")
    );
    assert!(
        eval_error("x := 1; f := freeze \\ -> (x = 5)")
            .contains("can't assign to outside variable")
    );
    assert!(eval_error("g := freeze \\ -> undefined_thing").contains("No such variable"));
}

// REPL lines are resolved one at a time against the same root Env
#[test]
fn repl_lines() {
    let mut vars = noulith::RootVars::default();
    noulith::initialize(&mut vars);
    let env = Rc::new(RefCell::new(Env::new(
        noulith::TopEnv {
            backrefs: Vec::new(),
            input: Box::new(std::io::empty()),
            output: Box::new(std::io::sink()),
        },
        true,
        vars,
    )));
    let parse_and_resolve = |code: &str| noulith::parse_and_resolve_in(&env, code);
    let run = |code: &str| evaluate(&env, &parse_and_resolve(code).unwrap().unwrap()).unwrap();
    // a line can only use what's declared by it or earlier lines
    assert!(parse_and_resolve("f := \\ -> later").is_err());
    run("g := \\ -> 2");
    assert_eq!(run("g()"), i(2));
    // which closures see by their slots
    run("x := 1");
    run("h := \\ -> x");
    run("x = 10");
    assert_eq!(run("h()"), i(10));
    // and the REPL allows redeclaring
    run("x := x + 1");
    assert_eq!(run("x"), i(11));
}

// imports are spliced in by resolve.rs, so their declarations are normal ones
#[test]
fn imports() {
    let dir = std::env::temp_dir().join(format!("noulith-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("lib.noul");
    std::fs::write(&lib, "helper := \\x -> x * 10; counter := 2;").unwrap();
    let cyc = dir.join("cyc.noul");
    std::fs::write(&cyc, format!("import {:?};", cyc.to_str().unwrap())).unwrap();
    let lib = lib.to_str().unwrap();

    assert_eq!(
        simple_eval(&format!("import {:?}; helper(counter)", lib)),
        i(20)
    );
    // into whatever scope it's in
    assert_eq!(
        simple_eval(&format!("f := \\ -> (import {:?}; helper(3)); f()", lib)),
        i(30)
    );
    assert!(eval_error(&format!("import {:?}", cyc.to_str().unwrap())).contains("import cycle"));
    assert!(eval_error("p := 'lib.noul'; import p").contains("need a string literal"));
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn breaking() {
    assert_eq!(
        simple_eval("x := 0; for (i <- 1 to 10) (x = i; if (i == 5) break); x"),
        i(5)
    );
    assert_eq!(
        simple_eval("x := 0; for (i <- 1 to 10) (if (i == 5) continue; x += i); x"),
        i(50)
    );
    assert_eq!(
        simple_eval("x := 0; for (i <- 1 to 10) for (j <- 1 to 10) (x += 1; if (j == 5) break); x"),
        i(50)
    );
    assert_eq!(
        simple_eval(
            "x := 0; for (i <- 1 to 10) for (j <- 1 to 10) (x += 1; if (j == 5) break break); x"
        ),
        i(5)
    );
    assert_eq!(
        simple_eval(
            "x := 0; for (i <- 1 to 10) for (j <- 1 to 10) (if (j == 5) continue; x += 1); x"
        ),
        i(90)
    );
    assert_eq!(
        simple_eval(
            "x := 0; for (i <- 1 to 10) for (j <- 1 to 10) (if (j == 5) break continue; x += 1); x"
        ),
        i(40)
    );
}

#[test]
fn internal_stuff() {
    assert_eq!(simple_eval("🐉push 1234; 🐉pop"), i(1234));
    assert_eq!(simple_eval("🐉push 7; 🐉push 4; 🐉call 2 -"), i(3));
    assert_eq!(
        simple_eval("🐉push 100; 🐉for (1 to 10) 🐉push 🐉call 2 +; 🐉pop"),
        i(155)
    );
    assert_eq!(simple_eval("🐉push 7; 🐉0 -= 4; 🐉pop"), i(3));
    assert_eq!(simple_eval("🐉push 7; 🐉for (3) 🐉0 -= 1; 🐉pop"), i(4));
}
