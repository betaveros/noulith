// CodeMirror 6 stream tokenizer for Noulith. Mirrors src/lex.rs closely enough
// for highlighting; indentation is a port of vim/indent/noulith.vim.
import { StreamLanguage, StringStream } from '@codemirror/language';
import builtinNames from './builtins.json';

export const keywords = 'if else while for yield into switch case null and or coalesce break try catch throw continue return consume pop remove swap every struct freeze import literally _'.split(' ');
export const builtins = builtinNames;

const keywordSet = new Set(keywords);
const builtinSet = new Set(builtins);
// 🐉 is short for __internal_
const INTERNAL_KEYWORD = /^__internal_(frame|push|pop|peek|\d|while|for|call|lambda)$/;

const OPERATOR = /[!$%&*+\-./<=>?@^|~×∈∉∋∌∘∧∨≠≤≥⊕⧺]/;
const IDENT_START = /[\p{L}_🐉]/u;
const IDENT_CONT = /[\p{L}\p{N}_'?]/u;

// the stream works in UTF-16 units; these work in whole characters
function peekChar(stream) {
	const cp = stream.string.codePointAt(stream.pos);
	return cp === undefined ? null : String.fromCodePoint(cp);
}
function nextChar(stream) {
	const c = peekChar(stream);
	if (c != null) stream.pos += c.length;
	return c;
}

// digits, then whichever suffix lex.rs would take
function number(stream) {
	if (stream.match(/^0[xX][0-9a-fA-F]*/) || stream.match(/^0[bB][01]*/) || stream.match(/^0[oO][0-7]*/)) return;
	if (stream.match(/^\d+\.\d*([eE]-?\d*|[iIjJfF])?/)) return;
	const radix = +stream.match(/^\d+/)[0];
	if (!stream.match(/^[rR]/, false)) {
		stream.match(/^([eE]-?\d*|[iIjJqQfF])/);
	} else if (radix === 64) {
		stream.match(/^[rR][0-9A-Za-z+\/_-]*/);
	} else if (radix >= 2 && radix <= 36) {
		stream.next();
		stream.eatWhile(c => !isNaN(parseInt(c, radix)));
	}
}

function inComment(stream, state) {
	let c;
	while ((c = stream.next()) != null) {
		if (c === '(') state.commentDepth++;
		else if (c === ')' && --state.commentDepth === 0) break;
	}
	return 'comment';
}

function inString(stream, state) {
	const { delim, raw } = state.string;
	let c;
	while ((c = stream.next()) != null) {
		if (c === delim) { state.string = null; break; }
		if (c === '\\' && !raw) stream.next();
	}
	return 'string';
}

const parser = {
	name: 'noulith',
	startState: () => ({ commentDepth: 0, string: null }),
	token(stream, state) {
		if (state.commentDepth > 0) return inComment(stream, state);
		if (state.string) return inString(stream, state);
		if (stream.eatSpace()) return null;

		const c = nextChar(stream);
		if (c === '#') {
			if (stream.eat('(')) {
				state.commentDepth = 1;
				return inComment(stream, state);
			}
			stream.skipToEnd();
			return 'comment';
		}
		if (c === '"' || c === "'") {
			state.string = { delim: c, raw: false };
			return inString(stream, state);
		}
		if (/\d/.test(c)) {
			stream.backUp(1);
			number(stream);
			return 'number';
		}
		if (IDENT_START.test(c)) {
			const upperStart = /[A-Z]/.test(c);
			let len = 1, next;
			while ((next = peekChar(stream)) != null && IDENT_CONT.test(next)) {
				// F', R', B' etc. start strings rather than continuing the identifier
				if (upperStart && len === 1 && next === "'") break;
				nextChar(stream);
				len++;
			}
			const word = stream.current().replace('🐉', '__internal_');
			if (word === 'B' || word === 'F' || word === 'R') {
				const q = stream.peek();
				if (q === '"' || q === "'") {
					stream.next();
					state.string = { delim: q, raw: word === 'R' };
					return inString(stream, state);
				}
			}
			if (keywordSet.has(word) || INTERNAL_KEYWORD.test(word)) return 'keyword';
			if (builtinSet.has(word)) return 'variableName.standard';
			return 'variableName';
		}
		if (c === '\\') {
			stream.eat('\\');
			return 'keyword';
		}
		if (c === ':') {
			stream.eat(':');
			return 'punctuation';
		}
		if (c === ',' || c === ';' || c === '`') return 'punctuation';
		if ('()[]{}'.includes(c)) return 'bracket';
		if (OPERATOR.test(c)) {
			stream.eatWhile(OPERATOR);
			return 'operator';
		}
		return null;
	},
	// Port of NoulithIndent: +1 after a line ending in an opener, -1 if this line starts with a closer.
	indent(state, textAfter, cx) {
		if (state.commentDepth > 0 || state.string) return null;
		const doc = cx.state.doc;
		let n = doc.lineAt(cx.pos).number;
		// when asked about the start of a line, "previous" is the line above; when
		// asked mid-line (pressing Enter), it's the text before the cursor
		let prev = doc.sliceString(doc.line(n).from, cx.pos);
		let prevFrom = doc.line(n).from;
		while (!/\S/.test(prev) && n > 1) {
			n--;
			prev = doc.line(n).text;
			prevFrom = doc.line(n).from;
		}
		if (!/\S/.test(prev)) return 0;
		let ind = cx.lineIndent(prevFrom);
		if (endsWithOpener(prev)) ind += cx.unit;
		if (/^\s*[\])}]/.test(textAfter)) ind -= cx.unit;
		return Math.max(ind, 0);
	},
	languageData: {
		commentTokens: { line: '#' },
		// not ' as well: that would make 'quoted strings' into words
		wordChars: '?',
		indentOnInput: /^\s*[\])}]$/,
	},
};

// whether the code on a line, comments aside, ends with an opening bracket
function endsWithOpener(text) {
	const stream = new StringStream(text, 4, 2);
	const state = parser.startState();
	let last = '';
	while (!stream.eol()) {
		stream.start = stream.pos;
		const type = parser.token(stream, state);
		if (type !== 'comment' && /\S/.test(stream.current())) last = stream.current();
	}
	return last === '(' || last === '[' || last === '{';
}

export const noulith = StreamLanguage.define(parser);
