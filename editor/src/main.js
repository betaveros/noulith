// Editor for the Noulith web page: CodeMirror 6 + optional vim bindings.
// Built into ../editor.js by `npm run build` and imported by index.html.
import { basicSetup } from 'codemirror';
import { Compartment, StateEffect, StateField, Prec } from '@codemirror/state';
import { EditorView, keymap, Decoration, placeholder } from '@codemirror/view';
import {
	autocompletion, completionKeymap,
	completeFromList, completeAnyWord, startCompletion, completionStatus,
	moveCompletionSelection, acceptCompletion,
} from '@codemirror/autocomplete';
import { vim, Vim, getCM } from '@replit/codemirror-vim';
import { noulith, keywords, builtins } from './noulith-lang.js';

// Everything else about the look and behavior is CodeMirror's basicSetup.
const theme = EditorView.theme({
	'&': { border: '1px solid #aaa', boxSizing: 'border-box' },
	'.cm-scroller': { minHeight: '8em', maxHeight: '75vh', overflow: 'auto' },
	'.cm-noulith-error': { textDecoration: 'underline wavy #c22', backgroundColor: '#ffe4e4' },
});

// --- error marks: underline the location named in an interpreter error ---
const setErrorMarks = StateEffect.define();
const errorMark = Decoration.mark({ class: 'cm-noulith-error' });
const errorField = StateField.define({
	create: () => Decoration.none,
	update(deco, tr) {
		for (const e of tr.effects) if (e.is(setErrorMarks)) return e.value;
		// stale as soon as the code changes
		return tr.docChanged ? Decoration.none : deco;
	},
	provide: f => EditorView.decorations.from(f),
});

// Locations look like "(expr 2:7-10)", "(2:6)" or "(... 3:1-5:2)"; lines and
// columns are 1-based and columns count chars, not UTF-16 units. A trace lists
// the innermost location first, then enclosing ones (often the whole program),
// so only the first is marked.
const LOC = /(\d+):(\d+)(?:-(?:(\d+):)?(\d+))?\)/g;
function locate(doc, lineNo, col) {
	if (lineNo < 1 || lineNo > doc.lines) return null;
	const line = doc.line(lineNo);
	const units = Array.from(line.text).slice(0, col - 1).join('').length;
	return Math.min(line.from + units, line.to);
}
function errorRanges(doc, message) {
	const ranges = [];
	for (const m of message.matchAll(LOC)) {
		const from = locate(doc, +m[1], +m[2]);
		let to = m[4] === undefined ? null : locate(doc, +(m[3] ?? m[1]), +m[4]);
		if (from == null) continue;
		if (to == null || to <= from) to = Math.min(from + 1, doc.length);
		if (to > from) {
			ranges.push(errorMark.range(from, to));
			break;
		}
	}
	return Decoration.set(ranges, true);
}

const completions = completeFromList([
	...keywords.map(label => ({ label, type: 'keyword' })),
	...builtins.map(label => ({ label, type: 'function' })),
]);
// words in the buffer that the list above doesn't already offer
const known = new Set([...keywords, ...builtins]);
function completeOtherWords(context) {
	const result = completeAnyWord(context);
	return result && { ...result, options: result.options.filter(o => !known.has(o.label)) };
}

function completeOrMove(view, forward) {
	if (completionStatus(view.state) === 'active') return moveCompletionSelection(forward)(view);
	if (getCM(view)?.state.vim?.insertMode) return startCompletion(view);
	return false; // not vim insert mode: leave Ctrl-N/P to vim or the browser
}

let exRegistered = false;

export function mount(textarea, { onChange, onRun } = {}) {
	const vimMode = new Compartment();
	// basicSetup turns these two on; each compartment holds the override that
	// turns one off again, and is empty while it's on
	const noTypingCompletion = new Compartment();
	const noCloseBrackets = new Compartment();
	const placeholderText = new Compartment();
	const run = () => { onRun?.(); return true; };

	const view = new EditorView({
		doc: textarea.value,
		extensions: [
			vimMode.of([]), // must precede other keymaps when enabled
			Prec.highest(keymap.of([
				{ key: 'Ctrl-Enter', run },
				{ key: 'Mod-Enter', run },
				// vim-style completion: Ctrl-N/P open the menu from insert mode and
				// move through it, Ctrl-Y accepts
				{ key: 'Ctrl-n', run: v => completeOrMove(v, true) },
				{ key: 'Ctrl-p', run: v => completeOrMove(v, false) },
				{ key: 'Ctrl-y', run: v => completionStatus(v.state) === 'active' && acceptCompletion(v) },
				// above the vim keymap so Enter/Escape/arrows reach an open completion
				// menu first; these all pass through when no menu is open
				...completionKeymap,
			])),
			noTypingCompletion.of([]),
			noCloseBrackets.of([]),
			placeholderText.of([]),
			basicSetup,
			noulith,
			noulith.data.of({ autocomplete: completions }),
			noulith.data.of({ autocomplete: completeOtherWords }),
			errorField,
			theme,
			EditorView.updateListener.of(update => {
				if (update.docChanged) onChange?.();
			}),
		],
	});
	textarea.parentNode.insertBefore(view.dom, textarea);
	textarea.style.display = 'none';

	if (!exRegistered) {
		exRegistered = true;
		Vim.defineEx('run', 'run', cm => cm.cm6.noulithRun?.());
	}
	view.noulithRun = run;

	return {
		getValue: () => view.state.doc.toString(),
		setValue(text) {
			view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: text } });
		},
		// text shown while the editor is empty; null removes it
		setPlaceholder(text) {
			view.dispatch({ effects: placeholderText.reconfigure(text ? placeholder(text) : []) });
		},
		focus: () => view.focus(),
		// off: the menu no longer opens as you type; Ctrl+Space (and Ctrl+N/P in
		// vim insert mode) still open it
		setAutocomplete(on) {
			view.dispatch({
				effects: noTypingCompletion.reconfigure(on ? [] : autocompletion({ activateOnTyping: false })),
			});
		},
		// off: an empty bracket list leaves basicSetup's closeBrackets nothing to do
		setCloseBrackets(on) {
			view.dispatch({
				effects: noCloseBrackets.reconfigure(on ? [] : noulith.data.of({ closeBrackets: { brackets: [] } })),
			});
		},
		setVim(on) {
			view.dispatch({ effects: vimMode.reconfigure(on ? vim({ status: true }) : []) });
		},
		// pass the interpreter's error text (or nothing to clear)
		markError(message) {
			view.dispatch({
				effects: setErrorMarks.of(message ? errorRanges(view.state.doc, message) : Decoration.none),
			});
		},
	};
}
