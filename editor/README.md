# Web editor

CodeMirror 6 with optional vim bindings (`@replit/codemirror-vim`) as a single
vendored `editor.js`.

    cd editor
    npm install
    npm run build

- `src/main.js` — editor setup; exports `mount(textarea, { onChange, onRun })`.
  Look and behavior are CodeMirror's `basicSetup` and default colors, plus the
  language, vim, the run key, error underlining, and a border and height.
- `src/noulith-lang.js` — stream tokenizer following `src/lex.rs`, and an
  indent rule ported from `vim/indent/noulith.vim`.
- `gen-builtins.mjs` — runs `keys(vars())` in the WASM from `../pkg` under
  node, so the builtin list matches the shipped interpreter. Rebuild after
  updating `pkg/`.

`index.html` imports `editor.js` and mounts it over the `<textarea>` on load.

`sw.js` serves the files in `urlsToCache` from its cache and never refreshes
them, so `editor.js` has to be listed there, and `CACHE_NAME` has to change
whenever `editor.js` (or anything else listed) does.

## Settings

The Editor button by the page title opens a panel with Vim, "Autocomplete"
(as you type) and "Auto-close brackets", each remembered in localStorage. The
last two are `basicSetup` defaults; turning one off adds an override in a
compartment (`setAutocomplete`, `setCloseBrackets`) rather than replacing
`basicSetup`. The panel also holds the GitHub token used by "Save to gist".

## Keys

- Ctrl/Cmd+Enter: run. In vim mode `:run` also runs.
- Completion (keywords, builtins, words in the buffer) opens as you type
  unless that is turned off, or with Ctrl+Space. In vim insert mode,
  Ctrl+N / Ctrl+P open and move through the menu, Ctrl+Y accepts.
- Tab is not bound, so it moves focus out of the editor. Ctrl/Cmd+] and
  Ctrl/Cmd+[ indent.
- Ctrl+F search, Ctrl+/ toggle `#` comment.
