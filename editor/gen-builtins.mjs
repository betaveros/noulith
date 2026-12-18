// Asks the shipped WASM build for its global names (keys(vars())), so the
// editor's highlighting/completion list always matches ../pkg exactly.
// Run via `npm run builtins` (also part of `npm run build`).
import { readFileSync, writeFileSync } from 'node:fs';
import vm from 'node:vm';

const pkg = new URL('../pkg/', import.meta.url);
const ctx = vm.createContext({ console: { ...console, warn() {} }, TextDecoder, TextEncoder, WebAssembly, URL, crypto, performance, Date });
vm.runInContext(readFileSync(new URL('noulith.js', pkg), 'utf8') + '\n;globalThis.wasm_bindgen = wasm_bindgen;', ctx);
// (bare buffer rather than { module_or_path }: the object form's prototype check fails across vm realms)
await ctx.wasm_bindgen(readFileSync(new URL('noulith_bg.wasm', pkg)));

let out = '';
const err = ctx.wasm_bindgen.encapsulated_eval(
	'print(json_encode(keys(vars())))', new Uint8Array(), false, false,
	s => { out += s; }, () => {},
);
if (err) throw new Error(err);

// Only identifier-shaped names; operators are highlighted by character class.
const ident = /^[\p{L}_][\p{L}\p{N}_'?]*$/u;
const names = JSON.parse(out).filter(n => ident.test(n) && !n.startsWith('__internal')).sort();
writeFileSync(new URL('./src/builtins.json', import.meta.url), JSON.stringify(names) + '\n');
console.log(`builtins.json: ${names.length} names`);
