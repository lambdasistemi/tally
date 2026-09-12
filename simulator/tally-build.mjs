#!/usr/bin/env node
/*
 * tally-build.mjs — the inliner: the core's slices, the scenarios and the
 * corpus (with its sha256 and the Lean model identity) into the page, then
 * the docs copy.
 *
 *   node tally-build.mjs           write simulator/tally.html and docs/simulator/tally.html
 *   node tally-build.mjs --check   exit 1 when either differs from what the build would write (drift)
 *
 * The page's data blocks are the markers `/* @@CORE:<id>@@ *​/ … /* @@CORE:<id>:END@@ *​/`,
 * `@@SCENARIOS@@` and `@@CORPUS@@`; everything outside them is the page.
 */
import { readFileSync, writeFileSync, readdirSync, existsSync, mkdirSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const opt = name => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : null; };
const CORE = resolve(opt('--core') || join(HERE, 'tally-core.mjs'));
const PAGE = resolve(opt('--page') || join(HERE, 'tally.html'));
const DOCS = resolve(opt('--docs') || join(HERE, '..', 'docs', 'simulator', 'tally.html'));
const CORPUS = resolve(opt('--corpus') || join(HERE, 'tally-corpus.json'));
const SCEN = resolve(opt('--scenarios') || join(HERE, 'tally-scenarios'));
const LEAN = resolve(opt('--lean') || join(HERE, '..', 'lean'));
const sha256 = s => createHash('sha256').update(s).digest('hex');

export function slicesOf(coreText) {
  const out = {};
  for (const m of coreText.matchAll(/\/\* @@CORE:([a-z-]+)@@ \*\/\n([\s\S]*?)\/\* @@CORE:\1:END@@ \*\//g)) out[m[1]] = m[2];
  return out;
}
export function build(page, { coreText, scenarios, corpusText, lean }) {
  const slices = slicesOf(coreText);
  let out = page;
  const ids = [...page.matchAll(/\/\* @@CORE:([a-z-]+)@@ \*\//g)].map(m => m[1]);
  if (!ids.length) throw new Error('the page has no @@CORE markers');
  for (const id of ids) {
    if (!(id in slices)) throw new Error('the core has no slice ' + id);
    const re = new RegExp(`/\\* @@CORE:${id}@@ \\*/\\n[\\s\\S]*?/\\* @@CORE:${id}:END@@ \\*/`);
    if (!re.test(out)) throw new Error('slice ' + id + ' has no closing marker in the page');
    out = out.replace(re, () => `/* @@CORE:${id}@@ */\n${slices[id]}/* @@CORE:${id}:END@@ */`);
  }
  for (const id of Object.keys(slices)) if (!ids.includes(id)) throw new Error('the page does not inline the core slice ' + id);
  const scen = `const SCENARIOS = ${JSON.stringify(scenarios)};\n`;
  const corpus = `const LEAN_CORPUS_TEXT = ${JSON.stringify(corpusText)};\nconst LEAN_CORPUS_SHA256 = '${sha256(corpusText)}';\nconst LEAN_CORPUS = JSON.parse(LEAN_CORPUS_TEXT);\nconst LEAN_MODEL_SHA256 = { 'Tally/Channel.lean': '${lean.channel}', 'Tally/ChannelGoals.lean': '${lean.goals}', 'Tally/ChannelInversions.lean': '${lean.inversions}' };\n`;
  for (const [blk, text] of [['SCENARIOS', scen], ['CORPUS', corpus]]) {
    const re = new RegExp(`/\\* @@${blk}@@ \\*/\\n[\\s\\S]*?/\\* @@${blk}:END@@ \\*/`);
    if (!re.test(out)) throw new Error('no @@' + blk + '@@ block in the page');
    out = out.replace(re, () => `/* @@${blk}@@ */\n${text}/* @@${blk}:END@@ */`);
  }
  return out;
}
export function inputs() {
  const coreText = readFileSync(CORE, 'utf8');
  const scenarios = readdirSync(SCEN).filter(f => /^\d\d-.*\.json$/.test(f)).sort().map(f => JSON.parse(readFileSync(join(SCEN, f), 'utf8')));
  const corpusText = existsSync(CORPUS) ? readFileSync(CORPUS, 'utf8') : '{"schema":"tally-trace/1","version":0,"stories":[],"stepCells":[],"txCells":[]}';
  const lean = { channel: sha256(readFileSync(join(LEAN, 'Tally', 'Channel.lean'), 'utf8')), goals: sha256(readFileSync(join(LEAN, 'Tally', 'ChannelGoals.lean'), 'utf8')), inversions: sha256(readFileSync(join(LEAN, 'Tally', 'ChannelInversions.lean'), 'utf8')) };
  return { coreText, scenarios, corpusText, lean };
}

if (import.meta.url === new URL(process.argv[1], 'file:').href || process.argv[1] === fileURLToPath(import.meta.url)) {
  const page = readFileSync(PAGE, 'utf8');
  const out = build(page, inputs());
  if (args.includes('--check')) {
    const drift = [];
    if (out !== page) drift.push(PAGE + ' is not what the build writes (rebuild)');
    if (!existsSync(DOCS)) drift.push(DOCS + ' is missing');
    else if (readFileSync(DOCS, 'utf8') !== out) drift.push(DOCS + ' differs from the page');
    console.log(drift.length ? 'RED: ' + drift.join('; ') : 'GREEN: ' + PAGE + ' and ' + DOCS + ' are the build\'s output (' + out.length + ' bytes)');
    process.exit(drift.length ? 1 : 0);
  }
  writeFileSync(PAGE, out);
  mkdirSync(dirname(DOCS), { recursive: true });
  writeFileSync(DOCS, out);
  console.log('wrote ' + PAGE + ' and ' + DOCS + ' (' + out.length + ' bytes; corpus sha256 ' + sha256(inputs().corpusText).slice(0, 12) + '…)');
}
