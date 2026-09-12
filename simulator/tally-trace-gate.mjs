#!/usr/bin/env node
/*
 * tally-trace-gate.mjs — the Lean parity gate of the tally simulator.
 *
 *   node tally-trace-gate.mjs             build the driver's imports, run the driver, compare with the
 *                                         embedded corpus by sha256 and structure, replay every cell through
 *                                         the core and through the page's own inlined core, check every
 *                                         theorem on every applied transaction cell; exit 1 on any red
 *   node tally-trace-gate.mjs --selftest  seed every mutant in turn (including the cold control: a copy of
 *                                         the Lean tree without .lake, with and without the build step)
 *   node tally-trace-gate.mjs --update    regenerate simulator/tally-corpus.json from the driver (then rebuild the page)
 *
 * Run from a shell where `lake` is on PATH (`nix develop -c …`); `lake` is
 * spawned directly, never through a nested nix shell, so its stdout is the
 * driver's JSON and nothing else.
 */
import { readFileSync, writeFileSync, existsSync, mkdtempSync, cpSync, rmSync, readdirSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { tmpdir } from 'node:os';
import { fileURLToPath, pathToFileURL } from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const opt = name => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : null; };
const CORE_PATH = resolve(opt('--core') || join(HERE, 'tally-core.mjs'));
const PAGE_PATH = resolve(opt('--page') || join(HERE, 'tally.html'));
const CORPUS_PATH = resolve(opt('--corpus') || join(HERE, 'tally-corpus.json'));
const LEAN_DIR = resolve(opt('--lean') || join(HERE, '..', 'lean'));
const DRIVER = 'TallyTraceDriver.lean';
const SKIP_BUILD = args.includes('--skip-build');   // the cold control's needle; never green from a clean clone

const sha256 = s => createHash('sha256').update(s).digest('hex');
const core = await import(pathToFileURL(CORE_PATH).href + '?t=' + Date.now());

/* ---- the driver: build its imports, then run it ---------------------------- */
function importsOf(driverSrc) {
  return [...driverSrc.matchAll(/^import (Tally\.\w+)/gm)].map(m => m[1]);
}
function runDriver(leanDir, log) {
  const src = readFileSync(join(leanDir, DRIVER), 'utf8');
  const mods = importsOf(src);
  if (!mods.length) return { ok: false, err: 'the driver imports no Tally module' };
  if (!SKIP_BUILD) {
    const b = spawnSync('lake', ['build', ...mods], { cwd: leanDir, encoding: 'utf8', maxBuffer: 1 << 26 });
    log.push('  lake build ' + mods.join(' ') + ' → exit ' + b.status);
    if (b.status !== 0) return { ok: false, err: 'lake build failed:\n' + (b.stdout + b.stderr).slice(-2000) };
  } else log.push('  (build step skipped: --skip-build)');
  const r = spawnSync('lake', ['env', 'lean', DRIVER], { cwd: leanDir, encoding: 'utf8', maxBuffer: 1 << 28 });
  log.push('  lake env lean ' + DRIVER + ' → exit ' + r.status + ', ' + (r.stdout || '').length + ' bytes');
  if (r.status !== 0) return { ok: false, err: 'driver failed:\n' + (r.stdout + r.stderr).slice(-2000) };
  const text = r.stdout;
  if (!/^\{"schema":"tally-trace\/1"/.test(text)) return { ok: false, err: 'the driver did not print a corpus document: ' + text.slice(0, 200) };
  return { ok: true, text };
}

/* ---- the page's own inlined core ------------------------------------------ */
async function pageCore() {
  const { makeWindow, runPage } = await import(pathToFileURL(join(HERE, 'tally-minidom.mjs')).href);
  const html = readFileSync(PAGE_PATH, 'utf8');
  const win = makeWindow({ search: '' });
  runPage(html, win);
  if (!win.TALLY) throw new Error('the page did not export window.TALLY');
  return win.TALLY;
}

/* ---- the checks ------------------------------------------------------------ */
const checks = [];
const check = (name, fn) => checks.push({ name, fn });
let fresh = null;       // the driver's fresh output
let embedded = null;    // the corpus on disk (what the page embeds)

check('driver: the Lean driver builds its imports and prints a corpus', () => {
  const lines = [];
  const r = runDriver(LEAN_DIR, lines);
  if (!r.ok) return { ok: false, lines: [...lines, '  ' + r.err] };
  fresh = { text: r.text, json: JSON.parse(r.text), sha: sha256(r.text) };
  lines.push('  fresh corpus sha256 ' + fresh.sha + ' (' + fresh.json.stepCells.length + ' step cells, ' + fresh.json.txCells.length + ' tx cells)');
  return { ok: fresh.json.stepCells.length > 0 && fresh.json.txCells.length > 0, lines };
});

check('identity: the fresh corpus equals the embedded one by sha256 and by structure', () => {
  const lines = [];
  if (!fresh) return { ok: false, lines: ['  no fresh corpus'] };
  if (!existsSync(CORPUS_PATH)) return { ok: false, lines: ['  no embedded corpus at ' + CORPUS_PATH + ' (run --update)'] };
  const text = readFileSync(CORPUS_PATH, 'utf8');
  embedded = { text, json: JSON.parse(text), sha: sha256(text) };
  lines.push('  embedded sha256 ' + embedded.sha);
  lines.push('  fresh    sha256 ' + fresh.sha);
  const jsSha = core.sha256Hex(text);
  lines.push('  the core\'s own sha256 of the embedded text: ' + jsSha + (jsSha === embedded.sha ? ' (agrees with node:crypto)' : ' (DISAGREES with node:crypto)'));
  let structural = 0;
  const idx = new Map(fresh.json.txCells.map(c => [c.id, c]));
  for (const c of embedded.json.txCells) { const f = idx.get(c.id); if (!f || core.canon(f) !== core.canon(c)) structural++; }
  const idx2 = new Map(fresh.json.stepCells.map(c => [c.id, c]));
  for (const c of embedded.json.stepCells) { const f = idx2.get(c.id); if (!f || core.canon(f) !== core.canon(c)) structural++; }
  if (embedded.json.txCells.length !== fresh.json.txCells.length || embedded.json.stepCells.length !== fresh.json.stepCells.length) structural++;
  lines.push('  cells differing by structure: ' + structural);
  return { ok: fresh.sha === embedded.sha && structural === 0 && jsSha === embedded.sha, lines };
});

check('page: the page embeds this corpus (same sha256) and the Lean model identity', () => {
  const lines = [];
  if (!embedded) return { ok: false, lines: ['  no embedded corpus'] };
  if (!existsSync(PAGE_PATH)) return { ok: false, lines: ['  no page at ' + PAGE_PATH] };
  const html = readFileSync(PAGE_PATH, 'utf8');
  const m = /const LEAN_CORPUS_SHA256 = '([0-9a-f]{64})'/.exec(html);
  const id = /const LEAN_MODEL_SHA256 = \{ 'Tally\/Channel.lean': '([0-9a-f]{64})', 'Tally\/ChannelGoals.lean': '([0-9a-f]{64})', 'Tally\/ChannelInversions.lean': '([0-9a-f]{64})' \}/.exec(html);
  const chan = sha256(readFileSync(join(LEAN_DIR, 'Tally', 'Channel.lean'), 'utf8')), goals = sha256(readFileSync(join(LEAN_DIR, 'Tally', 'ChannelGoals.lean'), 'utf8')), inv = sha256(readFileSync(join(LEAN_DIR, 'Tally', 'ChannelInversions.lean'), 'utf8'));
  lines.push('  page corpus sha256: ' + (m ? m[1] : 'none') + (m && m[1] === embedded.sha ? ' (matches)' : ' (MISMATCH)'));
  lines.push('  page Lean identity: Channel.lean ' + (id ? id[1].slice(0, 12) : 'none') + '…, ChannelGoals.lean ' + (id ? id[2].slice(0, 12) : 'none') + '…, ChannelInversions.lean ' + (id ? id[3].slice(0, 12) : 'none') + '…');
  lines.push('  on disk:            Channel.lean ' + chan.slice(0, 12) + '…, ChannelGoals.lean ' + goals.slice(0, 12) + '…, ChannelInversions.lean ' + inv.slice(0, 12) + '…');
  return { ok: !!m && m[1] === embedded.sha && !!id && id[1] === chan && id[2] === goals && id[3] === inv, lines };
});

check('replay: every cell replays through the core with the Lean\'s result, and every theorem holds on every applied cell', () => {
  const lines = [];
  if (!fresh) return { ok: false, lines: ['  no fresh corpus'] };
  const r = core.checkCorpus(fresh.json);
  const n = fresh.json.stepCells.length + fresh.json.txCells.length;
  lines.push('  cells discovered ' + n + ', executed ' + (r.stepCells + r.txCells) + ': ' + r.applied + ' applied, ' + r.refused + ' refused, ' + r.theoremChecks + ' theorem rows checked');
  for (const x of r.reasons.slice(0, 20)) lines.push('  - ' + x);
  if (r.reasons.length > 20) lines.push('  … ' + (r.reasons.length - 20) + ' more');
  return { ok: !r.reasons.length && r.applied > 0 && r.refused > 0 && r.stepCells + r.txCells === n && n > 0, lines };
});

check('page replay: the page\'s own inlined core replays the corpus identically', async () => {
  const lines = [];
  if (!fresh) return { ok: false, lines: ['  no fresh corpus'] };
  const T = await pageCore();
  const r = T.replayCorpus(fresh.json);
  lines.push('  page core: ' + r.applied + ' applied, ' + r.refused + ' refused, ' + r.theoremChecks + ' theorem rows; ' + r.reasons.length + ' reason(s)');
  for (const x of r.reasons.slice(0, 10)) lines.push('  - ' + x);
  const same = T.LEAN_CORPUS_SHA256 === (embedded ? embedded.sha : null);
  lines.push('  page embeds sha256 ' + T.LEAN_CORPUS_SHA256 + (same ? ' (the embedded corpus)' : ' (NOT the embedded corpus)'));
  return { ok: !r.reasons.length && r.applied > 0 && r.refused > 0 && same, lines };
});

check('stories: every transaction step of every branch has a Lean cell in the fresh corpus, and the names of the goals file are the rows of the core', () => {
  const lines = [];
  if (!fresh) return { ok: false, lines: ['  no fresh corpus'] };
  const dir = join(HERE, 'tally-scenarios');
  let steps = 0, found = 0, agree = 0, fails = 0;
  for (const f of readdirSync(dir).filter(x => /^\d\d-.*\.json$/.test(x)).sort()) {
    const sc = JSON.parse(readFileSync(join(dir, f), 'utf8'));
    const r = core.checkScenario(sc, 'story ' + sc.story, fresh.json);
    for (const t of [...r.timeline, ...r.forks.flatMap(x => x.timeline)]) if (t.record && !t.record.boundary) { steps++; if (t.record.cell.found) { found++; if (t.record.cell.agrees) agree++; } }
    if (r.problems.length) { fails++; for (const p of r.problems.slice(0, 5)) lines.push('  - ' + p); }
  }
  lines.push('  transaction steps ' + steps + ', with a Lean cell ' + found + ', agreeing ' + agree);
  const names = ['ChannelGoals.lean', 'ChannelInversions.lean'].flatMap(f => [...readFileSync(join(LEAN_DIR, 'Tally', f), 'utf8').matchAll(/^theorem (\w+)/gm)].map(m => m[1]));
  const rows = core.THEOREMS.flatMap(t => t.lean);
  const missing = names.filter(n => !rows.includes(n)), extra = rows.filter(n => !names.includes(n));
  const dup = rows.filter((n, i) => rows.indexOf(n) !== i);
  lines.push('  theorems in the goals file ' + names.length + ', rows in the core ' + rows.length + (missing.length ? '; no row for ' + missing.join(' ') : '') + (extra.length ? '; rows naming no theorem ' + extra.join(' ') : '') + (dup.length ? '; named twice ' + dup.join(' ') : ''));
  return { ok: steps > 0 && found === steps && agree === steps && !fails && names.length > 0 && !missing.length && !extra.length && !dup.length, lines };
});

/* ---- run ------------------------------------------------------------------- */
async function runAll(list) {
  let fails = 0; const out = [];
  for (const c of list) {
    let r;
    try { r = await c.fn(); } catch (e) { r = { ok: false, lines: ['  threw: ' + (e && e.stack || e)] }; }
    if (!r.ok) fails++;
    out.push((r.ok ? 'PASS  ' : 'FAIL  ') + c.name);
    for (const l of r.lines || []) out.push(l);
  }
  out.push(fails ? `FAIL  ${fails} of ${list.length} checks red` : `PASS  all ${list.length} checks (discovered ${list.length}, executed ${list.length})`);
  return { fails, out };
}

if (args.includes('--update')) {
  const log = [];
  const r = runDriver(LEAN_DIR, log);
  console.log(log.join('\n'));
  if (!r.ok) { console.log(r.err); process.exit(1); }
  writeFileSync(CORPUS_PATH, r.text);
  console.log('wrote ' + CORPUS_PATH + ' sha256 ' + sha256(r.text) + '; now rebuild the page (node tally-build.mjs)');
  process.exit(0);
}

if (!args.includes('--selftest')) {
  const { fails, out } = await runAll(checks);
  console.log(out.join('\n'));
  process.exit(fails ? 1 : 0);
}

/* ---- self-test: every check red once, for its reason ------------------------ */
const self = [];
const gate = (extra, env) => spawnSync(process.execPath, [fileURLToPath(import.meta.url), ...extra], { encoding: 'utf8', maxBuffer: 1 << 28, env: { ...process.env, ...(env || {}) } });
const scratch = () => mkdtempSync(join(process.env.TALLY_SCRATCH || tmpdir(), 'tally-trace-'));
const expectRed = (name, run, needle) => self.push({ name, run, needle });

// the cold control: a copy of the Lean tree without .lake, built by the gate itself; then the build step removed
expectRed('cold: a Lean tree without .lake is byte-identical after the gate builds it', () => {
  const d = scratch(); const lean = join(d, 'lean'), sim = join(d, 'simulator');
  cpSync(LEAN_DIR, lean, { recursive: true, filter: p => !/\.lake(\/|$)/.test(p) });
  cpSync(join(HERE, 'tally-scenarios'), join(sim, 'tally-scenarios'), { recursive: true });
  const r = gate(['--lean', lean]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /PASS  all/);
expectRed('cold: with the build step removed the driver cannot run', () => {
  const d = scratch(); const lean = join(d, 'lean'), sim = join(d, 'simulator');
  cpSync(LEAN_DIR, lean, { recursive: true, filter: p => !/\.lake(\/|$)/.test(p) });
  cpSync(join(HERE, 'tally-scenarios'), join(sim, 'tally-scenarios'), { recursive: true });
  const r = gate(['--lean', lean, '--skip-build']);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  driver: [\s\S]*?driver failed/);
// a mutated Lean: the transcription and the corpus no longer agree → identity red (sha) and replay red (parity)
const mutateLean = (needleFrom, needleTo, expectMsg, title) => expectRed(title, () => {
  const d = scratch(); const lean = join(d, 'lean'), sim = join(d, 'simulator');
  cpSync(LEAN_DIR, lean, { recursive: true, filter: p => !/\.lake(\/|$)/.test(p) });
  cpSync(join(HERE, 'tally-scenarios'), join(sim, 'tally-scenarios'), { recursive: true });
  const p = join(lean, 'Tally', 'Channel.lean'); const s = readFileSync(p, 'utf8');
  if (!s.includes(needleFrom)) throw new Error('needle not found: ' + needleFrom);
  writeFileSync(p, s.replace(needleFrom, () => needleTo));
  const r = gate(['--lean', lean]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, expectMsg);
mutateLean('if n = 0 then .error .zeroAmount', 'if n = 1 then .error .zeroAmount', /FAIL  replay: [\s\S]*step cell grid\.0: Lean \{"error":"notAuthorised"\}, core \{"error":"zeroAmount"\}/, 'a mutated guard in Channel.lean (fund n = 1) reds the replay with the differing cell');
mutateLean('else if c.balance < n then .error .insufficientBalance\n      else if c.consts.payee ∈ v.signers then\n        .ok (some { c with stage := .active (d + n), balance := c.balance - n })', 'else if c.balance < n then .error .insufficientBalance\n      else if c.consts.payee ∈ v.signers then\n        .ok (some { c with stage := .active d, balance := c.balance - n })', /FAIL  replay: [\s\S]*Lean \{"ok":\{"balance"/, 'a mutated effect in Channel.lean (draw keeps the counter) reds the replay');
mutateLean('if ¬ nodupTags (tx.steps.map tagOf) then .error .duplicateChannel', 'if false then .error .duplicateChannel', /FAIL  replay: [\s\S]*tx cell txgrid\.\d+: Lean/, 'a mutated txFn (no duplicate check) reds the replay on a tx cell');
mutateLean('  else if 1 < tx.steps.length ∧ hasMutual tx.steps then .error .mutualNotSolo\n', '', /FAIL  replay: [\s\S]*tx cell txgrid\.\d+: Lean \{"ok":[\s\S]*core \{"error":"mutualNotSolo"\}/, 'a mutated txFn (solo-mutual guard dropped) reds the replay on the batch-mutual cell');
mutateLean('  | (c, .fund n) => if c.consts = p.destination ∧ c.consts.payer = .script s then n else 0', '  | (c, .fund n) => if c.consts = p.destination then n else 0', /FAIL  replay: [\s\S]*tx cell txgrid\.f02\.\d+: Lean \{"ok":[\s\S]*core \{"error":"notAuthorised"\}/, 'a mutated landedIn (any payer) accepts the F02 witness: the replay reds on that cell');
mutateLean('if consents v c.consts.payer ∧ consents v c.consts.payee then .ok next', 'if True ∧ True then .ok next', /FAIL  replay: [\s\S]*step cell grid\.\d+: Lean \{"ok":[\s\S]*core \{"error":"notAuthorised"\}/, 'a mutated mutual guard in Channel.lean (both consent always) reds the replay on the refused mutual cells');
expectRed('a core whose view consents every mentioned script (consentKey ignored) accepts the script-mutual the Lean refuses', () => {
  const d = scratch(); const p = join(d, 'core.mjs');
  const s = readFileSync(CORE_PATH, 'utf8');
  const needle = 'consents: scriptsMentioned(tx).filter(s => tx.keySigners.includes(envPolicy(env, s).consentKey)),';
  if (!s.includes(needle)) throw new Error('needle not found');
  writeFileSync(p, s.replace(needle, () => 'consents: scriptsMentioned(tx),'));
  const r = gate(['--core', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  replay: [\s\S]*tx cell txgrid\.\d+: Lean \{"error":"notAuthorised"\}, core \{"ok"/);
expectRed('a core whose landedIn drops the payer check accepts the F02 witness the Lean refuses', () => {
  const d = scratch(); const p = join(d, 'core.mjs');
  const s = readFileSync(CORE_PATH, 'utf8');
  const needle = "return (canon(c.consts) === canon(p.destination) && credEq(c.consts.payer, { script: { s } })) ? st.fund.n : 0;";
  if (!s.includes(needle)) throw new Error('needle not found');
  writeFileSync(p, s.replace(needle, () => "return (canon(c.consts) === canon(p.destination)) ? st.fund.n : 0;"));
  const r = gate(['--core', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  replay: [\s\S]*tx cell txgrid\.f02\.\d+: Lean \{"error":"notAuthorised"\}, core \{"ok"/);
// a corrupted embedded corpus: identity red
expectRed('a corrupted embedded corpus (one result flipped) reds the identity check', () => {
  const d = scratch(); const p = join(d, 'corpus.json');
  const t = readFileSync(CORPUS_PATH, 'utf8');
  const i = t.indexOf('"result":{"error":"zeroAmount"}'); if (i < 0) throw new Error('needle not found');
  writeFileSync(p, t.slice(0, i) + '"result":{"error":"wrongStage"}' + t.slice(i + '"result":{"error":"zeroAmount"}'.length));
  const r = gate(['--corpus', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  identity: [\s\S]*cells differing by structure: 1/);
// a corrupted Nat inside the corpus: replay red at the boundary, never a throw
expectRed('a corrupted corpus cell (a balance beyond 2^53 − 1) is refused by name, not rounded', () => {
  const d = scratch(); const p = join(d, 'corpus.json');
  const t = readFileSync(CORPUS_PATH, 'utf8');
  const i = t.indexOf('"balance":0,'); if (i < 0) throw new Error('needle not found');
  writeFileSync(p, t.slice(0, i) + '"balance":9007199254740992,' + t.slice(i + '"balance":0,'.length));
  const r = gate(['--corpus', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  identity/);
// a core that rounds: the replay reds on a theorem or a cell, the page replay reds
expectRed('a core with a wrong stepFn (fund pays the payee) reds the replay with the cell', () => {
  const d = scratch(); const p = join(d, 'core.mjs');
  const s = readFileSync(CORE_PATH, 'utf8');
  const needle = "else if (memCred(c.consts.payer, v.signers)) return ok({ ...c, balance: natAdd(c.balance, n, 'balance+n') });";
  if (!s.includes(needle)) throw new Error('needle not found');
  writeFileSync(p, s.replace(needle, () => "else if (memCred(c.consts.payee, v.signers)) return ok({ ...c, balance: natAdd(c.balance, n, 'balance+n') });"));
  const r = gate(['--core', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  replay: [\s\S]*step cell grid\.\d+: Lean \{"error":"notAuthorised"\}, core \{"ok"/);
expectRed('a core whose theorem row lies (fund_only_funds always holds) survives replay but reds the fabricated-violation control of the scenario gate; here: a row that throws reds the replay', () => {
  const d = scratch(); const p = join(d, 'core.mjs');
  const s = readFileSync(CORE_PATH, 'utf8');
  const needle = 'fund_only_funds: rec => over(';
  if (!s.includes(needle)) throw new Error('needle not found');
  writeFileSync(p, s.replace(needle, () => 'fund_only_funds: rec => { throw new Error("lamp defect"); }, fund_only_funds_unused: rec => over('));
  const r = gate(['--core', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  replay: [\s\S]*property fund_only_funds threw: lamp defect/);
// only the corpus constrains releasedBy's settle arm (no story settles through a script): the grid carries uncovered and below-minimum settle releases
expectRed('a core whose releasedBy ignores settles reds the replay on a settle-based release cell', () => {
  const d = scratch(); const p = join(d, 'core.mjs');
  const s = readFileSync(CORE_PATH, 'utf8');
  const needle = "  if (k === 'settle') return credEq(c.consts.payee, { script: { s } }) ? st.settle.n : 0;\n  return 0;\n}\n// def landedIn";
  if (!s.includes(needle)) throw new Error('needle not found');
  writeFileSync(p, s.replace(needle, () => "  return 0;\n}\n// def landedIn"));
  const r = gate(['--core', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  replay: [\s\S]*tx cell txgrid\.\d+: Lean \{"error":"notAuthorised"\}, core \{"ok"/);
expectRed('a page embedding a stale corpus sha reds the page check', () => {
  const d = scratch(); const p = join(d, 'page.html');
  const s = readFileSync(PAGE_PATH, 'utf8');
  const m = /const LEAN_CORPUS_SHA256 = '([0-9a-f]{64})'/.exec(s); if (!m) throw new Error('needle not found');
  writeFileSync(p, s.replace(m[0], () => "const LEAN_CORPUS_SHA256 = '" + '0'.repeat(64) + "'"));
  const r = gate(['--page', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  page: [\s\S]*\(MISMATCH\)/);
expectRed('a page whose inlined core was edited (draw pays nothing) reds the page replay', () => {
  const d = scratch(); const p = join(d, 'page.html');
  const s = readFileSync(PAGE_PATH, 'utf8');
  const needle = "return ok({ ...c, stage: { active: { drawn: d + n } }, balance: c.balance - n });";
  if (!s.includes(needle)) throw new Error('needle not found');
  writeFileSync(p, s.replace(needle, () => "return ok({ ...c, stage: { active: { drawn: d + n } }, balance: c.balance });"));
  const r = gate(['--page', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  page replay: [\s\S]*step cell/);
expectRed('a goals file with a theorem the core has no row for reds the stories check', () => {
  const d = scratch(); const lean = join(d, 'lean'), sim = join(d, 'simulator');
  cpSync(LEAN_DIR, lean, { recursive: true, filter: p => !/\.lake(\/|$)/.test(p) });
  cpSync(join(HERE, 'tally-scenarios'), join(sim, 'tally-scenarios'), { recursive: true });
  const p = join(lean, 'Tally', 'ChannelGoals.lean'); const s = readFileSync(p, 'utf8');
  writeFileSync(p, s.replace('theorem draw_no_premium', () => 'theorem draw_no_premium_renamed'));
  const r = gate(['--lean', lean]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  stories: [\s\S]*no row for draw_no_premium_renamed; rows naming no theorem draw_no_premium/);
expectRed('an emptied corpus (no cells) is red, never green', () => {
  const d = scratch(); const p = join(d, 'corpus.json');
  writeFileSync(p, '{"schema":"tally-trace/1","version":1,"stories":[],"stepCells":[],"txCells":[]}');
  const r = gate(['--corpus', p]);
  rmSync(d, { recursive: true, force: true });
  return r;
}, /FAIL  identity/);

let sfails = 0; const sout = [];
for (const m of self) {
  let r; let ok = false; let why = '';
  try { r = m.run(); const text = (r.stdout || '') + (r.stderr || ''); ok = m.needle.test(text) && (m.needle.source.startsWith('PASS') ? r.status === 0 : r.status !== 0); why = ok ? '' : ('exit ' + r.status + '; expected /' + m.needle.source.slice(0, 60) + '/; got:\n' + text.split('\n').filter(l => /^(PASS|FAIL)/.test(l)).join('\n')); }
  catch (e) { why = 'threw: ' + (e && e.message); }
  if (!ok) sfails++;
  sout.push((ok ? 'PASS  ' : 'FAIL  ') + 'selftest: ' + m.name + (why ? '\n    ' + why.replace(/\n/g, '\n    ') : ''));
}
sout.push(sfails ? `FAIL  ${sfails} of ${self.length} mutants did not red as expected` : `PASS  all ${self.length} mutants red for their reason (discovered ${self.length}, executed ${self.length})`);
console.log(sout.join('\n'));
process.exit(sfails ? 1 : 0);
