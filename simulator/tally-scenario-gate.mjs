#!/usr/bin/env node
/*
 * tally-scenario-gate.mjs — the story suite of the tally simulator.
 *
 *   node tally-scenario-gate.mjs                 run every check; exit 1 on any red
 *   node tally-scenario-gate.mjs --core <path>   run against another core (a snapshot: a red-first control)
 *        --scenarios <dir> --clauses <json> --stories <md> --lean <dir> --page <html> --corpus <json>
 *   node tally-scenario-gate.mjs --selftest      seed every mutant in turn and require its specific red
 *   node tally-scenario-gate.mjs --matrix        print the distinctive-step matrix (refusals and theorems per story)
 *   node tally-scenario-gate.mjs --clauses-md    print the reconciliation table as markdown
 *
 * Every verdict computed from a count states how many rows it discovered and
 * how many it executed, requires them equal, and reds on zero.
 */
import { readFileSync, readdirSync, existsSync, writeFileSync, mkdtempSync, cpSync, rmSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { tmpdir } from 'node:os';
import { fileURLToPath, pathToFileURL } from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));
const args = process.argv.slice(2);
const opt = name => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : null; };
const CORE_PATH = resolve(opt('--core') || join(HERE, 'tally-core.mjs'));
const SCEN_DIR = resolve(opt('--scenarios') || join(HERE, 'tally-scenarios'));
const CLAUSES_PATH = resolve(opt('--clauses') || join(HERE, 'tally-clauses.json'));
const STORIES_PATH = resolve(opt('--stories') || join(HERE, 'TALLY-STORIES.md'));
const CORPUS_PATH = resolve(opt('--corpus') || join(HERE, 'tally-corpus.json'));
const LEAN_DIR = resolve(opt('--lean') || join(HERE, '..', 'lean'));
const PAGE_PATH = resolve(opt('--page') || join(HERE, 'tally.html'));
const DOCS_PATH = resolve(opt('--docs') || join(HERE, '..', 'docs', 'simulator', 'tally.html'));

const core = await import(pathToFileURL(CORE_PATH).href + '?t=' + Date.now());
const { canon, NAT_MAX } = core;

function loadScenarios(dir) {
  const files = readdirSync(dir).filter(f => /^\d\d-.*\.json$/.test(f)).sort();
  return files.map(f => ({ file: f, sc: JSON.parse(readFileSync(join(dir, f), 'utf8')) }));
}
const loadCorpus = path => (existsSync(path) ? JSON.parse(readFileSync(path, 'utf8')) : null);
const leanSrc = name => readFileSync(join(LEAN_DIR, 'Tally', name), 'utf8');
const GOAL_FILES = ['ChannelGoals.lean', 'ChannelInversions.lean'];
const goalTheorems = () => GOAL_FILES.flatMap(f => Object.entries(leanSpans(leanSrc(f))).filter(([, sp]) => sp.kind === 'theorem').map(([n]) => n));
const goalDefs = () => GOAL_FILES.flatMap(f => Object.entries(leanSpans(leanSrc(f))).filter(([, sp]) => sp.kind === 'def').map(([n]) => n));

/* ---- the Lean, parsed into declarations, arms and decision sites ------------- */
// top-level declarations: name → the source span (doc comments excluded)
export function leanSpans(src) {
  const lines = src.split('\n');
  const spans = {};
  let cur = null;
  for (let i = 0; i < lines.length; i++) {
    const m = /^(?:partial |private |noncomputable )?(def|theorem|structure|inductive|instance|abbrev|macro)\s+("?[\w.'«»]+"?)/.exec(lines[i]);
    if (m) { cur = m[2].replace(/[«»"]/g, ''); spans[cur] = { kind: m[1], start: i, lines: [] }; }
    else if (/^(end |\/-!|\/--|namespace |open |import |#print )/.test(lines[i])) { cur = null; continue; }
    if (cur) spans[cur].lines.push(lines[i]);
  }
  for (const k of Object.keys(spans)) spans[k].text = spans[k].lines.join('\n');
  return spans;
}
// the arms of a declaration that matches on a constructor: `  | .name …` at indent 2
export function armsOf(span) {
  const arms = {}; let cur = null;
  for (const l of span.lines) {
    const m = /^  \| \.(\w+)/.exec(l);
    if (m) { cur = '.' + m[1]; arms[cur] = []; }
    if (cur) arms[cur].push(l);
  }
  for (const k of Object.keys(arms)) arms[k] = { lines: arms[k], text: arms[k].join('\n') };
  return arms;
}
const squash = t => t.replace(/\s+/g, ' ').trim();
const splitAnd = c => { const out = []; let depth = 0, cur = ''; for (let i = 0; i < c.length; i++) { const ch = c[i]; if (ch === '(') depth++; if (ch === ')') depth--; if (depth === 0 && c.startsWith(' ∧ ', i)) { out.push(cur.trim()); cur = ''; i += 2; continue; } cur += ch; } out.push(cur.trim()); return out; };
// every `.error .X` of a text, with the guard that governs it: `if C then .error .X` (when), `if C then … else .error .X` (unless), `| _ => .error .X` (catchAll)
export function sitesOf(decl, arm, text) {
  const s = squash(text);
  const sites = [];
  const re = /\.error \.(\w+)/g;
  let m;
  // the accepting patterns of the arm's inner match: `| .ctor … =>` lines deeper than the arm's own header
  const accepting = [...text.matchAll(/^\s{4,}\| (\.\w+[^=]*?)\s*=>/gm)].map(x => '| ' + x[1].trim() + ' =>');
  while ((m = re.exec(s))) {
    const before = s.slice(0, m.index).trimEnd();
    const refusal = m[1];
    if (/\bthen$/.test(before)) {
      const k = before.lastIndexOf(' if '); const cond = before.slice(k + 4, before.length - 5).trim();
      for (const c of splitAnd(cond)) sites.push({ decl, arm, mode: 'when', text: c, refusal });
    } else if (/\belse$/.test(before)) {
      const k = before.lastIndexOf(' if '); const t = before.indexOf(' then ', k); const cond = before.slice(k + 4, t).trim();
      for (const c of splitAnd(cond)) sites.push({ decl, arm, mode: 'unless', text: c, refusal });
    } else if (/\| _ =>$/.test(before)) {
      sites.push({ decl, arm, mode: 'catchAll', text: '| _ => .error .' + refusal, refusal, accepting });
    } else sites.push({ decl, arm, mode: 'unknown', text: before.slice(-40), refusal });
  }
  return sites;
}
export function decisionSites(src) {
  const spans = leanSpans(src);
  const out = [];
  const stepFn = spans.stepFn; if (!stepFn) return { sites: out, spans, unplaced: ['no stepFn'] };
  const arms = armsOf(stepFn);
  for (const a of Object.keys(arms)) out.push(...sitesOf('stepFn', a, arms[a].text));
  if (spans.txFn) out.push(...sitesOf('txFn', null, spans.txFn.text));
  return { sites: out, spans, arms };
}
const siteKey = x => x.decl + '|' + (x.arm || '') + '|' + x.text;

/* ---- the stories: labelled bullets ------------------------------------------- */
export function storyBullets(md, labels) {
  const out = {};
  const secs = md.split(/^## (\d+)\. /m);
  for (let i = 1; i < secs.length; i += 2) {
    const n = Number(secs[i]); const body = secs[i + 1];
    out[n] = {};
    // a bullet is `- **Label**: …` plus its continuation lines (indented), up to a blank line or the next bullet
    let cur = null;
    for (const line of body.split('\n')) {
      const m = /^- \*\*([^*]+)\*\*: (.*)$/.exec(line);
      if (m) { cur = m[1]; out[n][cur] = m[2]; continue; }
      if (cur && /^\s+\S/.test(line)) { out[n][cur] += ' ' + line.trim(); continue; }
      cur = null;
    }
    for (const l of labels) out[n][l] = out[n][l] ? squash(out[n][l]) : null;
  }
  return out;
}

/* ---- the checks ------------------------------------------------------------- */
const checks = [];
const check = (name, fn) => checks.push({ name, fn });

check('stories: every branch replays as pinned, and every transaction step found its Lean cell', () => {
  const lines = [];
  const scen = loadScenarios(SCEN_DIR);
  const corpus = loadCorpus(CORPUS_PATH);
  let discovered = scen.length, executed = 0, fails = 0, steps = 0, cells = 0;
  for (const { file, sc } of scen) {
    const r = core.checkScenario(sc, 'story ' + sc.story, corpus);
    executed++;
    steps += r.stepsRun;
    for (const t of [...r.timeline, ...r.forks.flatMap(f => f.timeline)]) if (t.record && t.record.cell && t.record.cell.found) cells++;
    if (r.problems.length) { fails++; lines.push('  ' + file + ': ' + r.problems.length + ' problem(s)'); for (const p of r.problems.slice(0, 12)) lines.push('    - ' + p); if (r.problems.length > 12) lines.push('    … ' + (r.problems.length - 12) + ' more'); }
    else lines.push('  ' + file + ': ' + r.stepsRun + ' steps over ' + (1 + r.forks.length) + ' branch(es); shows ' + r.exhibited.length + ' theorems');
  }
  lines.push('  stories discovered ' + discovered + ', executed ' + executed + '; steps ' + steps + '; Lean cells found ' + cells);
  return { ok: discovered === executed && discovered > 0 && fails === 0 && steps > 0 && cells > 0, lines };
});

check('refusals: every Lean refusal name is asserted by some story step, and no step asserts an unknown name', () => {
  const lines = [];
  const scen = loadScenarios(SCEN_DIR);
  const asserted = new Map();
  for (const { sc } of scen) for (const branch of [sc.steps, ...(sc.forks || []).map(f => f.steps)]) for (const st of branch) if (st.expect && st.expect.ok === false && st.expect.reason) asserted.set(st.expect.reason, (asserted.get(st.expect.reason) || 0) + 1);
  const leanNames = core.LEAN_REASONS;
  let ok = leanNames.length > 0;
  for (const n of leanNames) { const c = asserted.get(n) || 0; if (!c) { ok = false; lines.push('  ' + n + ': never asserted'); } }
  for (const n of asserted.keys()) if (!core.REASONS.includes(n)) { ok = false; lines.push('  unknown refusal asserted: ' + n); }
  lines.push('  Lean refusal names discovered ' + leanNames.length + ', asserted ' + leanNames.filter(n => asserted.get(n)).length + ' (' + [...asserted].map(([k, v]) => k + '×' + v).join(' ') + ')');
  return { ok, lines };
});

check('Refusal: the core\'s LEAN_REASONS are exactly the constructors of `inductive Refusal` in Channel.lean', () => {
  const src = leanSrc('Channel.lean');
  const m = /inductive Refusal where\n([\s\S]*?)\n  deriving/.exec(src);
  const ctors = m ? [...m[1].matchAll(/^  \| (\w+)/gm)].map(x => x[1]) : [];
  const ok = ctors.length > 0 && canon(ctors.slice().sort()) === canon(core.LEAN_REASONS.slice().sort());
  return { ok, lines: ['  Lean: ' + ctors.join(' '), '  core: ' + core.LEAN_REASONS.join(' ')] };
});

check('guards: the core\'s guard table and the decision sites of stepFn / txFn agree both ways', () => {
  const lines = [];
  const src = leanSrc('Channel.lean');
  const { sites, total } = decisionSites(src);
  let ok = sites.length > 0;
  const claimed = new Map();
  for (const [name, entries] of Object.entries(core.LEAN_GUARDS)) for (const e of entries) {
    const k = siteKey(e);
    const hit = sites.find(s => siteKey(s) === k && s.mode === e.mode);
    if (!hit) { ok = false; lines.push('  table entry not found in the Lean: ' + name + ' ← ' + e.decl + ' ' + (e.arm || '') + ' [' + e.mode + '] ' + JSON.stringify(e.text)); continue; }
    if (hit.refusal !== name) { ok = false; lines.push('  table entry ' + name + ' names a site that refuses ' + hit.refusal + ': ' + k); }
    if (e.mode === 'catchAll' && canon(e.accepting || []) !== canon(hit.accepting)) { ok = false; lines.push('  catch-all ' + k + ': accepting patterns ' + JSON.stringify(hit.accepting) + ', table says ' + JSON.stringify(e.accepting)); }
    claimed.set(k + '|' + e.mode, (claimed.get(k + '|' + e.mode) || 0) + 1);
  }
  for (const s of sites) {
    const n = claimed.get(siteKey(s) + '|' + s.mode) || 0;
    if (s.mode === 'unknown') { ok = false; lines.push('  a refusal the parser could not place: ' + JSON.stringify(s)); }
    if (n !== 1) { ok = false; lines.push('  site claimed ' + n + ' time(s): ' + s.decl + ' ' + (s.arm || '') + ' [' + s.mode + '] ' + JSON.stringify(s.text) + ' → ' + s.refusal); }
  }
  const errs = (src.match(/\.error \.\w+/g) || []).length, placed = sites.filter(s => s.mode !== 'unknown');
  const distinctErrs = new Set(placed.map(s => s.decl + (s.arm || '') + s.mode + s.refusal + (s.mode === 'when' ? s.text : ''))).size;
  lines.push('  decision sites discovered ' + sites.length + ' (' + errs + ' `.error .X` occurrences in Channel.lean), table entries ' + Object.values(core.LEAN_GUARDS).flat().length + ', boundary names with no Lean site ' + Object.keys(core.LEAN_GUARDS).filter(k => !core.LEAN_GUARDS[k].length).length);
  if (errs !== placed.filter(s => s.mode !== 'unless' || true).length && errs !== distinctErrs) { /* informational: conjunct splitting makes sites ≥ occurrences */ }
  // every `.error .X` occurrence in the file sits inside stepFn or txFn
  const spans = leanSpans(src);
  for (const [name, sp] of Object.entries(spans)) if (!['stepFn', 'txFn'].includes(name) && /\.error \.\w+/.test(sp.text)) { ok = false; lines.push('  a refusal outside stepFn / txFn: ' + name); }
  // the definitions the core claims to transcribe are exactly the defs of the two files (the goals file's `drawnOf` included)
  const defs = [...Object.entries(spans).filter(([, s]) => s.kind === 'def' || s.kind === 'abbrev').map(([n]) => n), ...goalDefs()].filter(n => !['Key', 'Amount', 'Time', 'Tag', 'ScriptId'].includes(n));
  const missing = defs.filter(d => !core.TRANSCRIBED_DEFS.includes(d)), extra = core.TRANSCRIBED_DEFS.filter(d => !defs.includes(d));
  if (missing.length || extra.length) { ok = false; lines.push('  transcribed defs: missing ' + JSON.stringify(missing) + ', extra ' + JSON.stringify(extra)); }
  lines.push('  Lean defs ' + defs.length + ', transcribed ' + core.TRANSCRIBED_DEFS.length);
  return { ok, lines };
});

check('clauses: every labelled bullet of every story is covered by atomic claims, and every claim\'s tie holds', () => {
  const lines = [];
  const table = JSON.parse(readFileSync(CLAUSES_PATH, 'utf8'));
  const LABELS = table.labels;
  const md = readFileSync(STORIES_PATH, 'utf8');
  const bullets = storyBullets(md, LABELS);
  const scen = loadScenarios(SCEN_DIR);
  const corpus = loadCorpus(CORPUS_PATH);
  const src = leanSrc('Channel.lean');
  const { sites, spans, arms } = decisionSites(src);
  const theoremNames = goalTheorems();
  const problems = [];
  const atoms = table.atoms;
  // identities
  const ids = new Set();
  for (const a of atoms) { if (ids.has(a.id)) problems.push('duplicate atom id ' + a.id); ids.add(a.id); }
  for (const { sc, file } of scen) {
    const mine = atoms.filter(a => a.story === sc.story).map(a => a.id).sort();
    if (canon(mine) !== canon((sc.atoms || []).slice().sort())) problems.push(file + ': atoms declared ' + (sc.atoms || []).length + ', in the table ' + mine.length + ' (' + [...new Set([...mine, ...(sc.atoms || [])])].filter(x => !mine.includes(x) || !(sc.atoms || []).includes(x)).join(' ') + ')');
  }
  // bullets and coverage
  let covered = 0;
  for (const { sc } of scen) {
    const b = bullets[sc.story];
    if (!b) { problems.push('story ' + sc.story + ': no section in the stories'); continue; }
    for (const l of LABELS) {
      if (!b[l]) { problems.push('story ' + sc.story + ': no `' + l + '` bullet'); continue; }
      let text = b[l];
      const mine = atoms.filter(a => a.story === sc.story && a.bullet === l).sort((x, y) => y.clause.length - x.clause.length);
      for (const a of mine) { const i = text.indexOf(a.clause); if (i < 0) { problems.push(a.id + ': clause not in its bullet: ' + JSON.stringify(a.clause)); continue; } text = text.slice(0, i) + ' ' + text.slice(i + a.clause.length); }
      const rest = text.replace(/[\s;:.,()—]/g, '');
      if (rest) problems.push('story ' + sc.story + ' `' + l + '`: unclassified fragment ' + JSON.stringify(rest.slice(0, 60)));
      else covered++;
    }
  }
  // ties
  const results = new Map(scen.map(({ sc }) => [sc.story, { sc, r: core.checkScenario(sc, 'story ' + sc.story, corpus) }]));
  const entryOf = (story, m) => { const x = results.get(story); if (!x || !m) return null; const tl = m.branch ? (x.r.forks.find(f => f.id === m.branch) || {}).timeline : x.r.timeline; return tl ? tl[m.step] || null : null; };
  const inSpan = (decl, text) => spans[decl] && squash(spans[decl].text).includes(squash(text));
  const armText = (decl, arm) => (decl === 'stepFn' && arms[arm] ? squash(arms[arm].text) : decl === 'txFn' ? squash(spans.txFn.text) : null);
  let kinds = {};
  for (const a of atoms) {
    kinds[a.kind] = (kinds[a.kind] || 0) + 1;
    const P = msg => problems.push(a.id + ': ' + msg);
    const st = results.get(a.story); if (!st) { P('no scenario'); continue; }
    const entry = a.match ? entryOf(a.story, a.match) : null;
    if (a.match && !entry) { P('no step at ' + JSON.stringify(a.match)); continue; }
    if (a.match && !entry.record) { P('the matched step is not a transaction'); continue; }
    const rec = entry ? entry.record : null;
    switch (a.kind) {
      case 'seed': {
        const seed = st.sc.seed || {};
        for (const e of a.expect || []) {
          if (e.policy) { if (!(seed.policies || []).some(p => canon(p) === canon(e.policy))) P('seed has no policy ' + canon(e.policy)); continue; }
          if (e.cert) { if (!(seed.certs || []).some(c => Object.keys(e.cert).every(k => c[k] === e.cert[k]))) P('seed has no certificate ' + canon(e.cert)); continue; }
          const c = (seed.channels || []).find(x => x.consts.tag === e.tag);
          if (!c) { P('seed has no channel with tag ' + e.tag); continue; }
          if (e.balance !== undefined && c.balance !== e.balance) P('tag ' + e.tag + ' balance ' + c.balance + ', clause says ' + e.balance);
          if (e.drawn !== undefined && core.drawnOf(c.stage) !== e.drawn) P('tag ' + e.tag + ' drawn ' + core.drawnOf(c.stage) + ', clause says ' + e.drawn);
          if (e.payer && canon(c.consts.payer) !== canon(e.payer)) P('tag ' + e.tag + ' payer ' + canon(c.consts.payer));
          if (e.payee && canon(c.consts.payee) !== canon(e.payee)) P('tag ' + e.tag + ' payee ' + canon(c.consts.payee));
          if (e.payerKind && !(e.payerKind in c.consts.payer)) P('tag ' + e.tag + ' payer is not a ' + e.payerKind);
          if (e.payeeKind && !(e.payeeKind in c.consts.payee)) P('tag ' + e.tag + ' payee is not a ' + e.payeeKind);
          if (e.certKey !== undefined && c.consts.certKey !== e.certKey) P('tag ' + e.tag + ' certKey ' + c.consts.certKey);
        }
        break;
      }
      case 'guard': {
        const texts = a.texts || [a.text];
        if (a.decl === 'stepFn' || a.decl === 'txFn') {
          for (const t of texts) {
            const s = sites.find(x => x.decl === a.decl && (x.arm || null) === (a.arm || null) && x.text === t);
            if (!s) { P('not a decision site of ' + a.decl + ' ' + (a.arm || '') + ': ' + JSON.stringify(t)); continue; }
            if (a.reason && s.refusal !== a.reason) P('the site refuses ' + s.refusal + ', the clause says ' + a.reason);
          }
          if (!a.reason && !a.match) P('a guard needs a refusal name or a step');
          if (a.match && !rec.kinds.includes(a.arm.slice(1))) P('the matched step has no ' + a.arm + ' step');
        } else {
          for (const t of texts) if (!inSpan(a.decl, t)) P('text not in ' + a.decl + ': ' + JSON.stringify(t));
          if (a.match && !rec.ok) P('the matched step was refused ' + rec.reason);
          if (!a.match && !a.reason) P('a guard outside stepFn needs a step');
        }
        break;
      }
      case 'refusal': {
        if (!a.match) { P('a refusal needs a step'); break; }
        if (rec.ok) P('the matched step was accepted');
        else if (rec.reason !== a.reason) P('the matched step was refused ' + rec.reason + ', not ' + a.reason);
        const s = sites.find(x => x.decl === a.decl && (x.arm || null) === (a.arm || null) && x.text === a.text);
        if (!s) P('not a decision site of ' + a.decl + ' ' + (a.arm || '') + ': ' + JSON.stringify(a.text));
        else if (s.refusal !== a.reason) P('the site refuses ' + s.refusal + ', not ' + a.reason);
        if (a.decl === 'stepFn' && !rec.ok && rec.subs.length) { const last = rec.subs[rec.subs.length - 1]; if (!('error' in last.result)) P('no refusing step in the record'); else if ('.' + last.kind !== a.arm) P('the refusing step is a ' + last.kind + ', the clause names ' + a.arm); }
        if (a.decl === 'txFn' && a.reason === 'duplicateChannel' && rec.nodup !== false) P('txFn refused for another reason than duplicate tags');
        if (a.decl === 'txFn' && a.reason === 'mutualNotSolo' && rec.solo !== false) P('txFn refused for another reason than a mutual inside a batch');
        if (a.via && !inSpan(a.via.decl, a.via.text)) P('via text not in ' + a.via.decl + ': ' + JSON.stringify(a.via.text));
        break;
      }
      case 'post-state': {
        if (!a.match) { P('a post-state needs a step'); break; }
        if (!rec.ok) { P('the matched step was refused ' + rec.reason); break; }
        const at = armText(a.decl, a.arm); if (!at) { P('no arm ' + a.arm); break; }
        if (!at.includes(squash(a.text))) P('text not in the arm ' + a.arm + ': ' + JSON.stringify(a.text));
        const subs = rec.subs.filter(s => '.' + s.kind === a.arm);
        if (!subs.length) P('the matched step has no ' + a.arm + ' step');
        for (const s of subs) {
          if (a.gone) { if (s.result.ok !== null) P('the ' + a.arm + ' step did not take the channel off the ledger'); continue; }
          const changed = ['consts', 'stage', 'balance'].filter(f => canon(s.channel[f]) !== canon(s.result.ok[f]));
          if (canon(changed.sort()) !== canon((a.updates || []).slice().sort())) P('the step changed ' + JSON.stringify(changed) + ', the clause says ' + JSON.stringify(a.updates || []));
        }
        for (const [tag, e] of Object.entries(a.expect || {})) {
          const c = entry.session.ledger.channels.find(x => x.consts.tag === Number(tag));
          if (!c) { P('no channel ' + tag + ' after the step'); continue; }
          if (e.balance !== undefined && c.balance !== e.balance) P('tag ' + tag + ' balance ' + c.balance + ', the story says ' + e.balance);
          if (e.drawn !== undefined && core.drawnOf(c.stage) !== e.drawn) P('tag ' + tag + ' drawn ' + core.drawnOf(c.stage) + ', the story says ' + e.drawn);
          if (e.stage !== undefined && canon(c.stage) !== canon(e.stage)) P('tag ' + tag + ' stage ' + canon(c.stage));
          if (e.payee !== undefined && canon(c.consts.payee) !== canon(e.payee)) P('tag ' + tag + ' payee ' + canon(c.consts.payee));
        }
        break;
      }
      case 'verdict': {
        if (!theoremNames.includes(a.decl)) P('not a theorem of the goals file: ' + a.decl);
        if (!a.match) { P('a verdict needs a step'); break; }
        const row = rec.rows[a.decl];
        if (!row) P('no row for ' + a.decl);
        else if (!row.exhibited) P('the matched step does not exhibit ' + a.decl + ' (it shows ' + Object.keys(rec.rows).filter(n => rec.rows[n].exhibited).join(' ') + ')');
        else if (!row.holds) P(a.decl + ' broken on the matched step');
        else { const lamp = core.THEOREMS.find(t => t.lean.includes(a.decl)); if (!lamp || !rec.lamps[lamp.id].by.includes(a.decl)) P('the lamp does not name ' + a.decl + ' in `by`'); }
        break;
      }
      case 'no-guard': {
        const mine = sites.filter(x => x.decl === a.decl && x.arm === a.arm).map(x => x.text).sort();
        if (canon(mine) !== canon((a.sites || []).slice().sort())) P('the arm ' + a.arm + ' has sites ' + JSON.stringify(mine) + ', the clause says ' + JSON.stringify(a.sites));
        break;
      }
      case 'structure': {
        if (!inSpan(a.decl, a.text)) P('text not in ' + a.decl + ': ' + JSON.stringify(a.text));
        if (!a.match) P('a structure claim needs a step');
        break;
      }
      case 'transaction': {
        if (!a.match) { P('a transaction claim needs a step'); break; }
        if (a.expect && a.expect.keySigners && canon(rec.req.keySigners) !== canon(a.expect.keySigners)) P('keySigners ' + canon(rec.req.keySigners));
        break;
      }
      case 'omission': if (!a.note) P('an omission needs a note'); break;
      case 'overrule': if (!a.note) P('an overrule needs a note'); break;
      default: P('unknown kind ' + a.kind);
    }
  }
  for (const p of problems.slice(0, 40)) lines.push('  - ' + p);
  if (problems.length > 40) lines.push('  … ' + (problems.length - 40) + ' more');
  const expectedBullets = scen.length * LABELS.length;
  lines.push('  atoms ' + atoms.length + ' (' + Object.entries(kinds).map(([k, v]) => k + ' ' + v).join(', ') + '); bullets discovered ' + expectedBullets + ', covered ' + covered + '; stories ' + scen.length);
  return { ok: !problems.length && atoms.length > 0 && covered === expectedBullets && scen.length > 0, lines };
});

/* ---- exact Nat at every real entry point ------------------------------------- */
const K = k => ({ key: { k } }), S = s => ({ script: { s } });
const CH = (tag, payer, payee, certKey, balance, stage) => ({ consts: { tag, certKey, payer, payee, noticePeriod: 10 }, stage: stage || { active: { drawn: 0 } }, balance });
const clone = x => JSON.parse(JSON.stringify(x));
const setPath = (obj, path, v) => { const o = clone(obj); const ps = path.split('.'); let c = o; for (let i = 0; i < ps.length - 1; i++) c = c[ps[i]]; if (v === undefined) delete c[ps[ps.length - 1]]; else c[ps[ps.length - 1]] = v; return o; };
check('exact Nat: every entry point refuses a corrupted or out-of-bound value by name, and every sum that would leave the bound', () => {
  const lines = []; const problems = [];
  const ledger = { channels: [CH(1, K(1), K(2), 1, 100), CH(2, S(20), K(3), 2, 50)] };
  const env = [[20, { destination: CH(2, S(20), K(3), 2, 50).consts, carveOut: 0, minSweep: 10, consentKey: 2 }]];
  const req = { steps: [[1, { draw: { n: 40, cert: { key: 1, tag: 1, spent: 40 } } }]], keySigners: [2], lower: 5, upper: 5 };
  let n = 0;
  const expect = (label, r, reason, field) => { n++; if (!(r && r.ok === false && r.boundary === true && r.reason === reason && (field === undefined || r.field === field))) problems.push(label + ': expected ' + reason + '/' + field + ', got ' + (r ? r.reason + '/' + r.field + (r.boundary ? '' : ' (not a boundary refusal)') : 'nothing')); };
  const expectLean = (label, r, reason) => { n++; if (!(r && r.ok === false && !r.boundary && r.reason === reason)) problems.push(label + ': expected the Lean refusal ' + reason + ', got ' + (r ? r.reason + (r.boundary ? '/' + r.field : '') : 'nothing')); };
  const expectOk = (label, r) => { n++; if (!(r && r.ok === true)) problems.push(label + ': expected accepted, got ' + (r ? r.reason + '/' + r.field : 'nothing')); };
  // step: the ledger
  expect('ledger balance −1', core.step(setPath(ledger, 'channels.0.balance', -1), env, req), 'invalid-nat', 'ledger.channels[0].balance');
  expect('ledger balance 1.5', core.step(setPath(ledger, 'channels.0.balance', 1.5), env, req), 'invalid-nat', 'ledger.channels[0].balance');
  expect('ledger balance "5"', core.step(setPath(ledger, 'channels.0.balance', '5'), env, req), 'invalid-nat', 'ledger.channels[0].balance');
  expect('ledger balance 2^53', core.step(setPath(ledger, 'channels.0.balance', NAT_MAX + 1), env, req), 'invalid-nat', 'ledger.channels[0].balance');
  expect('ledger drawn −1', core.step(setPath(ledger, 'channels.0.stage.active.drawn', -1), env, req), 'invalid-nat', 'ledger.channels[0].stage.active.drawn');
  expect('ledger stage unknown ctor', core.step(setPath(ledger, 'channels.0.stage', { bogus: {} }), env, req), 'invalid-state', 'ledger.channels[0].stage.bogus');
  expect('ledger stage two ctors', core.step(setPath(ledger, 'channels.0.stage', { active: { drawn: 0 }, settled: null }), env, req), 'invalid-state', 'ledger.channels[0].stage');
  expect('ledger stranger field', core.step(setPath(ledger, 'channels.0.extra', 1), env, req), 'invalid-state', 'ledger.channels[0].extra');
  expect('ledger consts missing tag', core.step(setPath(ledger, 'channels.0.consts.tag', undefined), env, req), 'invalid-state', 'ledger.channels[0].consts.tag');
  expect('ledger payer k "x"', core.step(setPath(ledger, 'channels.0.consts.payer', { key: { k: 'x' } }), env, req), 'invalid-nat', 'ledger.channels[0].consts.payer.key.k');
  expect('ledger payer both', core.step(setPath(ledger, 'channels.0.consts.payer', { key: { k: 1 }, script: { s: 1 } }), env, req), 'invalid-state', 'ledger.channels[0].consts.payer');
  expect('ledger duplicate tag', core.step({ channels: [CH(1, K(1), K(2), 1, 1), CH(1, K(1), K(2), 1, 2)] }, env, req), 'invalid-state', 'ledger.channels[1].consts.tag');
  expect('ledger not a ledger', core.step({ channels: [CH(1, K(1), K(2), 1, 1)], extra: 1 }, env, req), 'invalid-state', 'ledger.extra');
  // step: the env
  expect('env duplicate script', core.step(ledger, [[20, env[0][1]], [20, env[0][1]]], req), 'invalid-policy', 'env[1].s');
  const dest = CH(2, S(20), K(3), 2, 50).consts;
  expect('env destination tag −1', core.step(ledger, [[20, { destination: { ...dest, tag: -1 }, carveOut: 0, minSweep: 0, consentKey: 0 }]], req), 'invalid-nat', 'env[0].policy.destination.tag');
  expect('env destination payer bad', core.step(ledger, [[20, { destination: { ...dest, payer: { key: { k: 'x' } } }, carveOut: 0, minSweep: 0, consentKey: 0 }]], req), 'invalid-nat', 'env[0].policy.destination.payer.key.k');
  expect('env destination stranger', core.step(ledger, [[20, { destination: { ...dest, extra: 1 }, carveOut: 0, minSweep: 0, consentKey: 0 }]], req), 'invalid-policy', 'env[0].policy.destination.extra');
  expect('env destinations (the old shape)', core.step(ledger, [[20, { destinations: [2], carveOut: 0, minSweep: 0 }]], req), 'invalid-policy', 'env[0].policy.destinations');
  expect('env carveOut 2^53', core.step(ledger, [[20, { destination: dest, carveOut: NAT_MAX + 1, minSweep: 0, consentKey: 0 }]], req), 'invalid-nat', 'env[0].policy.carveOut');
  expect('env consentKey not a Nat', core.step(ledger, [[20, { destination: dest, carveOut: 0, minSweep: 0, consentKey: 'x' }]], req), 'invalid-nat', 'env[0].policy.consentKey');
  expect('env stranger', core.step(ledger, [[20, { destination: dest, carveOut: 0, minSweep: 0, fee: 1 }]], req), 'invalid-policy', 'env[0].policy.fee');
  // step: the request
  expect('req unknown step ctor', core.step(ledger, env, setPath(req, 'steps.0.1', { steal: {} })), 'invalid-action', 'tx.steps[0].step.steal');
  expect('req draw without cert', core.step(ledger, env, setPath(req, 'steps.0.1', { draw: { n: 1 } })), 'invalid-action', 'tx.steps[0].step.draw.cert');
  expect('req cert spent −1', core.step(ledger, env, setPath(req, 'steps.0.1.draw.cert.spent', -1)), 'invalid-nat', 'tx.steps[0].step.draw.cert.spent');
  expect('req n 2^53', core.step(ledger, env, setPath(req, 'steps.0.1.draw.n', NAT_MAX + 1)), 'invalid-nat', 'tx.steps[0].step.draw.n');
  expect('req keySigners 1.5', core.step(ledger, env, setPath(req, 'keySigners', [1.5])), 'invalid-nat', 'tx.keySigners[0]');
  expect('req lower −1', core.step(ledger, env, setPath(req, 'lower', -1)), 'invalid-nat', 'tx.lower');
  expect('req upper missing', core.step(ledger, env, setPath(req, 'upper', undefined)), 'invalid-tx', 'tx.upper');
  expect('req unknown tag', core.step(ledger, env, setPath(req, 'steps.0.0', 9)), 'invalid-tx', 'tx.steps[0].tag');
  expect('req mutual next stranger', core.step(ledger, env, setPath(req, 'steps.0.1', { mutual: { next: { ...CH(1, K(1), K(2), 1, 1), x: 1 } } })), 'invalid-action', 'tx.steps[0].step.mutual.next.x');
  expect('req withdraw as object', core.step(ledger, env, setPath(req, 'steps.0.1', { withdraw: {} })), 'invalid-action', 'tx.steps[0].step.withdraw');
  // replay validates its origin even for an empty list
  expect('replay origin corrupted, empty list', core.replay(setPath(ledger, 'channels.0.balance', -1), env, []), 'invalid-nat', 'ledger.channels[0].balance');
  expect('replay env corrupted', core.replay(ledger, [[1.5, env[0][1]]], []), 'invalid-nat', 'env[0].s');
  // stepFnChecked / txFnChecked: the raw Lean entry points
  const view = { signers: [K(2)], consents: [], lower: 5, upper: 5 };
  const tryB = (fn) => { try { fn(); return null; } catch (e) { return e && e.boundary ? { ok: false, boundary: true, reason: e.reason, field: e.field } : { ok: false, reason: 'threw: ' + e.message }; } };
  expect('stepFn view stranger', tryB(() => core.stepFnChecked({ ...view, x: 1 }, ledger.channels[0], req.steps[0][1])), 'invalid-tx', 'view.x');
  expect('stepFn view signer bad', tryB(() => core.stepFnChecked({ ...view, signers: [{ key: { k: -1 } }] }, ledger.channels[0], req.steps[0][1])), 'invalid-nat', 'view.signers[0].key.k');
  expect('stepFn channel bad', tryB(() => core.stepFnChecked(view, setPath(ledger.channels[0], 'balance', 'x'), req.steps[0][1])), 'invalid-nat', 'channel.balance');
  expect('stepFn step bad', tryB(() => core.stepFnChecked(view, ledger.channels[0], { fund: { n: -1 } })), 'invalid-nat', 'step.fund.n');
  const tx = { steps: [[ledger.channels[0], req.steps[0][1]]], keySigners: [2], lower: 5, upper: 5 };
  expect('txFn tx stranger', tryB(() => core.txFnChecked(env, { ...tx, memo: 1 })), 'invalid-tx', 'tx.memo');
  expect('txFn tx channel bad', tryB(() => core.txFnChecked(env, setPath(tx, 'steps.0.0.balance', -1))), 'invalid-nat', 'tx.steps[0].channel.balance');
  expect('txFn env bad', tryB(() => core.txFnChecked([[20, { destination: 'x', carveOut: 0, minSweep: 0, consentKey: 0 }]], tx)), 'invalid-policy', 'env[0].policy.destination');
  // sums that would leave the bound: refused by name, never rounded
  const big = { channels: [CH(1, K(1), K(2), 1, NAT_MAX)] };
  expect('fund at the bound', core.step(big, [], { steps: [[1, { fund: { n: 1 } }]], keySigners: [1], lower: 0, upper: 0 }), 'invalid-nat', 'balance+n');
  expectLean('fund 0 at the bound is a Lean refusal, not a boundary one', core.step(big, [], { steps: [[1, { fund: { n: 0 } }]], keySigners: [1], lower: 0, upper: 0 }), 'zeroAmount');
  const bigDrawn = { channels: [CH(1, K(1), K(2), 1, 5, { active: { drawn: NAT_MAX } })] };
  expect('draw: counter + n at the bound', core.step(bigDrawn, [], { steps: [[1, { draw: { n: 1, cert: { key: 1, tag: 1, spent: NAT_MAX } } }]], keySigners: [2], lower: 0, upper: 0 }), 'invalid-nat', 'drawn+n');
  expectLean('draw: wrong tag is refused before the sum is computed', core.step(bigDrawn, [], { steps: [[1, { draw: { n: 1, cert: { key: 1, tag: 2, spent: NAT_MAX } } }]], keySigners: [2], lower: 0, upper: 0 }), 'certMismatch');
  expectOk('draw of the whole bound from a full channel is a valid Lean step', core.step(big, [], { steps: [[1, { draw: { n: NAT_MAX, cert: { key: 1, tag: 1, spent: NAT_MAX } } }]], keySigners: [2], lower: 0, upper: 0 }));
  const bigUnder = { channels: [CH(1, K(1), K(2), 1, 5, { underNotice: { drawn: NAT_MAX, noticeEnds: 1 } })] };
  expect('settle: counter + n at the bound', core.step(bigUnder, [], { steps: [[1, { settle: { n: 1, cert: { key: 1, tag: 1, spent: NAT_MAX } } }]], keySigners: [2], lower: 0, upper: 0 }), 'invalid-nat', 'drawn+n');
  expect('notice: upper + noticePeriod at the bound', core.step({ channels: [CH(1, K(1), K(2), 1, 5)] }, [], { steps: [[1, { notice: { noticeEnds: NAT_MAX } }]], keySigners: [1], lower: 0, upper: NAT_MAX }), 'invalid-nat', 'upper+noticePeriod');
  const twoScript = { channels: [CH(1, K(1), S(20), 1, NAT_MAX), CH(2, K(1), S(20), 1, NAT_MAX)] };
  const cert = (tag) => ({ key: 1, tag, spent: NAT_MAX });
  expect('drawnFrom: two draws whose sum leaves the bound', core.step(twoScript, [[20, { destination: dest, carveOut: 0, minSweep: 0, consentKey: 2 }]], { steps: [[1, { draw: { n: NAT_MAX, cert: cert(1) } }], [2, { draw: { n: 1, cert: cert(2) } }]], keySigners: [], lower: 0, upper: 0 }), 'invalid-nat', 'drawnFrom');
  expect('fundedInto + carveOut at the bound', core.step({ channels: [CH(1, K(1), S(20), 1, 100), CH(2, S(20), K(3), 2, 0)] }, [[20, { destination: dest, carveOut: NAT_MAX, minSweep: 0, consentKey: 0 }]], { steps: [[1, { draw: { n: 1, cert: { key: 1, tag: 1, spent: 1 } } }], [2, { fund: { n: 1 } }]], keySigners: [], lower: 0, upper: 0 }), 'invalid-nat', 'fundedInto+carveOut');
  // parseNat and the corpus verifier
  n++; if (core.parseNat('9007199254740991') !== NAT_MAX) problems.push('parseNat rejects the bound');
  n++; if (core.parseNat('9007199254740992') !== null) problems.push('parseNat accepts 2^53');
  n++; if (core.parseNat('-1') !== null || core.parseNat('1e3') !== null || core.parseNat('12345678901234567890') !== null) problems.push('parseNat accepts a non-Nat');
  const corpus = loadCorpus(CORPUS_PATH);
  if (corpus) {
    const okCell0 = corpus.txCells.find(c => 'ok' in c.result && c.result.ok.length && c.result.ok[0]);
    n++; if (!okCell0) problems.push('the corpus has no accepted transaction cell to corrupt');
    else { const okCell = clone(okCell0); okCell.result.ok[0].balance = -1; const bad = { schema: corpus.schema, version: corpus.version, stories: [], stepCells: [], txCells: [okCell] }; const r = core.checkCorpus(bad); if (!r.reasons.some(x => /corrupted: invalid-nat\/result\.ok\[0\]\.balance/.test(x))) problems.push('a corrupted corpus result is not refused by name: ' + r.reasons.join(' | ')); }
    const bad2 = clone(corpus); bad2.stepCells = bad2.stepCells.slice(0, 2); bad2.txCells = []; bad2.stepCells[0].channel.consts.tag = 1.5;
    const r2 = core.checkCorpus(bad2); n++; if (!r2.reasons.some(x => /corrupted: invalid-nat\/channel\.consts\.tag/.test(x))) problems.push('a corrupted corpus input is not refused by name');
    // a corrupted state must not be masked by a Lean refusal in the same cell
    const bad3 = clone(corpus); bad3.txCells = []; bad3.stepCells = [bad3.stepCells.find(c => 'error' in c.result)]; bad3.stepCells[0].channel.balance = 'x';
    const r3 = core.checkCorpus(bad3); n++; if (!r3.reasons.some(x => /corrupted/.test(x))) problems.push('a Lean-refused cell masks a corrupted state');
  } else { n++; problems.push('no corpus to corrupt'); }
  for (const p of problems) lines.push('  - ' + p);
  lines.push('  drives discovered ' + n + ', executed ' + n + ', failed ' + problems.length);
  return { ok: !problems.length && n > 40, lines };
});

/* ---- a seeded multi-channel generator ----------------------------------------- */
check('generator: 400 seeded random transactions over random ledgers never throw, always validate, never break a theorem, and replay as a fold', () => {
  const lines = []; const problems = [];
  // Park–Miller: every product stays under 2^53, so the stream is exact (a 1103515245 multiplier overflowed and degenerated — found by measuring the refusal mix)
  let s = 12345; const rnd = n => { s = (s * 48271) % 2147483647; return s % n; };
  const pick = xs => xs[rnd(xs.length)];
  const cred = () => (rnd(3) === 0 ? S(20 + rnd(2) * 10) : K(1 + rnd(4)));
  const stage = () => { const r = rnd(10); return r < 6 ? { active: { drawn: rnd(50) } } : r < 9 ? { underNotice: { drawn: rnd(50), noticeEnds: 90 + rnd(30) } } : 'settled'; };
  let ran = 0, accepted = 0, refused = 0;
  const reasons = new Map();
  for (let i = 0; i < 400; i++) {
    const nCh = 1 + rnd(3);
    const channels = []; for (let t = 1; t <= nCh; t++) channels.push({ consts: { tag: t, certKey: 1 + rnd(3), payer: cred(), payee: cred(), noticePeriod: rnd(15) }, stage: stage(), balance: rnd(120) });
    const ledger = { channels };
    const env = [[20, { destination: pick(ledger.channels).consts, carveOut: rnd(3), minSweep: rnd(12), consentKey: 2 }], [30, { destination: rnd(2) ? pick(ledger.channels).consts : { ...pick(ledger.channels).consts, certKey: 99 }, carveOut: 0, minSweep: rnd(5), consentKey: 3 }]];
    // one request against the ledger it will meet (a channel the previous transaction removed is not referenced by tag)
    const genReq = ledger => {
      // distinct channels most of the time (one in twelve transactions repeats a tag, to reach duplicateChannel)
      const order = ledger.channels.map(c => c.consts.tag).sort(() => rnd(2) - 0.5);
      const nSteps = 1 + rnd(Math.min(3, order.length));
      const tags = []; for (let j = 0; j < nSteps; j++) tags.push(rnd(12) === 0 ? pick(order) : order[j]);
      const lower = 80 + rnd(40), upper = lower + rnd(10);
      const steps = [];
      for (const tag of tags) {
        const c = ledger.channels.find(x => x.consts.tag === tag); const d = core.drawnOf(c.stage) || 0;
        const n = rnd(6) === 0 ? 0 : 1 + rnd(Math.max(1, c.balance + 5));       // sometimes 0 (zeroAmount), sometimes above the balance
        const spent = rnd(5) === 0 ? d + Math.max(0, n - 1 - rnd(3)) : d + n + rnd(10);   // sometimes below the counter + n (beyondCertified)
        const cert = { key: rnd(6) ? c.consts.certKey : c.consts.certKey + 1, tag: rnd(8) ? tag : tag + 1, spent };
        const period = c.consts.noticePeriod;
        const noticeEnds = rnd(4) === 0 ? upper + Math.max(0, period - 1 - rnd(3)) : upper + period + rnd(20);
        // mostly a step that fits the stage (so the inner guards are reached), sometimes any step (so wrongStage is)
        const sk = core.stageKind(c.stage);
        const fitting = sk === 'active' ? [{ fund: { n } }, { draw: { n, cert } }, { draw: { n, cert } }, { notice: { noticeEnds } }] : sk === 'underNotice' ? [{ settle: { n, cert } }, 'reclaim', 'reclaim'] : ['withdraw'];
        const any = [{ fund: { n } }, { draw: { n, cert } }, { notice: { noticeEnds } }, { settle: { n, cert } }, 'withdraw', 'reclaim', { mutual: { next: rnd(2) ? null : { ...c, balance: rnd(50) } } }];
        const st = rnd(4) === 0 ? pick(any) : pick(fitting);
        steps.push([tag, st]);
      }
      // the keys the transaction carries: usually the parties', sometimes none, sometimes strangers
      const parties = [...new Set(steps.flatMap(([tag]) => { const c = ledger.channels.find(x => x.consts.tag === tag); return [c.consts.payer, c.consts.payee].filter(x => 'key' in x).map(x => x.key.k); }))];
      const keySigners = rnd(5) === 0 ? [] : rnd(4) === 0 ? [1, 2, 3, 4].filter(() => rnd(2)) : parties.filter(() => rnd(6));
      return { steps, keySigners, lower, upper };
    };
    const reqs = []; let cur = ledger; const recs = [];
    for (let k = 0; k < 1 + rnd(2); k++) {
      const req = genReq(cur); reqs.push(req);
      let r;
      try { r = core.step(cur, env, req); } catch (e) { problems.push('step threw at iteration ' + i + ': ' + e.message); break; }
      ran++;
      recs.push(r);
      if (!core.REASONS.includes(r.reason) && r.reason !== null) problems.push('unknown reason ' + r.reason);
      if (r.boundary && !/ledger\.duplicate-tag/.test(r.field)) problems.push('a boundary refusal on valid input: ' + r.reason + '/' + r.field);
      if (r.ok) { accepted++; try { core.vLedger(r.post, 'post'); } catch (e) { problems.push('post ledger invalid: ' + e.message); } } else { refused++; reasons.set(r.reason, (reasons.get(r.reason) || 0) + 1); }
      const rows = core.theoremReport(r);
      for (const nme of Object.keys(rows)) { if (rows[nme].threw) problems.push('iteration ' + i + ': property ' + nme + ' ' + rows[nme].notes); else if (rows[nme].exhibited && !rows[nme].holds) problems.push('iteration ' + i + ': theorem ' + nme + ' BROKEN: ' + rows[nme].notes); }
      // determinism
      const r2 = core.step(cur, env, req);
      if (canon(core.resultOfRecord(r)) !== canon(core.resultOfRecord(r2)) || canon(r.post) !== canon(r2.post)) problems.push('non-deterministic step at iteration ' + i);
      if (!r.ok) break;
      cur = r.post;
    }
    let r1;
    try { r1 = core.replay(ledger, env, reqs); } catch (e) { problems.push('replay threw at iteration ' + i + ': ' + e.message); continue; }
    // replay = the fold
    const last = recs[recs.length - 1];
    if (last && ((r1.ok !== last.ok) || (r1.ok && canon(r1.ledger) !== canon(cur)) || (!r1.ok && r1.reason !== last.reason))) problems.push('replay disagrees with the fold at iteration ' + i);
  }
  for (const p of problems.slice(0, 10)) lines.push('  - ' + p);
  lines.push('  transactions executed ' + ran + ': ' + accepted + ' accepted, ' + refused + ' refused (' + [...reasons].map(([k, v]) => k + '×' + v).join(' ') + ')');
  const seen = new Set(reasons.keys());
  const missing = core.LEAN_REASONS.filter(r => !seen.has(r));
  if (missing.length) lines.push('  Lean refusals the generator never reached: ' + missing.join(' '));
  return { ok: !problems.length && ran >= 400 && accepted > 0 && refused > 0 && missing.length === 0, lines };
});

/* ---- the fabricated-violation controls: every lamp reds on a record it must ---- */
check('lamps: every theorem row reds on a fabricated record that violates it (or is listed with the mutant that reds it)', () => {
  const lines = []; const problems = [];
  const ch = CH(1, K(1), K(2), 1, 100), chS = CH(1, K(1), S(20), 1, 100), chB = CH(2, S(20), K(3), 2, 50);
  const view = { signers: [K(1), K(2)], consents: [], lower: 5, upper: 5 };
  const cert = { key: 1, tag: 1, spent: 40 };
  const sub = (i, channel, step, result, kind) => ({ i, tag: channel.consts.tag, channel, step, kind: kind || core.stepKind(step), result });
  const base = (subs, extra) => ({ ok: true, reason: null, tx: { steps: subs.map(s => [s.channel, s.step]), keySigners: [1, 2], lower: 5, upper: 5 }, env: [[20, { destination: chB.consts, carveOut: 0, minSweep: 10, consentKey: 2 }]], view, subs, result: subs.map(s => s.result.ok), kinds: subs.map(s => s.kind), nodup: true, solo: true, ...(extra || {}) });
  const V = {
    draw_no_premium: base([sub(0, ch, { draw: { n: 40, cert } }, { ok: { ...ch, stage: { active: { drawn: 40 } }, balance: 61 } })]),
    draw_bounded_by_cert: base([sub(0, ch, { draw: { n: 41, cert } }, { ok: { ...ch, stage: { active: { drawn: 41 } }, balance: 59 } })]),
    drawn_monotone: base([sub(0, { ...ch, stage: { active: { drawn: 40 } } }, { fund: { n: 5 } }, { ok: { ...ch, stage: { active: { drawn: 39 } }, balance: 105 } })]),
    stale_cert_moves_nothing: base([sub(0, { ...ch, stage: { active: { drawn: 40 } } }, { draw: { n: 0, cert } }, { ok: { ...ch, stage: { active: { drawn: 40 } }, balance: 99 } })]),
    cert_wrong_tag_refused: { ...base([sub(0, ch, { draw: { n: 1, cert: { ...cert, tag: 9 } } }, { error: 'notAuthorised' })]), ok: false, reason: 'notAuthorised', result: undefined },
    constants_preserved: base([sub(0, ch, { fund: { n: 5 } }, { ok: { ...ch, consts: { ...ch.consts, payee: K(9) }, balance: 105 } })]),
    fund_only_funds: base([sub(0, ch, { fund: { n: 5 } }, { ok: { ...ch, balance: 104 } })]),
    settle_bounded: base([sub(0, { ...ch, stage: { underNotice: { drawn: 0, noticeEnds: 50 } } }, { settle: { n: 41, cert } }, { ok: { ...ch, stage: 'settled', balance: 59 } })]),
    draw_requires_payee: { ...base([sub(0, ch, { draw: { n: 1, cert } }, { ok: { ...ch, stage: { active: { drawn: 1 } }, balance: 99 } })]), view: { signers: [K(1)], consents: [], lower: 5, upper: 5 } },
    payer_steps_require_payer: { ...base([sub(0, ch, { fund: { n: 5 } }, { ok: { ...ch, balance: 105 } })]), view: { signers: [K(2)], consents: [], lower: 5, upper: 5 } },
    mutual_requires_both: { ...base([sub(0, ch, { mutual: { next: null } }, { ok: null })]), view: { signers: [K(1)], consents: [], lower: 5, upper: 5 } },
    notice_respects_period: base([sub(0, ch, { notice: { noticeEnds: 14 } }, { ok: { ...ch, stage: { underNotice: { drawn: 0, noticeEnds: 14 } } } })]),
    reclaim_not_early: base([sub(0, { ...ch, stage: { underNotice: { drawn: 0, noticeEnds: 6 } } }, 'reclaim', { ok: null })]),
    withdraw_only_after_settle: base([sub(0, ch, 'withdraw', { ok: null })]),
    script_in_view: { ...base([sub(0, chS, { draw: { n: 40, cert } }, { ok: { ...chS, stage: { active: { drawn: 40 } }, balance: 60 } }), sub(1, chB, { fund: { n: 40 } }, { ok: { ...chB, balance: 90 } })]), view: { signers: [], lower: 5, upper: 5 } },
    sweep_accepted: { ...base([sub(0, ch, { draw: { n: 40, cert } }, { ok: { ...ch, stage: { active: { drawn: 40 } }, balance: 60 } }), sub(1, CH(2, K(2), K(3), 2, 50), { fund: { n: 40 } }, { ok: { ...CH(2, K(2), K(3), 2, 50), balance: 90 } })]), result: [{ ...ch, stage: { active: { drawn: 40 } }, balance: 60 }, { ...CH(2, K(2), K(3), 2, 50), balance: 91 }] },
    sweep_needs_no_key: null, sweep_with_key: null,   // set below (a fabricated wrong result)
    stepAll_ok_of_mem: base([sub(0, ch, { fund: { n: 5 } }, { error: 'notAuthorised' })]),
    exists_release_pos: null,   // exhibits only (see STRUCTURAL)
    policy_of_release: null,    // set below
    pinned_destination: { ...base([sub(0, chS, { draw: { n: 40, cert } }, { ok: { ...chS, stage: { active: { drawn: 40 } }, balance: 60 } }), sub(1, chB, { fund: { n: 10 } }, { ok: { ...chB, balance: 60 } })]), view: { signers: [S(20)], consents: [], lower: 5, upper: 5 } },
    min_sweep_enforced: { ...base([sub(0, chS, { draw: { n: 5, cert } }, { ok: { ...chS, stage: { active: { drawn: 5 } }, balance: 95 } }), sub(1, chB, { fund: { n: 5 } }, { ok: { ...chB, balance: 55 } })]), view: { signers: [S(20)], consents: [], lower: 5, upper: 5 } },
    hasTag_iff: null, nodupTags_cons: null, nodupTags_ne: null,
    no_serial_hop: base([sub(0, ch, { fund: { n: 5 } }, { ok: { ...ch, balance: 105 } }), sub(1, ch, { draw: { n: 5, cert } }, { ok: { ...ch, stage: { active: { drawn: 5 } }, balance: 100 } })]),
    key_payee_needs_key: { ...base([sub(0, ch, { draw: { n: 5, cert } }, { ok: { ...ch, stage: { active: { drawn: 5 } }, balance: 95 } })]), tx: { steps: [[ch, { draw: { n: 5, cert } }]], keySigners: [], lower: 5, upper: 5 } },
  };
  // the rows that have no fabricated red are structural: the mutant of --selftest that reds each (recorded in the ledger)
  // exists_release_pos is exhibits-only: both sides of the lemma are computed from the record's own list, so no record can violate it
  const STRUCTURAL = { consents_key: "core: a key's consent is defined as its membership in the signers (both sides of the row read the same view)", consents_script: "core: a script's consent is defined as its membership in the consents list", not_mutual_of_isMutual_false: 'core: isMutual and the step kind are the same function of the step', exists_release_pos: 'exhibits only — a lemma about the list the record carries; no fabricated record can violate it', hasTag_iff: 'core: hasTag always false', nodupTags_cons: 'core: hasTag always false', nodupTags_ne: 'core: nodupTags always true' };
  // sweep rows: fabricated wrong result
  const sweepRec = (a, b, keys) => ({ ...base([sub(0, a, { draw: { n: 40, cert } }, { ok: { ...a, stage: { active: { drawn: 40 } }, balance: 60 } }), sub(1, b, { fund: { n: 40 } }, { ok: { ...b, balance: 90 } })]), tx: { steps: [[a, { draw: { n: 40, cert } }], [b, { fund: { n: 40 } }]], keySigners: keys, lower: 5, upper: 5 }, result: [{ ...a, stage: { active: { drawn: 40 } }, balance: 60 }, { ...b, balance: 89 }] });
  V.sweep_needs_no_key = { ...sweepRec(chS, chB, []), view: { signers: [S(20)], consents: [], lower: 5, upper: 5 } };
  V.sweep_with_key = { ...sweepRec(ch, CH(2, K(2), K(3), 2, 50), [2]), view: { signers: [K(2)], consents: [], lower: 5, upper: 5 } };
  V.policy_of_release = { ...base([sub(0, chS, { draw: { n: 40, cert } }, { ok: { ...chS, stage: { active: { drawn: 40 } }, balance: 60 } })]), env: [[20, { destination: core.DEFAULT_POLICY.destination, carveOut: 0, minSweep: 0, consentKey: 0 }]], view: { signers: [S(20)], consents: [], lower: 5, upper: 5 } };
  // the rows of the repair slice
  V.cert_wrong_key_refused = { ...base([sub(0, ch, { draw: { n: 1, cert: { ...cert, key: 9 } } }, { error: 'notAuthorised' })]), ok: false, reason: 'notAuthorised', result: undefined };
  V.mutual_needs_consent = { ...base([sub(0, chS, { mutual: { next: null } }, { ok: null })]), tx: { steps: [[chS, { mutual: { next: null } }]], keySigners: [1], lower: 5, upper: 5 }, view: { signers: [K(1), S(20)], consents: [], lower: 5, upper: 5 } };
  V.stepAll_of_txFn = { ...base([sub(0, ch, { fund: { n: 5 } }, { ok: { ...ch, balance: 105 } })]), result: [{ ...ch, balance: 106 }] };
  V.released_eq_releasedBy = base([sub(0, chS, { draw: { n: 40, cert } }, { ok: { ...chS, stage: { active: { drawn: 40 } }, balance: 59 } })]);
  V.releasedAll_eq_drawn = { ...base([sub(0, chS, { draw: { n: 40, cert } }, { ok: { ...chS, stage: { active: { drawn: 40 } }, balance: 60 } })]), result: [{ ...chS, stage: { active: { drawn: 40 } }, balance: 59 }] };
  V.script_release_bounded = { ...base([sub(0, chS, { draw: { n: 40, cert } }, { ok: { ...chS, stage: { active: { drawn: 40 } }, balance: 60 } }), sub(1, chB, { fund: { n: 10 } }, { ok: { ...chB, balance: 60 } })]), view: { signers: [S(20)], consents: [], lower: 5, upper: 5 } };
  V.fund_ok_iff = base([sub(0, ch, { fund: { n: 5 } }, { ok: { ...ch, balance: 104 } })]);
  V.draw_ok_iff = base([sub(0, ch, { draw: { n: 101, cert: { ...cert, spent: 200 } } }, { ok: { ...ch, stage: { active: { drawn: 101 } }, balance: 0 } })]);
  V.notice_ok_iff = base([sub(0, ch, { notice: { noticeEnds: 14 } }, { ok: { ...ch, stage: { underNotice: { drawn: 0, noticeEnds: 14 } } } })]);
  V.settle_ok_iff = base([sub(0, { ...ch, stage: { underNotice: { drawn: 0, noticeEnds: 50 } } }, { settle: { n: 10, cert } }, { ok: { ...ch, stage: { underNotice: { drawn: 0, noticeEnds: 50 } }, balance: 90 } })]);
  V.withdraw_ok_iff = base([sub(0, { ...ch, stage: 'settled' }, 'withdraw', { ok: { ...ch, stage: 'settled' } })]);
  V.reclaim_ok_iff = base([sub(0, { ...ch, stage: { underNotice: { drawn: 0, noticeEnds: 6 } } }, 'reclaim', { ok: null })]);
  V.mutual_ok_iff = { ...base([sub(0, ch, { mutual: { next: null } }, { ok: null })]), view: { signers: [K(1)], consents: [], lower: 5, upper: 5 } };
  V.txFn_ok_iff = { ...base([sub(0, ch, { fund: { n: 5 } }, { ok: { ...ch, balance: 105 } }), sub(1, ch, { fund: { n: 5 } }, { ok: { ...ch, balance: 105 } })]) };
  const goalNames = goalTheorems();
  const lampNames = core.THEOREMS.flatMap(t => t.lean);
  for (const nm of goalNames) { const k = lampNames.filter(x => x === nm).length; if (k !== 1) problems.push(nm + ': named by ' + k + ' lamp(s), expected exactly one'); }
  for (const nm of lampNames) if (!goalNames.includes(nm)) problems.push(nm + ': a lamp names a declaration the goals file does not have');
  let n = 0, reds = 0;
  for (const th of core.THEOREMS) for (const name of th.lean) {
    n++;
    const rec = V[name];
    if (!rec) { if (STRUCTURAL[name]) { lines.push('  ' + name + ': no fabricated red; structural, redded by mutant "' + STRUCTURAL[name] + '"'); continue; } problems.push(name + ': no fabricated record and not listed as structural'); continue; }
    const rows = core.theoremReport(rec);
    const row = rows[name];
    if (!row) { problems.push(name + ': no row'); continue; }
    if (!row.exhibited) { problems.push(name + ': the fabricated record does not exhibit it (' + row.notes + ')'); continue; }
    if (row.holds) { problems.push(name + ': holds on a record that violates it'); continue; }
    reds++;
  }
  for (const p of problems) lines.push('  - ' + p);
  lines.push('  rows discovered ' + n + ', fabricated reds ' + reds + ', structural ' + Object.keys(STRUCTURAL).length);
  return { ok: !problems.length && n > 0 && reds + Object.keys(STRUCTURAL).length === n, lines };
});

/* ---- build drift ---------------------------------------------------------------- */
check('build: the page and the docs copy are exactly what the inliner writes', async () => {
  const lines = [];
  const b = await import(pathToFileURL(join(HERE, 'tally-build.mjs')).href);
  if (!existsSync(PAGE_PATH)) return { ok: false, lines: ['  no page at ' + PAGE_PATH] };
  const page = readFileSync(PAGE_PATH, 'utf8');
  const inp = b.inputs();
  inp.coreText = readFileSync(CORE_PATH, 'utf8');
  const out = b.build(page, inp);
  const drift = [];
  if (out !== page) drift.push('the page is not what the build writes');
  if (!existsSync(DOCS_PATH)) drift.push('no docs copy at ' + DOCS_PATH); else if (readFileSync(DOCS_PATH, 'utf8') !== out) drift.push('the docs copy differs');
  const ids = [...page.matchAll(/\/\* @@CORE:([a-z-]+)@@ \*\//g)].map(m => m[1]);
  lines.push('  slices inlined ' + ids.join(' ') + '; ' + (drift.length ? drift.join('; ') : 'no drift'));
  return { ok: !drift.length && ids.length >= 5, lines };
});

/* ---- the page smoke under the minimal DOM ------------------------------------- */
const IDS = ['story-picker', 'story-goal', 'tree', 'hist-first', 'hist-prev', 'btn-play', 'hist-next', 'hist-last', 'btn-coda', 'scrub', 'pos', 'where', 'pots', 'hub', 'pots-dl', 'narration', 'branches', 'next-moves', 'act-form', 'act-fields', 'act-why', 'act-submit', 'act-cancel', 'refused-moves', 'refused-summary', 'refused-list', 'scene-drawer', 'scene', 'lamps', 'found', 'ledger', 'act-drawer', 'actors', 'actor-blurb', 'ev-kind', 'ev-a', 'ev-b', 'ev-c', 'ev-add', 'ev-rows', 'numbers-drawer', 'state-name', 'datum', 'bars', 'verdict', 'conjuncts', 'chart-drawer', 'value-chart', 'money-drawer', 'balances', 'flows', 'about-drawer', 'selftest-out', 'slot-now', 'slot-input', 'slot-plus1', 'slot-plusw', 'slot-msg', 'btn-theme', 'btn-reset', 'hud', 'toast'];
async function smoke() {
  const { makeWindow, runPage } = await import(pathToFileURL(join(HERE, 'tally-minidom.mjs')).href);
  const html = readFileSync(PAGE_PATH, 'utf8');
  const problems = []; const lines = [];
  const win = makeWindow({ search: '' });
  runPage(html, win);
  win.drain();
  const doc = win.document, $ = id => doc.getElementById(id);
  for (const id of IDS) if (!$(id)) problems.push('missing element #' + id);
  const T = win.TALLY; if (!T) { problems.push('no window.TALLY'); return { problems, lines }; }
  const picker = $('story-picker');
  // one option per story, plus free play (and any challenge)
  if (picker) { const vals = picker.options.map(o => o.value); if (!vals.includes('')) problems.push('the picker has no free-play entry'); for (const sc of T.SCENARIOS) if (!vals.includes(String(sc.story))) problems.push('the picker has no entry for story ' + sc.story); if (picker.options.length < T.SCENARIOS.length + 1) problems.push('picker offers ' + picker.options.length + ' entries for ' + T.SCENARIOS.length + ' stories'); }
  if (!T.SCENARIOS.length) problems.push('no stories embedded');
  let steps = 0, cells = 0, lampsThrew = 0, forkSwitches = 0;
  for (const sc of T.SCENARIOS) {
    picker.value = String(sc.story); picker.dispatchEvent(new win.Event('change'));
    win.drain();
    if (T.app.story !== sc) problems.push('story ' + sc.story + ' did not load through the picker');
    let guard = 0;
    while (!$('hist-next').disabled && guard++ < 200) { $('hist-next').click(); win.drain(); }
    for (const n of T.app.nodes) if (n.record) { steps++; if (n.record.cell && n.record.cell.found) cells++; for (const id of Object.keys(n.record.lamps)) if (n.record.lamps[id].threw) lampsThrew++; }
    if ($('tree').querySelectorAll('.node').length !== T.app.nodes.length) problems.push('story ' + sc.story + ': tree draws ' + $('tree').querySelectorAll('.node').length + ' nodes for ' + T.app.nodes.length);
    if (!$('where').textContent.trim()) problems.push('story ' + sc.story + ': the where-strip is empty');
    // switch a branch where the tree forks
    const forkNode = [...$('tree').querySelectorAll('.node')].find(g => g.querySelector('.fork'));
    if (forkNode) { forkNode.dispatchEvent(new win.Event('click')); win.drain(); const chips = $('branches').querySelectorAll('.branch'); if (chips.length < 2) problems.push('story ' + sc.story + ': fork node offers ' + chips.length + ' continuations'); else { chips[chips.length - 1].click(); win.drain(); forkSwitches++; } }
    if ($('scene').querySelectorAll('[data-obj]').length < 5) problems.push('story ' + sc.story + ': the scene draws ' + $('scene').querySelectorAll('[data-obj]').length + ' entities');
    if (!$('ledger').querySelectorAll('.thm[data-id]').length) problems.push('no lamps drawn');
  }
  if (cells !== steps) problems.push('story steps with a Lean cell: ' + cells + ' of ' + steps);
  if (lampsThrew) problems.push('lamps that threw: ' + lampsThrew);
  // free play: a move offered, its form opened, submitted through the button
  picker.value = ''; picker.dispatchEvent(new win.Event('change')); win.drain();
  const acts = $('next-moves').querySelectorAll('.act[data-kind]');
  if (!acts.length) problems.push('free play offers no move');
  else {
    const before = T.app.nodes.length;
    acts[0].click(); win.drain();
    if ($('act-form').hidden) problems.push('choosing a move did not open its form');
    $('act-submit').click(); win.drain();
    if (T.app.nodes.length !== before + 1) problems.push('submitting a move did not add a node (' + before + ' → ' + T.app.nodes.length + ')');
    const rec = T.app.nodes[T.app.nodes.length - 1].record;
    if (!rec) problems.push('the submitted move has no record');
    else if (!rec.cell) problems.push('the submitted move has no cell lookup');
  }
  // time and inventory
  $('slot-plus1').click(); win.drain();
  if (!T.app.nodes[T.app.nodes.length - 1] || T.app.nodes[T.app.nodes.length - 1].kind !== 'time') problems.push('+1 slot did not add a time node');
  // the self-test
  const win2 = makeWindow({ search: '?selftest=1' });
  runPage(html, win2); win2.drain();
  if (!/^PASS/.test(win2.document.title)) problems.push('?selftest=1 title: ' + win2.document.title + '\n    ' + (win2.document.getElementById('selftest-out') || { textContent: '' }).textContent.split('\n').filter(l => /FAIL/.test(l)).join('\n    '));
  lines.push('  story steps ' + steps + ' (cells ' + cells + '), fork switches ' + forkSwitches + ', selftest title: ' + win2.document.title);
  return { problems, lines };
}
check('page: the served page works under the minimal DOM — every id, every story through the picker, a branch switch, free play, no lamp throws, ?selftest=1 PASS', async () => {
  if (!existsSync(PAGE_PATH)) return { ok: false, lines: ['  no page at ' + PAGE_PATH] };
  const { problems, lines } = await smoke();
  for (const p of problems.slice(0, 20)) lines.push('  - ' + p);
  return { ok: !problems.length, lines };
});

/* ---- run ------------------------------------------------------------------- */
async function runAll(list) {
  let fails = 0;
  const out = [];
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

if (args.includes('--matrix')) {
  const scen = loadScenarios(SCEN_DIR); const corpus = loadCorpus(CORPUS_PATH);
  const rows = [];
  for (const { sc } of scen) {
    const r = core.checkScenario(sc, 'story ' + sc.story, corpus);
    const refusals = new Set(); for (const t of [...r.timeline, ...r.forks.flatMap(f => f.timeline)]) if (t.record && !t.record.ok) refusals.add(t.record.reason);
    rows.push('| ' + sc.story + ' | ' + sc.title + ' | ' + [...refusals].sort().join(' ') + ' | ' + r.exhibited.join(' ') + ' |');
  }
  process.stdout.write('| story | title | refusals played | theorems exhibited |\n|---|---|---|---|\n' + rows.join('\n') + '\n', () => process.exit(0));
}
if (args.includes('--clauses-md')) {
  const table = JSON.parse(readFileSync(CLAUSES_PATH, 'utf8'));
  process.stdout.write('| id | bullet | clause | kind | tie |\n|---|---|---|---|---|\n' + table.atoms.map(a => '| ' + a.id + ' | ' + a.bullet + ' | ' + a.clause.replace(/\|/g, '\\|') + ' | ' + a.kind + ' | ' + [a.decl, a.arm, a.text || (a.texts || []).join(' ∧ '), a.reason, a.match ? JSON.stringify(a.match) : null].filter(Boolean).join(' · ').replace(/\|/g, '\\|') + ' |').join('\n') + '\n', () => process.exit(0));
}
if (!args.includes('--selftest')) {
  const { fails, out } = await runAll(checks);
  console.log(out.join('\n'));
  process.exit(fails ? 1 : 0);
}

/* ---- self-test: every check red once, for its reason ----------------------------- */
const self = [];
const gate = extra => spawnSync(process.execPath, [fileURLToPath(import.meta.url), ...extra], { encoding: 'utf8', maxBuffer: 1 << 28 });
const scratch = () => mkdtempSync(join(process.env.TALLY_SCRATCH || tmpdir(), 'tally-gate-'));
const mutant = (name, needle, mutate) => self.push({ name, needle, mutate });
const replaceOnce = (text, from, to) => { if (!text.includes(from)) throw new Error('needle not found: ' + from.slice(0, 60)); return text.replace(from, () => to); };
const withCore = (from, to) => d => { const p = join(d, 'core.mjs'); writeFileSync(p, replaceOnce(readFileSync(CORE_PATH, 'utf8'), from, to)); return ['--core', p]; };
const withClauses = fn => d => { const p = join(d, 'clauses.json'); const t = JSON.parse(readFileSync(CLAUSES_PATH, 'utf8')); fn(t); writeFileSync(p, JSON.stringify(t)); return ['--clauses', p]; };
const withScenarios = fn => d => { const dir = join(d, 'scen'); cpSync(SCEN_DIR, dir, { recursive: true }); fn(dir); return ['--scenarios', dir]; };
const withLean = fn => d => { const dir = join(d, 'lean'); cpSync(LEAN_DIR, dir, { recursive: true, filter: p => !/\.lake(\/|$)/.test(p) }); fn(dir); return ['--lean', dir]; };
const withStories = (from, to) => d => { const p = join(d, 'stories.md'); writeFileSync(p, replaceOnce(readFileSync(STORIES_PATH, 'utf8'), from, to)); return ['--stories', p]; };
const withPage = (from, to) => d => { const p = join(d, 'page.html'); writeFileSync(p, replaceOnce(readFileSync(PAGE_PATH, 'utf8'), from, to)); return ['--page', p, '--docs', p]; };
const editJson = (dir, file, fn) => { const p = join(dir, file); const j = JSON.parse(readFileSync(p, 'utf8')); fn(j); writeFileSync(p, JSON.stringify(j, null, 2) + '\n'); };
const firstScenario = dir => readdirSync(dir).filter(f => /^\d\d-.*\.json$/.test(f)).sort()[0];

// stories
mutant('core: fund checks the payee', /FAIL  stories: [\s\S]*expected accepted, got refused notAuthorised/, withCore("if (n === 0) return err('zeroAmount');\n        else if (memCred(c.consts.payer, v.signers))", "if (n === 0) return err('zeroAmount');\n        else if (memCred(c.consts.payee, v.signers))"));
mutant('scenario: a pinned post-state edited', /FAIL  stories: [\s\S]*channel 1\.balance expected 61, got 60/, withScenarios(dir => editJson(dir, firstScenario(dir), sc => { sc.steps[2].expect.post['1'].balance = 61; })));
mutant('scenario: exhibits unpinned on a step', /FAIL  stories: [\s\S]*exhibits not pinned/, withScenarios(dir => editJson(dir, firstScenario(dir), sc => { delete sc.steps[2].expect.exhibits; })));
mutant('scenario: an exhibit re-pinned to a theorem the step does not show', /FAIL  stories: [\s\S]*exhibits pinned .*settle_bounded/, withScenarios(dir => editJson(dir, firstScenario(dir), sc => { sc.steps[2].expect.exhibits = ['settle_bounded']; })));
mutant('corpus: missing', /FAIL  stories: [\s\S]*no Lean corpus: parity not checked/, d => ['--corpus', join(d, 'nope.json')]);
mutant('scenarios: an emptied directory is red, never green', /FAIL  stories: [\s\S]*stories discovered 0, executed 0/, d => { const dir = join(d, 'empty'); cpSync(SCEN_DIR, dir, { recursive: true, filter: p => !/\.json$/.test(p) }); return ['--scenarios', dir]; });
mutant('core: the story loop suppressed (checkScenario runs no trunk steps)', /FAIL  stories: [\s\S]*(departs after trunk step \d+, which does not exist|steps 0)/, withCore('  const timeline = runBranch(root, sc.steps || [], label);', '  const timeline = runBranch(root, [], label);'));
// the repair slice
mutant('core: hasMutual always false (a mutual inside a batch is accepted)', /FAIL  stories: [\s\S]*expected refusal mutualNotSolo, got/, withCore("const hasMutual = l => l.some(([, st]) => isMutual(st));", 'const hasMutual = l => false;'));
mutant('core: a script consents whenever its policy holds (the policy stands in for the consent key)', /FAIL  stories: [\s\S]*story 9 fork against-script step 0: expected refused, got accepted/, withCore("const consents = (v, cr) => ('key' in cr ? memCred(cr, v.signers) : v.consents.includes(cr.script.s));", 'const consents = (v, cr) => memCred(cr, v.signers);'));
mutant('core: consentKey ignored (every mentioned script consents)', /FAIL  stories: [\s\S]*story 9 fork against-script step 0: expected refused, got accepted/, withCore('consents: scriptsMentioned(tx).filter(s => tx.keySigners.includes(envPolicy(env, s).consentKey)),', 'consents: scriptsMentioned(tx),'));
mutant('core: landedIn compares tags only (the impostor destination collects)', /FAIL  stories: [\s\S]*story 6 fork impostor step 1: expected refused, got accepted/, withCore("return (canon(c.consts) === canon(p.destination) && credEq(c.consts.payer, { script: { s } })) ? st.fund.n : 0;", 'return (c.consts.tag === p.destination.tag && credEq(c.consts.payer, { script: { s } })) ? st.fund.n : 0;'));
mutant('core: an inversion row that always holds (draw_ok_iff)', /FAIL  lamps: [\s\S]*draw_ok_iff: holds on a record that violates it/, withCore("  draw_ok_iff: rec => iff(rec, 'draw',", "  draw_ok_iff: rec => ({ exhibited: true, holds: true }), draw_ok_iff_unused: rec => iff(rec, 'draw',"));
mutant('lean: the solo-mutual guard dropped in a scratch copy', /FAIL  guards: [\s\S]*table entry not found in the Lean: mutualNotSolo/, withLean(dir => { const p = join(dir, 'Tally', 'Channel.lean'); writeFileSync(p, replaceOnce(readFileSync(p, 'utf8'), '  else if 1 < tx.steps.length ∧ hasMutual tx.steps then .error .mutualNotSolo\n', '')); }));
mutant('scenario: the fork asserting mutualNotSolo removed', /FAIL  refusals: [\s\S]*mutualNotSolo: never asserted/, withScenarios(dir => editJson(dir, '09-mutual-consent.json', sc => { sc.forks = sc.forks.filter(f => f.id !== 'in-batch'); sc.atoms = sc.atoms.filter(a => a !== '9.in-batch'); })));
// refusals
mutant('scenario: the fork asserting zeroAmount removed', /FAIL  refusals: [\s\S]*zeroAmount: never asserted/, withScenarios(dir => editJson(dir, '04-topping-up.json', sc => { sc.forks = sc.forks.filter(f => f.id !== 'zero'); sc.atoms = sc.atoms.filter(a => a !== '4.fund-0'); })));
mutant('lean: a Refusal constructor removed', /FAIL  Refusal: /, withLean(dir => { const p = join(dir, 'Tally', 'Channel.lean'); writeFileSync(p, replaceOnce(readFileSync(p, 'utf8'), '  | duplicateChannel\n', '')); }));
// guards
mutant('core: a guard-table entry removed (site unclaimed)', /FAIL  guards: [\s\S]*site claimed 0 time\(s\): stepFn \.fund \[when\] "n = 0"/, withCore("zeroAmount: [{ decl: 'stepFn', arm: '.fund', mode: 'when', text: 'n = 0' }],", 'zeroAmount: [],'));
mutant('core: a guard-table text edited (entry not in the Lean)', /FAIL  guards: [\s\S]*table entry not found in the Lean: insufficientBalance/, withCore("{ decl: 'stepFn', arm: '.draw', mode: 'when', text: 'c.balance < n' },", "{ decl: 'stepFn', arm: '.draw', mode: 'when', text: 'n > c.balance' },"));
mutant('core: a guard-table entry under the wrong name', /FAIL  guards: [\s\S]*names a site that refuses zeroAmount/, withCore("zeroAmount: [{ decl: 'stepFn', arm: '.fund', mode: 'when', text: 'n = 0' }],", "zeroAmount: [],\n  wrongStageX: [{ decl: 'stepFn', arm: '.fund', mode: 'when', text: 'n = 0' }],"));
mutant('lean: a conjunct edited in a scratch copy', /FAIL  guards: [\s\S]*table entry not found in the Lean: beyondCertified/, withLean(dir => { const p = join(dir, 'Tally', 'Channel.lean'); writeFileSync(p, replaceOnce(readFileSync(p, 'utf8'), 'else if cert.spent < d + n then .error .beyondCertified\n      else if c.balance < n then .error .insufficientBalance\n      else if c.consts.payee ∈ v.signers then\n        .ok (some { c with stage := .active (d + n)', 'else if cert.spent + 1 < d + n then .error .beyondCertified\n      else if c.balance < n then .error .insufficientBalance\n      else if c.consts.payee ∈ v.signers then\n        .ok (some { c with stage := .active (d + n)')); }));
mutant('lean: a refusal added outside stepFn', /FAIL  guards: [\s\S]*a refusal outside stepFn \/ txFn: hasTag/, withLean(dir => { const p = join(dir, 'Tally', 'Channel.lean'); writeFileSync(p, replaceOnce(readFileSync(p, 'utf8'), '  | [] => false\n', '  | [] => false -- (Except.error .wrongStage : Except Refusal Unit) |>.toOption |>.isNone\n')); }));
mutant('core: a transcribed def dropped from the list', /FAIL  guards: [\s\S]*transcribed defs: missing \["tagOf"\]/, withCore("'stepAll', 'tagOf', 'txFn'", "'stepAll', 'txFn'"));
// clauses
mutant('clauses: an atom deleted (unclassified fragment, atoms mismatch)', /FAIL  clauses: [\s\S]*unclassified fragment "Bobis`payee`"/, withClauses(t => { t.atoms = t.atoms.filter(a => a.id !== '1.bob-is-payee'); }));
mutant('clauses: an atom id duplicated', /FAIL  clauses: [\s\S]*duplicate atom id 1\.bob-is-payee/, withClauses(t => { t.atoms.push({ ...t.atoms.find(a => a.id === '1.bob-is-payee') }); }));
mutant('clauses: a verdict re-anchored to a sibling theorem the step does not show', /FAIL  clauses: [\s\S]*1\.up-to-certified: the matched step does not exhibit settle_bounded/, withClauses(t => { t.atoms.find(a => a.id === '1.up-to-certified').decl = 'settle_bounded'; }));
mutant('clauses: the same post-state text on another arm', /FAIL  clauses: [\s\S]*1\.draws-40: text not in the arm \.settle/, withClauses(t => { t.atoms.find(a => a.id === '1.draws-40').arm = '.settle'; }));
mutant('clauses: wrong-but-existing text inside the right arm', /FAIL  clauses: [\s\S]*1\.cert-binds: the site refuses beyondCertified, the clause says certMismatch/, withClauses(t => { t.atoms.find(a => a.id === '1.cert-binds').text = 'cert.spent < d + n'; }));
mutant('clauses: a refusal atom tied to a step refused for another reason', /FAIL  clauses: [\s\S]*1\.draw-31-beyond: the matched step was refused notAuthorised, not beyondCertified/, withClauses(t => { t.atoms.find(a => a.id === '1.draw-31-beyond').match = { branch: 'unsigned', step: 0 }; }));
mutant('clauses: a post-state whose updates do not match what the step changed', /FAIL  clauses: [\s\S]*4\.funds-50: the step changed \["balance"\], the clause says \["balance","stage"\]/, withClauses(t => { t.atoms.find(a => a.id === '4.funds-50').updates = ['balance', 'stage']; }));
mutant('clauses: a seed claim against numbers the scenario does not seed', /FAIL  clauses: [\s\S]*1\.alice-locks-100: tag 1 balance 100, clause says 101/, withClauses(t => { t.atoms.find(a => a.id === '1.alice-locks-100').expect[0].balance = 101; }));
mutant('clauses: a no-guard claim that lists fewer sites than the arm has', /FAIL  clauses: [\s\S]*9\.nothing-else: the arm \.mutual has sites/, withClauses(t => { t.atoms.find(a => a.id === '9.nothing-else').sites = ['c.consts.payer ∈ v.signers']; }));
mutant('stories: a word added to a labelled bullet', /FAIL  clauses: [\s\S]*story 1 `Money`: unclassified fragment "silently"/, withStories('- **Money**: certificates for 20, 50, 70 cost no transaction;', '- **Money**: certificates for 20, 50, 70 cost no transaction silently;'));
mutant('stories: a labelled bullet removed', /FAIL  clauses: [\s\S]*story 4: no `Shows` bullet/, withStories('- **Shows**: a channel is perpetual; exhausting it never ends it.', '- Shows: a channel is perpetual; exhausting it never ends it.'));
mutant('scenario: an atom id dropped from a story', /FAIL  clauses: [\s\S]*atoms declared/, withScenarios(dir => editJson(dir, firstScenario(dir), sc => { sc.atoms.pop(); })));
// exact Nat
mutant('core: the ledger validation removed from step', /FAIL  exact Nat: [\s\S]*ledger balance −1: expected invalid-nat/, withCore("    vLedger(ledger, 'ledger'); vEnv(env, 'env'); vTxReq(req, 'tx');\n    const steps = req.steps.map", "    vEnv(env, 'env'); vTxReq(req, 'tx');\n    const steps = req.steps.map"));
mutant('core: the request validation removed from step (the entry point throws on garbage instead of refusing by name)', /FAIL  exact Nat: [\s\S]*(req unknown step ctor: expected invalid-action|threw: TypeError)/, withCore("    vLedger(ledger, 'ledger'); vEnv(env, 'env'); vTxReq(req, 'tx');\n    const steps = req.steps.map", "    vLedger(ledger, 'ledger'); vEnv(env, 'env');\n    const steps = req.steps.map"));
mutant('core: replay does not validate its origin', /FAIL  exact Nat: [\s\S]*replay origin corrupted, empty list: expected invalid-nat/, withCore("  try { vLedger(ledger, 'ledger'); vEnv(env, 'env'); } catch (e) { if (e && e.boundary) return { ok: false, reason: e.reason, field: e.field, boundary: true }; throw e; }\n  if (!Array.isArray(reqs))", "  if (!Array.isArray(reqs))"));
mutant('core: the fund sum rounds instead of refusing', /FAIL  exact Nat: [\s\S]*fund at the bound: expected invalid-nat\/balance\+n/, withCore("return ok({ ...c, balance: natAdd(c.balance, n, 'balance+n') });", 'return ok({ ...c, balance: c.balance + n });'));
mutant('core: the counter sum rounds instead of refusing', /FAIL  exact Nat: [\s\S]*draw: counter \+ n at the bound: expected invalid-nat\/drawn\+n/, withCore("else if (cert.spent < natAdd(d, n, 'drawn+n')) return err('beyondCertified');\n        else if (c.balance < n) return err('insufficientBalance');\n        else if (memCred(c.consts.payee, v.signers)) return ok({ ...c, stage: { active: { drawn: d + n } }", "else if (cert.spent < d + n) return err('beyondCertified');\n        else if (c.balance < n) return err('insufficientBalance');\n        else if (memCred(c.consts.payee, v.signers)) return ok({ ...c, stage: { active: { drawn: d + n } }"));
mutant('core: drawnFrom sums without the bound', /FAIL  exact Nat: [\s\S]*drawnFrom: two draws whose sum leaves the bound: expected invalid-nat\/drawnFrom/, withCore("reduce((a, b) => natAdd(a, b, 'drawnFrom'), 0)", 'reduce((a, b) => a + b, 0)'));
mutant('core: parseNat accepts 2^53', /FAIL  exact Nat: [\s\S]*parseNat accepts 2\^53/, withCore("  const n = Number(t);\n  return isNat(n) ? n : null;", '  const n = Number(t);\n  return n >= 0 ? n : null;'));
mutant('core: the corpus verifier no longer validates results', /FAIL  exact Nat: [\s\S]*a corrupted corpus result is not refused by name/, withCore("cell.result.ok.forEach((c, i) => { if (c !== null) vChannel(c, 'result.ok[' + i + ']'); });", ''));
mutant('core: stepFnChecked skips the view', /FAIL  exact Nat: [\s\S]*stepFn view stranger: expected invalid-tx\/view\.x/, withCore("  vStepView(v, 'view'); vChannel(c, 'channel'); vStep(st, 'step');\n  return stepFn(v, c, st);", "  vChannel(c, 'channel'); vStep(st, 'step');\n  return stepFn(v, c, st);"));
// generator
mutant('core: step throws on a settle (the generator catches it)', /FAIL  generator: [\s\S]*step threw at iteration/, withCore("    case 'settle': { // | .settle n cert", "    case 'settle': { throw new Error('boom'); // | .settle n cert"));
mutant('core: nodupTags always true (nodupTags_ne breaks on the generator; duplicateChannel unreachable)', /FAIL  generator: [\s\S]*(nodupTags_ne BROKEN|never reached: duplicateChannel)/, withCore("const nodupTags = ts => ts.length === 0 ? true : (!hasTag(ts[0], ts.slice(1)) && nodupTags(ts.slice(1)));", 'const nodupTags = ts => true;'));
mutant('core: hasTag always false (hasTag_iff breaks on every story)', /FAIL  stories: [\s\S]*theorem hasTag_iff BROKEN/, withCore("const hasTag = (t, ts) => ts.length === 0 ? false : (t === ts[0] || hasTag(t, ts.slice(1)));", 'const hasTag = (t, ts) => false;'));
// the denominator control: a copy of this gate whose generator loop runs zero times must be red, never green
mutant('gate: the generator loop suppressed', /FAIL  generator: [\s\S]*transactions executed 0/, d => { const p = join(d, 'gate.mjs'); writeFileSync(p, replaceOnce(readFileSync(fileURLToPath(import.meta.url), 'utf8'), 'for (let i = 0; i < 400; i++) {\n    const nCh', 'for (let i = 0; i < 0; i++) {\n    const nCh')); return ['--gate', p]; });
mutant('gate: the story loop emptied (zero stories discovered)', /FAIL  stories: [\s\S]*stories discovered 0/, d => { const p = join(d, 'gate.mjs'); writeFileSync(p, replaceOnce(readFileSync(fileURLToPath(import.meta.url), 'utf8'), "const files = readdirSync(dir).filter(f => /^\\d\\d-.*\\.json$/.test(f)).sort();", "const files = [];")); return ['--gate', p]; });
// lamps
mutant('core: fund_only_funds always holds (a lying lamp)', /FAIL  lamps: [\s\S]*fund_only_funds: holds on a record that violates it/, withCore("fund_only_funds: rec => over(subsOf(rec).filter(s => s.kind === 'fund' && continuing(s)), s => canon(s.result.ok.stage) === canon(s.channel.stage) && B(s.result.ok.balance) === B(s.channel.balance) + B(s.step.fund.n) && s.step.fund.n > 0),", "fund_only_funds: rec => over(subsOf(rec).filter(s => s.kind === 'fund' && continuing(s)), s => true),"));
mutant('core: draw_no_premium compares in Number (a rounding core)', /FAIL  lamps: [\s\S]*draw_no_premium: holds on a record that violates it/, withCore("B(activeD(c2)) === B(d) + B(n) && B(s.channel.balance) === B(c2.balance) + B(n); }),\n  // T2", "true; }),\n  // T2"));
mutant('core: sweep_needs_no_key never exhibited', /FAIL  (stories|lamps): [\s\S]*(sweep_needs_no_key)/, withCore("  sweep_needs_no_key: rec => { const sh = sweepShape(rec);", '  sweep_needs_no_key: rec => { return { exhibited: false }; const sh = sweepShape(rec);'));
mutant('core: sweep_with_key never exhibited', /FAIL  (stories|lamps): [\s\S]*(sweep_with_key)/, withCore("  sweep_with_key: rec => { const sh = sweepShape(rec);", '  sweep_with_key: rec => { return { exhibited: false }; const sh = sweepShape(rec);'));
mutant('core: policyHolds always true (policy_of_release fabricated red lost; parity lost)', /FAIL  (lamps|stories): [\s\S]*(policy_of_release|notAuthorised)/, withCore("  return (drawn <= natAdd(fundedInto(s, p, tx), p.carveOut, 'fundedInto+carveOut')) && (drawn === 0 || p.minSweep <= drawn);", "  natAdd(fundedInto(s, p, tx), p.carveOut, 'fundedInto+carveOut'); return true;"));
mutant('core: a lamp names a theorem twice', /FAIL  lamps: [\s\S]*draw_no_premium: named by 2 lamp\(s\)/, withCore("{ id: 'L4', title: 'Tags', lean: ['hasTag_iff', 'nodupTags_cons', 'nodupTags_ne']", "{ id: 'L4', title: 'Tags', lean: ['hasTag_iff', 'nodupTags_cons', 'nodupTags_ne', 'draw_no_premium']"));
// build and page
mutant('page: the page edited after the build (drift)', /FAIL  build: [\s\S]*the page is not what the build writes/, withPage('const LEAN_CORPUS_SHA256 = ', "const LEAN_CORPUS_SHA256X = 'x'; const LEAN_CORPUS_SHA256 = "));
mutant('page: an element id removed (the page throws at wiring: a dead control fails loudly)', /FAIL  page: [\s\S]*(missing element #btn-play|Cannot read properties of null)/, withPage('id="btn-play"', 'id="btn-play-x"'));
mutant('page: the scene not drawn', /FAIL  page: [\s\S]*the scene draws 0 entities/, withPage('function drawScene() {', 'function drawScene() { return;'));
mutant('page: a lamp that throws on every step', /FAIL  page: [\s\S]*lamps that threw/, withPage("  draw_no_premium: rec => over(", "  draw_no_premium: rec => { throw new Error('lamp defect'); }, draw_no_premium_: rec => over("));
mutant('page: the story picker does not load a story', /FAIL  page: [\s\S]*did not load through the picker/, withPage("function playStory(n) {", "function playStory(n) { return;"));
mutant('page: the self-test forced red', /FAIL  page: [\s\S]*\?selftest=1 title: FAIL/, withPage("  out.push(fails ? `FAIL  ${fails} item(s) failed`", "  fails++; out.push(fails ? `FAIL  ${fails} item(s) failed`"));
mutant('page: the page drops the corpus (every story step loses its cell)', /FAIL  page: [\s\S]*story steps with a Lean cell: 0/, withPage("const LEAN_CORPUS = JSON.parse(LEAN_CORPUS_TEXT);", "const LEAN_CORPUS = { schema: 'tally-trace/1', stepCells: [], txCells: [] };"));

let sfails = 0; const sout = [];
for (const m of self) {
  if (!m.mutate) continue;
  const d = scratch();
  let ok = false, why = '';
  try {
    const extra = m.mutate(d);
    let r;
    if (extra[0] === '--gate') r = spawnSync(process.execPath, [extra[1], '--core', CORE_PATH, '--scenarios', SCEN_DIR, '--clauses', CLAUSES_PATH, '--stories', STORIES_PATH, '--lean', LEAN_DIR, '--page', PAGE_PATH, '--corpus', CORPUS_PATH], { encoding: 'utf8', maxBuffer: 1 << 28 });
    else r = gate(extra);
    const text = (r.stdout || '') + (r.stderr || '');
    ok = r.status !== 0 && m.needle.test(text);
    if (!ok) why = 'exit ' + r.status + '; expected /' + m.needle.source.slice(0, 70) + '/; got:\n' + text.split('\n').filter(l => /^(PASS|FAIL)|^    - |^  - /.test(l)).slice(0, 12).join('\n');
  } catch (e) { why = 'threw: ' + (e && e.message); }
  rmSync(d, { recursive: true, force: true });
  if (!ok) sfails++;
  sout.push((ok ? 'PASS  ' : 'FAIL  ') + 'selftest: ' + m.name + (why ? '\n    ' + why.replace(/\n/g, '\n    ') : ''));
}
const nm = self.filter(m => m.mutate).length;
sout.push(sfails ? `FAIL  ${sfails} of ${nm} mutants did not red as expected` : `PASS  all ${nm} mutants red for their reason (discovered ${nm}, executed ${nm})`);
console.log(sout.join('\n'));
process.exit(sfails ? 1 : 0);
