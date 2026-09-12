/*
 * tally-core.mjs — the pure core of the tally simulator: a transcription of
 * lean/Tally/Channel.lean (stepFn, txFn and everything they call), the exact
 * Nat boundary, immutable sessions, the theorems of ChannelGoals.lean as
 * executable properties, and the scenario / corpus checkers the gates and the
 * page share. No DOM, no clock. The page inlines the slices between the
 * @@CORE markers verbatim (tally-build.mjs); the ESM exports sit after them.
 */
/* @@CORE:model@@ */
/* ---- the exact-number boundary ------------------------------------------------
   A Lean Nat is unbounded; JavaScript is exact to 2^53 − 1. Every entry point
   validates the complete value before evaluating anything and refuses by name
   (reason/field); every sum the step computes refuses when it would leave the
   bound. Nothing is ever rounded. */
const NAT_MAX = 9007199254740991;
const isNat = x => typeof x === 'number' && Number.isInteger(x) && x >= 0 && x <= NAT_MAX;
function parseNat(s) {
  if (typeof s === 'number') return isNat(s) ? s : null;
  if (typeof s !== 'string') return null;
  const t = s.trim();
  if (!/^\d+$/.test(t) || t.length > 16) return null;
  const n = Number(t);
  return isNat(n) ? n : null;
}
class Boundary extends Error {
  constructor(reason, field) { super(reason + '/' + field); this.reason = reason; this.field = field; this.boundary = true; }
}
const refuse = (reason, field) => { throw new Boundary(reason, field); };
// a + b as a Nat, or the overflow refusal naming the field it would have filled
const natAdd = (a, b, field) => { const s = a + b; if (s > NAT_MAX) refuse('invalid-nat', field); return s; };

/* ---- canonical JSON and sha256 ------------------------------------------------
   Lean's Json.compress emits object keys sorted; `canon` does the same, so a
   cell of the corpus and a record of the core compare as strings. */
function canon(x) {
  if (x === null || typeof x !== 'object') return JSON.stringify(x);
  if (Array.isArray(x)) return '[' + x.map(canon).join(',') + ']';
  return '{' + Object.keys(x).sort().map(k => JSON.stringify(k) + ':' + canon(x[k])).join(',') + '}';
}
function sha256Hex(str) {
  const K = [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2];
  const bytes = typeof TextEncoder !== 'undefined' ? new TextEncoder().encode(str) : Buffer.from(str, 'utf8');
  const l = bytes.length, padded = ((l + 9 + 63) >> 6) << 6;
  const m = new Uint8Array(padded); m.set(bytes); m[l] = 0x80;
  const bits = l * 8;
  m[padded - 4] = (bits >>> 24) & 255; m[padded - 3] = (bits >>> 16) & 255; m[padded - 2] = (bits >>> 8) & 255; m[padded - 1] = bits & 255;
  m[padded - 8] = Math.floor(bits / 2 ** 32) & 255;
  const H = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
  const w = new Uint32Array(64);
  const rotr = (x, n) => (x >>> n) | (x << (32 - n));
  for (let i = 0; i < padded; i += 64) {
    for (let t = 0; t < 16; t++) w[t] = (m[i + 4 * t] << 24) | (m[i + 4 * t + 1] << 16) | (m[i + 4 * t + 2] << 8) | m[i + 4 * t + 3];
    for (let t = 16; t < 64; t++) { const s0 = rotr(w[t - 15], 7) ^ rotr(w[t - 15], 18) ^ (w[t - 15] >>> 3); const s1 = rotr(w[t - 2], 17) ^ rotr(w[t - 2], 19) ^ (w[t - 2] >>> 10); w[t] = (w[t - 16] + s0 + w[t - 7] + s1) >>> 0; }
    let [a, b, c, d, e, f, g, h] = H;
    for (let t = 0; t < 64; t++) {
      const S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25), ch = (e & f) ^ (~e & g), t1 = (h + S1 + ch + K[t] + w[t]) >>> 0;
      const S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22), mj = (a & b) ^ (a & c) ^ (b & c), t2 = (S0 + mj) >>> 0;
      h = g; g = f; f = e; e = (d + t1) >>> 0; d = c; c = b; b = a; a = (t1 + t2) >>> 0;
    }
    H[0] = (H[0] + a) >>> 0; H[1] = (H[1] + b) >>> 0; H[2] = (H[2] + c) >>> 0; H[3] = (H[3] + d) >>> 0; H[4] = (H[4] + e) >>> 0; H[5] = (H[5] + f) >>> 0; H[6] = (H[6] + g) >>> 0; H[7] = (H[7] + h) >>> 0;
  }
  return H.map(x => x.toString(16).padStart(8, '0')).join('');
}

/* ---- the refusal names ---------------------------------------------------------
   The Lean names its refusals itself (`inductive Refusal`); the simulator adds
   only its boundary names. LEAN_GUARDS maps every Lean refusal to the decision
   sites of stepFn / txFn that return it: the declaration, the arm, the guard
   text and whether the guard refuses when it holds (`when`), when it fails
   (`unless`), or as the catch-all of a match (`catchAll`). The scenario gate
   parses Channel.lean and checks this table both ways. */
const LEAN_REASONS = ['wrongStage', 'notAuthorised', 'zeroAmount', 'certMismatch', 'beyondCertified', 'insufficientBalance', 'noticeTooShort', 'noticeNotElapsed', 'duplicateChannel', 'mutualNotSolo'];
const BOUNDARY_REASONS = ['invalid-nat', 'invalid-state', 'invalid-action', 'invalid-policy', 'invalid-tx'];
const REASONS = [...LEAN_REASONS, ...BOUNDARY_REASONS];
const LEAN_GUARDS = {
  wrongStage: [
    { decl: 'stepFn', arm: '.fund', mode: 'catchAll', text: '| _ => .error .wrongStage', accepting: ['| .active _ =>'] },
    { decl: 'stepFn', arm: '.draw', mode: 'catchAll', text: '| _ => .error .wrongStage', accepting: ['| .active d =>'] },
    { decl: 'stepFn', arm: '.notice', mode: 'catchAll', text: '| _ => .error .wrongStage', accepting: ['| .active d =>'] },
    { decl: 'stepFn', arm: '.settle', mode: 'catchAll', text: '| _ => .error .wrongStage', accepting: ['| .underNotice d _ =>'] },
    { decl: 'stepFn', arm: '.withdraw', mode: 'catchAll', text: '| _ => .error .wrongStage', accepting: ['| .settled =>'] },
    { decl: 'stepFn', arm: '.reclaim', mode: 'catchAll', text: '| _ => .error .wrongStage', accepting: ['| .underNotice _ noticeEnds =>'] },
  ],
  notAuthorised: [
    { decl: 'stepFn', arm: '.fund', mode: 'unless', text: 'c.consts.payer ∈ v.signers' },
    { decl: 'stepFn', arm: '.draw', mode: 'unless', text: 'c.consts.payee ∈ v.signers' },
    { decl: 'stepFn', arm: '.notice', mode: 'unless', text: 'c.consts.payer ∈ v.signers' },
    { decl: 'stepFn', arm: '.settle', mode: 'unless', text: 'c.consts.payee ∈ v.signers' },
    { decl: 'stepFn', arm: '.withdraw', mode: 'unless', text: 'c.consts.payer ∈ v.signers' },
    { decl: 'stepFn', arm: '.reclaim', mode: 'unless', text: 'c.consts.payer ∈ v.signers' },
    { decl: 'stepFn', arm: '.mutual', mode: 'unless', text: 'consents v c.consts.payer' },
    { decl: 'stepFn', arm: '.mutual', mode: 'unless', text: 'consents v c.consts.payee' },
  ],
  zeroAmount: [{ decl: 'stepFn', arm: '.fund', mode: 'when', text: 'n = 0' }],
  certMismatch: [
    { decl: 'stepFn', arm: '.draw', mode: 'when', text: '¬ cert.binds c.consts' },
    { decl: 'stepFn', arm: '.settle', mode: 'when', text: '¬ cert.binds c.consts' },
  ],
  beyondCertified: [
    { decl: 'stepFn', arm: '.draw', mode: 'when', text: 'cert.spent < d + n' },
    { decl: 'stepFn', arm: '.settle', mode: 'when', text: 'cert.spent < d + n' },
  ],
  insufficientBalance: [
    { decl: 'stepFn', arm: '.draw', mode: 'when', text: 'c.balance < n' },
    { decl: 'stepFn', arm: '.settle', mode: 'when', text: 'c.balance < n' },
  ],
  noticeTooShort: [{ decl: 'stepFn', arm: '.notice', mode: 'when', text: 'noticeEnds < v.upper + c.consts.noticePeriod' }],
  noticeNotElapsed: [{ decl: 'stepFn', arm: '.reclaim', mode: 'when', text: 'v.lower < noticeEnds' }],
  duplicateChannel: [{ decl: 'txFn', arm: null, mode: 'when', text: '¬ nodupTags (tx.steps.map tagOf)' }],
  mutualNotSolo: [
    { decl: 'txFn', arm: null, mode: 'when', text: '1 < tx.steps.length' },
    { decl: 'txFn', arm: null, mode: 'when', text: 'hasMutual tx.steps' },
  ],
  // the simulator's own boundary: no Lean guard
  'invalid-nat': [], 'invalid-state': [], 'invalid-action': [], 'invalid-policy': [], 'invalid-tx': [],
};
// the definitions of the two Lean files the core transcribes (the gate requires each to be listed here, and nothing else)
const TRANSCRIBED_DEFS = ['SpendCert.binds', 'consents', 'stepFn', 'isMutual', 'hasMutual', 'released', 'releasedAll', 'releasedBy', 'landedIn', 'drawnFrom', 'fundedInto', 'policyHolds', 'scriptsMentioned', 'view', 'hasTag', 'nodupTags', 'stepAll', 'tagOf', 'txFn', 'drawnOf'];
const STEP_KINDS = ['fund', 'draw', 'notice', 'settle', 'withdraw', 'reclaim', 'mutual'];
const STAGE_KINDS = ['active', 'underNotice', 'settled'];
// the policy an unmentioned script gets: pins everything, admits no destination (a decision, recorded in TALLY-LEAN-CLARITY.md)
const DEFAULT_POLICY = { destination: { tag: 0, certKey: 0, payer: { key: { k: 0 } }, payee: { key: { k: 0 } }, noticePeriod: 0 }, carveOut: 0, minSweep: 0, consentKey: 0 };

/* ---- validators: the complete value, every field, no stranger ------------------ */
const isObj = x => x !== null && typeof x === 'object' && !Array.isArray(x);
function vKeys(x, f, keys, reason) {
  if (!isObj(x)) refuse(reason, f);
  for (const k of Object.keys(x)) if (!keys.includes(k)) refuse(reason, f + '.' + k);
  for (const k of keys) if (!(k in x)) refuse(reason, f + '.' + k);
}
const vNat = (x, f) => { if (!isNat(x)) refuse('invalid-nat', f); return x; };
function vCredential(x, f, reason) {
  if (!isObj(x) || Object.keys(x).length !== 1) refuse(reason || 'invalid-state', f);
  const k = Object.keys(x)[0];
  if (k === 'key') { vKeys(x.key, f + '.key', ['k'], reason || 'invalid-state'); vNat(x.key.k, f + '.key.k'); }
  else if (k === 'script') { vKeys(x.script, f + '.script', ['s'], reason || 'invalid-state'); vNat(x.script.s, f + '.script.s'); }
  else refuse(reason || 'invalid-state', f + '.' + k);
  return x;
}
function vConstants(x, f, reason) {
  vKeys(x, f, ['tag', 'certKey', 'payer', 'payee', 'noticePeriod'], reason || 'invalid-state');
  vNat(x.tag, f + '.tag'); vNat(x.certKey, f + '.certKey'); vCredential(x.payer, f + '.payer', reason); vCredential(x.payee, f + '.payee', reason); vNat(x.noticePeriod, f + '.noticePeriod');
  return x;
}
function vStage(x, f, reason) {
  const r = reason || 'invalid-state';
  if (x === 'settled') return x;
  if (!isObj(x) || Object.keys(x).length !== 1) refuse(r, f);
  const k = Object.keys(x)[0];
  if (k === 'active') { vKeys(x.active, f + '.active', ['drawn'], r); vNat(x.active.drawn, f + '.active.drawn'); }
  else if (k === 'underNotice') { vKeys(x.underNotice, f + '.underNotice', ['drawn', 'noticeEnds'], r); vNat(x.underNotice.drawn, f + '.underNotice.drawn'); vNat(x.underNotice.noticeEnds, f + '.underNotice.noticeEnds'); }
  else refuse(r, f + '.' + k);
  return x;
}
function vChannel(x, f, reason) {
  vKeys(x, f, ['consts', 'stage', 'balance'], reason || 'invalid-state');
  vConstants(x.consts, f + '.consts', reason); vStage(x.stage, f + '.stage', reason); vNat(x.balance, f + '.balance');
  return x;
}
function vCert(x, f) { vKeys(x, f, ['key', 'tag', 'spent'], 'invalid-action'); vNat(x.key, f + '.key'); vNat(x.tag, f + '.tag'); vNat(x.spent, f + '.spent'); return x; }
function vStep(x, f) {
  if (x === 'withdraw' || x === 'reclaim') return x;
  if (!isObj(x) || Object.keys(x).length !== 1) refuse('invalid-action', f);
  const k = Object.keys(x)[0], d = x[k];
  switch (k) {
    case 'fund': vKeys(d, f + '.fund', ['n'], 'invalid-action'); vNat(d.n, f + '.fund.n'); break;
    case 'draw': vKeys(d, f + '.draw', ['n', 'cert'], 'invalid-action'); vNat(d.n, f + '.draw.n'); vCert(d.cert, f + '.draw.cert'); break;
    case 'notice': vKeys(d, f + '.notice', ['noticeEnds'], 'invalid-action'); vNat(d.noticeEnds, f + '.notice.noticeEnds'); break;
    case 'settle': vKeys(d, f + '.settle', ['n', 'cert'], 'invalid-action'); vNat(d.n, f + '.settle.n'); vCert(d.cert, f + '.settle.cert'); break;
    case 'mutual': vKeys(d, f + '.mutual', ['next'], 'invalid-action'); if (d.next !== null) vChannel(d.next, f + '.mutual.next', 'invalid-action'); break;
    default: refuse('invalid-action', f + '.' + k);
  }
  return x;
}
function vPolicy(x, f) {
  vKeys(x, f, ['destination', 'carveOut', 'minSweep', 'consentKey'], 'invalid-policy');
  vConstants(x.destination, f + '.destination', 'invalid-policy');
  vNat(x.carveOut, f + '.carveOut'); vNat(x.minSweep, f + '.minSweep'); vNat(x.consentKey, f + '.consentKey');
  return x;
}
// the Env: a finite table of policies by script, no script twice
function vEnv(x, f) {
  if (!Array.isArray(x)) refuse('invalid-policy', f);
  const seen = new Set();
  x.forEach((row, i) => {
    if (!Array.isArray(row) || row.length !== 2) refuse('invalid-policy', f + '[' + i + ']');
    vNat(row[0], f + '[' + i + '].s'); vPolicy(row[1], f + '[' + i + '].policy');
    if (seen.has(row[0])) refuse('invalid-policy', f + '[' + i + '].s'); seen.add(row[0]);
  });
  return x;
}
function vStepView(x, f) {
  vKeys(x, f, ['signers', 'consents', 'lower', 'upper'], 'invalid-tx');
  if (!Array.isArray(x.signers)) refuse('invalid-tx', f + '.signers');
  x.signers.forEach((s, i) => vCredential(s, f + '.signers[' + i + ']', 'invalid-tx'));
  if (!Array.isArray(x.consents)) refuse('invalid-tx', f + '.consents');
  x.consents.forEach((s, i) => vNat(x.consents[i], f + '.consents[' + i + ']'));
  vNat(x.lower, f + '.lower'); vNat(x.upper, f + '.upper');
  return x;
}
// the Lean Tx: channels embedded
function vTx(x, f) {
  vKeys(x, f, ['steps', 'keySigners', 'lower', 'upper'], 'invalid-tx');
  if (!Array.isArray(x.steps)) refuse('invalid-tx', f + '.steps');
  x.steps.forEach((p, i) => { if (!Array.isArray(p) || p.length !== 2) refuse('invalid-tx', f + '.steps[' + i + ']'); vChannel(p[0], f + '.steps[' + i + '].channel'); vStep(p[1], f + '.steps[' + i + '].step'); });
  if (!Array.isArray(x.keySigners)) refuse('invalid-tx', f + '.keySigners');
  x.keySigners.forEach((k, i) => vNat(k, f + '.keySigners[' + i + ']'));
  vNat(x.lower, f + '.lower'); vNat(x.upper, f + '.upper');
  return x;
}
// the simulator's request: steps name channels by tag
function vTxReq(x, f) {
  vKeys(x, f, ['steps', 'keySigners', 'lower', 'upper'], 'invalid-tx');
  if (!Array.isArray(x.steps)) refuse('invalid-tx', f + '.steps');
  x.steps.forEach((p, i) => { if (!Array.isArray(p) || p.length !== 2) refuse('invalid-tx', f + '.steps[' + i + ']'); vNat(p[0], f + '.steps[' + i + '].tag'); vStep(p[1], f + '.steps[' + i + '].step'); });
  if (!Array.isArray(x.keySigners)) refuse('invalid-tx', f + '.keySigners');
  x.keySigners.forEach((k, i) => vNat(k, f + '.keySigners[' + i + ']'));
  vNat(x.lower, f + '.lower'); vNat(x.upper, f + '.upper');
  return x;
}
// the ledger: the channels at tip, one per tag
function vLedger(x, f) {
  vKeys(x, f, ['channels'], 'invalid-state');
  if (!Array.isArray(x.channels)) refuse('invalid-state', f + '.channels');
  const tags = new Set();
  x.channels.forEach((c, i) => { vChannel(c, f + '.channels[' + i + ']'); if (tags.has(c.consts.tag)) refuse('invalid-state', f + '.channels[' + i + '].consts.tag'); tags.add(c.consts.tag); });
  return x;
}
const stepKind = st => (st === 'withdraw' || st === 'reclaim') ? st : (isObj(st) ? Object.keys(st)[0] : null);
const stageKind = sg => sg === 'settled' ? 'settled' : (isObj(sg) ? Object.keys(sg)[0] : null);
const credEq = (a, b) => canon(a) === canon(b);
const memCred = (c, signers) => signers.some(s => credEq(s, c));
const chEq = (a, b) => canon(a) === canon(b);

/* ---- the transcription of Channel.lean ----------------------------------------
   Every guard in the textual order of its `if`; every refusing `match` arm.
   Results follow the Lean's Except: {ok: Option Channel} or {error: name}. */
const ok = x => ({ ok: x });
const err = e => ({ error: e });
// def SpendCert.binds (cert) (k) : Prop := cert.key = k.certKey ∧ cert.tag = k.tag
const certBinds = (cert, k) => cert.key === k.certKey && cert.tag === k.tag;
// def consents (v : StepView) : Credential → Prop — a key by its signature; a script when its policy's consent key signed
const consents = (v, cr) => ('key' in cr ? memCred(cr, v.signers) : v.consents.includes(cr.script.s));
// def drawnOf : Stage → Option Amount  (ChannelGoals.lean)
const drawnOf = sg => { const k = stageKind(sg); return k === 'active' ? sg.active.drawn : k === 'underNotice' ? sg.underNotice.drawn : null; };
// def stepFn (v : StepView) (c : Channel) : Step → Except Refusal (Option Channel)
function stepFn(v, c, st) {
  const kind = stepKind(st), sk = stageKind(c.stage);
  switch (kind) {
    case 'fund': { // | .fund n => match c.stage with | .active _ => … | _ => .error .wrongStage
      const n = st.fund.n;
      if (sk === 'active') {
        if (n === 0) return err('zeroAmount');
        else if (memCred(c.consts.payer, v.signers)) return ok({ ...c, balance: natAdd(c.balance, n, 'balance+n') });
        else return err('notAuthorised');
      }
      return err('wrongStage');
    }
    case 'draw': { // | .draw n cert => match c.stage with | .active d => …
      const { n, cert } = st.draw;
      if (sk === 'active') {
        const d = c.stage.active.drawn;
        if (!certBinds(cert, c.consts)) return err('certMismatch');
        else if (cert.spent < natAdd(d, n, 'drawn+n')) return err('beyondCertified');
        else if (c.balance < n) return err('insufficientBalance');
        else if (memCred(c.consts.payee, v.signers)) return ok({ ...c, stage: { active: { drawn: d + n } }, balance: c.balance - n });
        else return err('notAuthorised');
      }
      return err('wrongStage');
    }
    case 'notice': { // | .notice noticeEnds => match c.stage with | .active d => …
      const { noticeEnds } = st.notice;
      if (sk === 'active') {
        const d = c.stage.active.drawn;
        if (noticeEnds < natAdd(v.upper, c.consts.noticePeriod, 'upper+noticePeriod')) return err('noticeTooShort');
        else if (memCred(c.consts.payer, v.signers)) return ok({ ...c, stage: { underNotice: { drawn: d, noticeEnds } } });
        else return err('notAuthorised');
      }
      return err('wrongStage');
    }
    case 'settle': { // | .settle n cert => match c.stage with | .underNotice d _ => …
      const { n, cert } = st.settle;
      if (sk === 'underNotice') {
        const d = c.stage.underNotice.drawn;
        if (!certBinds(cert, c.consts)) return err('certMismatch');
        else if (cert.spent < natAdd(d, n, 'drawn+n')) return err('beyondCertified');
        else if (c.balance < n) return err('insufficientBalance');
        else if (memCred(c.consts.payee, v.signers)) return ok({ ...c, stage: 'settled', balance: c.balance - n });
        else return err('notAuthorised');
      }
      return err('wrongStage');
    }
    case 'withdraw': { // | .withdraw => match c.stage with | .settled => …
      if (sk === 'settled') return memCred(c.consts.payer, v.signers) ? ok(null) : err('notAuthorised');
      return err('wrongStage');
    }
    case 'reclaim': { // | .reclaim => match c.stage with | .underNotice _ noticeEnds => …
      if (sk === 'underNotice') {
        const { noticeEnds } = c.stage.underNotice;
        if (v.lower < noticeEnds) return err('noticeNotElapsed');
        else if (memCred(c.consts.payer, v.signers)) return ok(null);
        else return err('notAuthorised');
      }
      return err('wrongStage');
    }
    case 'mutual': { // | .mutual next => if consents v payer ∧ consents v payee then .ok next else .error .notAuthorised
      if (consents(v, c.consts.payer) && consents(v, c.consts.payee)) return ok(st.mutual.next);
      return err('notAuthorised');
    }
    default: refuse('invalid-action', 'step');
  }
}
// def releasedBy (s : ScriptId) : Channel × Step → Amount
function releasedBy(s, [c, st]) {
  const k = stepKind(st);
  if (k === 'draw') return credEq(c.consts.payee, { script: { s } }) ? st.draw.n : 0;
  if (k === 'settle') return credEq(c.consts.payee, { script: { s } }) ? st.settle.n : 0;
  return 0;
}
// def landedIn (s : ScriptId) (p : Policy) : Channel × Step → Amount — a fund into the policy's destination whose payer is s itself
function landedIn(s, p, [c, st]) {
  if (stepKind(st) === 'fund') return (canon(c.consts) === canon(p.destination) && credEq(c.consts.payer, { script: { s } })) ? st.fund.n : 0;
  return 0;
}
// def drawnFrom (s) (tx) : Amount := (tx.steps.map (releasedBy s)).sum
const drawnFrom = (s, tx) => tx.steps.map(x => releasedBy(s, x)).reduce((a, b) => natAdd(a, b, 'drawnFrom'), 0);
// def fundedInto (s) (p) (tx) : Amount := (tx.steps.map (landedIn s p)).sum
const fundedInto = (s, p, tx) => tx.steps.map(x => landedIn(s, p, x)).reduce((a, b) => natAdd(a, b, 'fundedInto'), 0);
const envPolicy = (env, s) => { const row = env.find(r => r[0] === s); return row ? row[1] : DEFAULT_POLICY; };
// def policyHolds (env) (tx) (s) : Bool
function policyHolds(env, tx, s) {
  const p = envPolicy(env, s);
  const drawn = drawnFrom(s, tx);
  return (drawn <= natAdd(fundedInto(s, p, tx), p.carveOut, 'fundedInto+carveOut')) && (drawn === 0 || p.minSweep <= drawn);
}
// def scriptsMentioned (tx) : List ScriptId  (foldr: payer then payee of each step, in order)
function scriptsMentioned(tx) {
  const one = cr => ('script' in cr ? [cr.script.s] : []);
  let acc = [];
  for (let i = tx.steps.length - 1; i >= 0; i--) { const c = tx.steps[i][0]; acc = [...one(c.consts.payer), ...one(c.consts.payee), ...acc]; }
  return acc;
}
// def view (env) (tx) : StepView
function view(env, tx) {
  return { signers: [...tx.keySigners.map(k => ({ key: { k } })), ...scriptsMentioned(tx).filter(s => policyHolds(env, tx, s)).map(s => ({ script: { s } }))], consents: scriptsMentioned(tx).filter(s => tx.keySigners.includes(envPolicy(env, s).consentKey)), lower: tx.lower, upper: tx.upper };
}
// def hasTag (t) : List Tag → Bool
const hasTag = (t, ts) => ts.length === 0 ? false : (t === ts[0] || hasTag(t, ts.slice(1)));
// def nodupTags : List Tag → Bool
const nodupTags = ts => ts.length === 0 ? true : (!hasTag(ts[0], ts.slice(1)) && nodupTags(ts.slice(1)));
// def isMutual : Step → Bool ; def hasMutual (l) : Bool := l.any (isMutual ∘ snd)
const isMutual = st => stepKind(st) === 'mutual';
const hasMutual = l => l.some(([, st]) => isMutual(st));
// def stepAll (v) : List (Channel × Step) → Except Refusal (List (Option Channel)) — the first refusal wins
function stepAll(v, steps) {
  if (steps.length === 0) return ok([]);
  const [c, st] = steps[0];
  const r = stepFn(v, c, st);
  if ('error' in r) return r;
  const rest = stepAll(v, steps.slice(1));
  if ('error' in rest) return rest;
  return ok([r.ok, ...rest.ok]);
}
// def tagOf (x : Channel × Step) : Tag := x.1.consts.tag
const tagOf = x => x[0].consts.tag;
// def txFn (env) (tx) : Except Refusal (List (Option Channel))
function txFn(env, tx) {
  if (!nodupTags(tx.steps.map(tagOf))) return err('duplicateChannel');
  else if (1 < tx.steps.length && hasMutual(tx.steps)) return err('mutualNotSolo');
  else return stepAll(view(env, tx), tx.steps);
}
// def released (s) : Channel × Step → Option Channel → Amount ; def releasedAll (s) : List … → List … → Amount  (ChannelGoals.lean; Nat subtraction truncates)
const released = (s, [c], r) => (r === null ? 0 : (credEq(c.consts.payee, { script: { s } }) ? Math.max(0, c.balance - r.balance) : 0));
const releasedAll = (s, xs, rs) => { let t = 0; for (let i = 0; i < xs.length && i < rs.length; i++) t = natAdd(t, released(s, xs[i], rs[i]), 'releasedAll'); return t; };

/* ---- the simulator's layer: a ledger of channels, a transaction over tags -------
   The Lean has no ledger and no clock: a Tx carries its channels and its own
   validity interval. Here the ledger holds the channels at tip, one per tag;
   a request names them by tag and the step embeds them into the Lean Tx. */
const stepsOf = req => req.steps.map(([tag, st]) => [tag, st]);
function stepFnChecked(v, c, st) {
  vStepView(v, 'view'); vChannel(c, 'channel'); vStep(st, 'step');
  return stepFn(v, c, st);
}
function txFnChecked(env, tx) {
  vEnv(env, 'env'); vTx(tx, 'tx');
  return txFn(env, tx);
}
// step(ledger, env, req): validate everything, build the Lean Tx, run txFn, apply the results
function step(ledger, env, req) {
  try {
    vLedger(ledger, 'ledger'); vEnv(env, 'env'); vTxReq(req, 'tx');
    const steps = req.steps.map(([tag, st], i) => { const c = ledger.channels.find(x => x.consts.tag === tag); if (!c) refuse('invalid-tx', 'tx.steps[' + i + '].tag'); return [c, st]; });
    const tx = { steps, keySigners: req.keySigners, lower: req.lower, upper: req.upper };
    const r = txFn(env, tx);
    const base = { req, tx, env, pre: ledger, post: ledger, view: null, subs: [], kinds: req.steps.map(([, st]) => stepKind(st)), nodup: nodupTags(tx.steps.map(tagOf)), solo: !(1 < tx.steps.length && hasMutual(tx.steps)) };
    // what each step saw, for the narration and the properties (the evaluated prefix only: stepAll stops at the first refusal)
    if (base.nodup && base.solo) {
      base.view = view(env, tx);
      for (let i = 0; i < tx.steps.length; i++) { const [c, st] = tx.steps[i]; const sr = stepFn(base.view, c, st); base.subs.push({ i, tag: c.consts.tag, channel: c, step: st, kind: stepKind(st), result: sr }); if ('error' in sr) break; }
    }
    if ('error' in r) return { ok: false, reason: r.error, ...base };
    let channels = ledger.channels;
    for (let i = 0; i < tx.steps.length; i++) {
      const tag = tx.steps[i][0].consts.tag, c2 = r.ok[i];
      channels = channels.filter(x => x.consts.tag !== tag);
      if (c2 !== null) { if (channels.some(x => x.consts.tag === c2.consts.tag)) refuse('invalid-state', 'ledger.duplicate-tag'); channels = [...channels, c2]; }
    }
    channels = channels.slice().sort((a, b) => a.consts.tag - b.consts.tag);
    return { ok: true, reason: null, ...base, result: r.ok, post: { channels } };
  } catch (e) {
    if (e && e.boundary) return { ok: false, reason: e.reason, field: e.field, boundary: true, req, pre: ledger, post: ledger, subs: [], kinds: [] };
    throw e;
  }
}
// replay(ledger, env, reqs): fold `step`; the origin is validated even for an empty list
function replay(ledger, env, reqs) {
  try { vLedger(ledger, 'ledger'); vEnv(env, 'env'); } catch (e) { if (e && e.boundary) return { ok: false, reason: e.reason, field: e.field, boundary: true }; throw e; }
  if (!Array.isArray(reqs)) return { ok: false, reason: 'invalid-tx', field: 'list', boundary: true };
  let cur = ledger; const records = [];
  for (const req of reqs) { const r = step(cur, env, req); records.push(r); if (!r.ok) return { ok: false, reason: r.reason, field: r.field, boundary: !!r.boundary, at: records.length - 1, records, ledger: cur }; cur = r.post; }
  return { ok: true, ledger: cur, records };
}
/* @@CORE:model:END@@ */
/* @@CORE:session@@ */
/* ---- immutable sessions ---------------------------------------------------------
   A session is the ledger, the policies in force, the slot (the default
   validity point of the next transaction), the certificates held off-chain
   (inventory: the machine reads only the certificate a draw presents), and the
   theorem counts along the ancestry. Every operation returns a new session. */
const freeze = x => (typeof structuredClone === 'function' ? structuredClone(x) : JSON.parse(JSON.stringify(x)));
function newSession(params, opts) {
  opts = opts || {};
  const counts = {}; for (const th of THEOREMS) counts[th.id] = { exhibited: 0, held: 0, broken: 0 };
  return { params: freeze(params || {}), now: 0, ledger: { channels: [] }, env: [], certs: [], counts, corpus: opts.corpus || null, steps: 0 };
}
function seedSession(sess, seed) {
  const s = { ...sess, ledger: freeze(seed.channels !== undefined ? { channels: seed.channels } : sess.ledger), env: freeze(seed.policies !== undefined ? seed.policies : sess.env), certs: freeze(seed.certs !== undefined ? seed.certs : sess.certs) };
  if (seed.now !== undefined) s.now = seed.now;
  if (seed.remove) s.ledger = { channels: s.ledger.channels.filter(c => !seed.remove.includes(c.consts.tag)) };
  if (seed.add) s.ledger = { channels: [...s.ledger.channels, ...freeze(seed.add)].sort((a, b) => a.consts.tag - b.consts.tag) };
  vLedger(s.ledger, 'ledger'); vEnv(s.env, 'env');
  return s;
}
const addCert = (sess, cert) => { vCert(cert, 'cert'); return { ...sess, certs: [...sess.certs, freeze(cert)] }; };
const setPolicy = (sess, s, policy) => { vNat(s, 'script'); vPolicy(policy, 'policy'); return { ...sess, env: [...sess.env.filter(r => r[0] !== s), [s, freeze(policy)]].sort((a, b) => a[0] - b[0]) }; };
function setSlot(sess, target) {
  if (!isNat(target)) return { ok: false, reason: 'invalid-nat', field: 'slot' };
  if (target < sess.now) return { ok: false, reason: 'slot-regression' };
  return { ok: true, session: { ...sess, now: target } };
}
// attempt(sess, req): the request completed with the session's slot as its validity point when it names none
function attempt(sess, req) {
  const full = { steps: req.steps, keySigners: req.keySigners, lower: req.lower === undefined ? sess.now : req.lower, upper: req.upper === undefined ? (req.lower === undefined ? sess.now : req.lower) : req.upper };
  const r = step(sess.ledger, sess.env, full);
  const record = { ...r, rows: {}, lamps: {}, cell: null };
  record.rows = theoremReport(record);
  record.lamps = lampsOf(record.rows);
  record.cell = leanCellOf(sess.corpus, record);
  const counts = freeze(sess.counts);
  for (const id of Object.keys(record.lamps)) { const l = record.lamps[id]; if (l.exhibited) { counts[id].exhibited++; if (l.holds) counts[id].held++; else counts[id].broken++; } }
  return { session: { ...sess, ledger: r.ok ? r.post : sess.ledger, counts, steps: sess.steps + 1 }, record };
}
const heldSoFar = sess => sess.counts;
const channelOf = (sess, tag) => sess.ledger.channels.find(c => c.consts.tag === tag) || null;
// the highest certificate held for a channel
const bestCert = (sess, c) => sess.certs.filter(x => x.tag === c.consts.tag && x.key === c.consts.certKey).sort((a, b) => b.spent - a.spent)[0] || null;
/* @@CORE:session:END@@ */
/* @@CORE:words@@ */
/* ---- the story vocabulary: cast, state words, refusal explanations ------------
   The cast, the keys and the names are the stories' (outside the Lean). */
const NAMES = { 1: 'Alice', 2: 'Bob', 3: 'Carol', 4: 'Kay', 5: 'Mallory', 7: 'a second payer' };
const SCRIPT_NAMES = { 20: 'Bob’s script', 30: 'Carol’s script' };
const nameOfKey = k => NAMES[k] || ('key ' + k);
const nameOfScript = s => SCRIPT_NAMES[s] || ('script ' + s);
const credWord = cr => ('key' in cr ? nameOfKey(cr.key.k) + ' (key ' + cr.key.k + ')' : nameOfScript(cr.script.s) + ' (script ' + cr.script.s + ')');
const CAST = {
  alice: { name: 'Alice', role: 'a payer', key: 1, blurb: 'Alice funds channels and signs spend certificates off-chain; she can give notice, withdraw and reclaim.' },
  bob: { name: 'Bob', role: 'a payee; later a script', key: 2, script: 20, blurb: 'Bob draws against what Alice certified; when his payee position is a script, its policy stands in for his key.' },
  carol: { name: 'Carol', role: 'Bob’s supplier', key: 3, script: 30, blurb: 'Carol is Bob’s payee: what Bob collects is pre-funded into her channel.' },
  kay: { name: 'Kay', role: 'a keeper', key: 4, blurb: 'Kay holds no position in any channel; she submits sweeps and is paid, if at all, by a policy’s carve-out.' },
  mallory: { name: 'Mallory', role: 'holds nothing', key: 5, blurb: 'Mallory wants Alice’s balance and holds no key that matters.' },
  payer2: { name: 'a second payer', role: 'another payer of Bob', key: 7, blurb: 'A second payer with a channel to Bob (story 5).' },
};
const WHO = { alice: 'Alice', bob: 'Bob', carol: 'Carol', kay: 'Kay', mallory: 'Mallory', payer2: 'A second payer', time: 'Time', you: 'You' };
const STAGE_WORDS = { active: 'Active', underNotice: 'Under notice', settled: 'Settled', gone: 'Gone' };
const REFUSAL_WORDS = {
  wrongStage: 'the channel is not in the stage this step needs (fund, draw and notice need Active; settle and reclaim need Under notice; withdraw needs Settled)',
  notAuthorised: 'the credential this step needs is not satisfied: a key that did not sign, or a script whose policy does not hold over the whole transaction — and a mutual needs both participants\' consent, a key by signing, a script through its policy\'s consent key',
  zeroAmount: 'a fund of 0: funding is only funding',
  certMismatch: 'the certificate does not bind this channel: wrong certificate key or wrong tag — checked before anything else',
  beyondCertified: 'the counter plus the draw would exceed the certified figure',
  insufficientBalance: 'the draw exceeds the balance locked in the channel',
  noticeTooShort: 'the notice would end sooner than the notice period past the transaction’s upper bound',
  noticeNotElapsed: 'the transaction’s lower bound is before the notice ends',
  duplicateChannel: 'the same channel is stepped twice in one transaction: a channel has one UTxO at tip',
  mutualNotSolo: 'a mutual step must be the only channel step of its transaction; this batch steps another channel too',
  'invalid-nat': 'a number outside 0 … 2^53 − 1: the page represents a Lean Nat exactly and refuses anything else',
  'invalid-state': 'a channel or ledger that is not exactly one Lean constructor with nothing beside it',
  'invalid-action': 'a step that is not exactly one Lean Step constructor',
  'invalid-policy': 'a policy table that is not a list of (script, Policy) with every field a Nat and no script twice',
  'invalid-tx': 'a transaction that is not exactly a Lean Tx: steps over known tags, key signers and a validity interval',
  'slot-regression': 'the chain does not go backwards',
};
function explain(record) {
  if (!record || record.ok) return '';
  const w = REFUSAL_WORDS[record.reason] || record.reason;
  const at = record.subs && record.subs.length && 'error' in record.subs[record.subs.length - 1].result ? ' — at step ' + (record.subs.length) + ' of the transaction (tag ' + record.subs[record.subs.length - 1].tag + ', ' + record.subs[record.subs.length - 1].kind + ')' : '';
  return record.reason + (record.field ? ' (' + record.field + ')' : '') + ': ' + w + at + '.';
}
/* @@CORE:words:END@@ */
/* @@CORE:theorems@@ */
/* ---- the theorems as properties -------------------------------------------------
   One checker row per declaration of ChannelGoals.lean, keyed by its exact
   name: {exhibited, holds, notes, by: [name]}. `exhibited` is the antecedent
   holding non-vacuously on this record; `holds` the consequent (vacuously true
   when not exhibited). A boundary refusal exhibits nothing. Value comparisons
   in BigInt. The lamps fold the rows into the register's groups for display. */
const B = x => BigInt(x);
const subsOf = rec => rec.subs || [];
const accepted = s => 'ok' in s.result;           // stepFn v c st = .ok r (any r)
const continuing = s => accepted(s) && s.result.ok !== null;   // = .ok (some c')
const gone = s => accepted(s) && s.result.ok === null;         // = .ok none
const at = xs => xs.map(s => 'step ' + s.i).join(', ');
// a row over the sub-steps that exhibit it: holds when the consequent holds on each
function over(xs, consequent) {
  if (!xs.length) return { exhibited: false, holds: true };
  const fails = xs.filter(s => !consequent(s));
  return { exhibited: true, holds: fails.length === 0, notes: fails.length ? 'fails at ' + at(fails) : 'at ' + at(xs) };
}
const activeD = c => (stageKind(c.stage) === 'active' ? c.stage.active.drawn : null);
const underD = c => (stageKind(c.stage) === 'underNotice' ? c.stage.underNotice : null);
const uniq = xs => [...new Set(xs)];
const mentioned = rec => (rec.tx ? uniq(scriptsMentioned(rec.tx)) : []);
// the two-step sweep shape: tx.steps = [(a, .draw n cert), (b, .fund n)]
function sweepShape(rec) {
  const tx = rec.tx; if (!tx || tx.steps.length !== 2) return null;
  const [[a, s1], [b, s2]] = tx.steps;
  if (stepKind(s1) !== 'draw' || stepKind(s2) !== 'fund' || s1.draw.n !== s2.fund.n) return null;
  return { a, b, n: s1.draw.n, cert: s1.draw.cert, da: activeD(a), db: activeD(b) };
}
const sweepResult = sh => [{ ...sh.a, stage: { active: { drawn: sh.da + sh.n } }, balance: sh.a.balance - sh.n }, { ...sh.b, balance: sh.b.balance + sh.n }];
function sweepCommon(sh) { // ha hcert hspent hbal hb hpos htag
  return sh.da !== null && certBinds(sh.cert, sh.a.consts) && B(sh.da) + B(sh.n) <= B(sh.cert.spent) && sh.n <= sh.a.balance && sh.db !== null && sh.n > 0 && sh.a.consts.tag !== sh.b.consts.tag;
}
// an inversion row: every evaluated step of the kind, accepted ⇔ cond, and an accepted result equal to the stated one
function iff(rec, kind, cond, resultOf) {
  if (!rec.view) return { exhibited: false };
  const xs = subsOf(rec).filter(s => s.kind === kind);
  if (!xs.length) return { exhibited: false };
  const bad = xs.filter(s => accepted(s) !== !!cond(s) || (accepted(s) && canon(s.result.ok) !== canon(resultOf(s))));
  return { exhibited: true, holds: !bad.length, notes: bad.length ? 'fails at ' + at(bad) : xs.map(s => 'step ' + s.i + (accepted(s) ? ' accepted' : ' refused')).join(', ') };
}
const sweepRow = (rec, sh) => ({ exhibited: true, holds: rec.ok && canon(rec.result) === canon(sweepResult(sh)), notes: rec.ok ? 'the sweep of ' + sh.n : 'refused ' + rec.reason });
const PROPERTIES = {
  // T1: ∃ d, c.stage = .active d ∧ c'.stage = .active (d + n) ∧ c.balance = c'.balance + n
  draw_no_premium: rec => over(subsOf(rec).filter(s => s.kind === 'draw' && continuing(s)), s => { const d = activeD(s.channel), c2 = s.result.ok, n = s.step.draw.n; return d !== null && activeD(c2) !== null && B(activeD(c2)) === B(d) + B(n) && B(s.channel.balance) === B(c2.balance) + B(n); }),
  // T2: ∃ d, c'.stage = .active (d + n) ∧ d + n ≤ cert.spent
  draw_bounded_by_cert: rec => over(subsOf(rec).filter(s => s.kind === 'draw' && continuing(s)), s => { const d = activeD(s.channel), c2 = s.result.ok, n = s.step.draw.n; return d !== null && activeD(c2) !== null && B(activeD(c2)) === B(d) + B(n) && B(d) + B(n) <= B(s.step.draw.cert.spent); }),
  // T3: non-mutual continuing, drawnOf both = some → d ≤ d'
  drawn_monotone: rec => over(subsOf(rec).filter(s => s.kind !== 'mutual' && continuing(s) && drawnOf(s.channel.stage) !== null && drawnOf(s.result.ok.stage) !== null), s => B(drawnOf(s.channel.stage)) <= B(drawnOf(s.result.ok.stage))),
  // T4: draw continuing, c.stage = .active d, cert.spent ≤ d → n = 0 ∧ c'.balance = c.balance
  stale_cert_moves_nothing: rec => over(subsOf(rec).filter(s => s.kind === 'draw' && continuing(s) && activeD(s.channel) !== null && B(s.step.draw.cert.spent) <= B(activeD(s.channel))), s => s.step.draw.n === 0 && B(s.result.ok.balance) === B(s.channel.balance)),
  // T5: c.stage = .active d, cert.tag ≠ c.consts.tag → stepFn … (.draw n cert) = .error .certMismatch
  cert_wrong_tag_refused: rec => over(subsOf(rec).filter(s => s.kind === 'draw' && activeD(s.channel) !== null && s.step.draw.cert.tag !== s.channel.consts.tag), s => 'error' in s.result && s.result.error === 'certMismatch'),
  // T6: non-mutual continuing → c'.consts = c.consts
  constants_preserved: rec => over(subsOf(rec).filter(s => s.kind !== 'mutual' && continuing(s)), s => canon(s.result.ok.consts) === canon(s.channel.consts)),
  // T7: fund continuing → c'.stage = c.stage ∧ c'.balance = c.balance + n ∧ 0 < n
  fund_only_funds: rec => over(subsOf(rec).filter(s => s.kind === 'fund' && continuing(s)), s => canon(s.result.ok.stage) === canon(s.channel.stage) && B(s.result.ok.balance) === B(s.channel.balance) + B(s.step.fund.n) && s.step.fund.n > 0),
  // T8: settle continuing → ∃ d t, c.stage = .underNotice d t ∧ d + n ≤ cert.spent ∧ c'.balance + n = c.balance ∧ c'.stage = .settled
  settle_bounded: rec => over(subsOf(rec).filter(s => s.kind === 'settle' && continuing(s)), s => { const u = underD(s.channel), n = s.step.settle.n; return u !== null && B(u.drawn) + B(n) <= B(s.step.settle.cert.spent) && B(s.result.ok.balance) + B(n) === B(s.channel.balance) && s.result.ok.stage === 'settled'; }),
  // T9: draw or settle accepted (any r) → payee ∈ signers
  draw_requires_payee: rec => over(subsOf(rec).filter(s => (s.kind === 'draw' || s.kind === 'settle') && accepted(s)), s => memCred(s.channel.consts.payee, rec.view.signers)),
  // T10: fund / notice / withdraw / reclaim accepted → payer ∈ signers
  payer_steps_require_payer: rec => over(subsOf(rec).filter(s => ['fund', 'notice', 'withdraw', 'reclaim'].includes(s.kind) && accepted(s)), s => memCred(s.channel.consts.payer, rec.view.signers)),
  // T11: mutual accepted → both participants consent
  mutual_requires_both: rec => over(subsOf(rec).filter(s => s.kind === 'mutual' && accepted(s)), s => consents(rec.view, s.channel.consts.payer) && consents(rec.view, s.channel.consts.payee)),
  // T12: notice continuing → v.upper + noticePeriod ≤ t ∧ ∃ d, c.stage = .active d ∧ c'.stage = .underNotice d t
  notice_respects_period: rec => over(subsOf(rec).filter(s => s.kind === 'notice' && continuing(s)), s => { const t = s.step.notice.noticeEnds, d = activeD(s.channel), u = underD(s.result.ok); return B(rec.view.upper) + B(s.channel.consts.noticePeriod) <= B(t) && d !== null && u !== null && u.drawn === d && u.noticeEnds === t; }),
  // T13: reclaim = .ok none → ∃ d t, c.stage = .underNotice d t ∧ t ≤ v.lower
  reclaim_not_early: rec => over(subsOf(rec).filter(s => s.kind === 'reclaim' && gone(s)), s => { const u = underD(s.channel); return u !== null && B(u.noticeEnds) <= B(rec.view.lower); }),
  // T18: withdraw = .ok none → c.stage = .settled
  withdraw_only_after_settle: rec => over(subsOf(rec).filter(s => s.kind === 'withdraw' && gone(s)), s => s.channel.stage === 'settled'),
  // script_in_view: s ∈ scriptsMentioned tx, policyHolds env tx s = true → .script s ∈ (view env tx).signers
  script_in_view: rec => { if (!rec.tx || !rec.view) return { exhibited: false }; const ss = mentioned(rec).filter(s => policyHolds(rec.env, rec.tx, s)); if (!ss.length) return { exhibited: false }; const bad = ss.filter(s => !memCred({ script: { s } }, rec.view.signers)); return { exhibited: true, holds: !bad.length, notes: 'scripts ' + ss.join(' ') }; },
  // sweep_accepted: the two-step sweep with both credentials among the signers → txFn = .ok [some a', some b']
  sweep_accepted: rec => { const sh = sweepShape(rec); if (!sh || !rec.view || !sweepCommon(sh) || !memCred(sh.a.consts.payee, rec.view.signers) || !memCred(sh.b.consts.payer, rec.view.signers)) return { exhibited: false }; return sweepRow(rec, sh); },
  // T14: the sweep with keySigners = [], script payee at a and the same script as payer at b, b's tag pinned, minSweep ≤ n → accepted
  sweep_needs_no_key: rec => { const sh = sweepShape(rec); if (!sh || !sweepCommon(sh) || rec.tx.keySigners.length !== 0) return { exhibited: false }; const pa = sh.a.consts.payee, pb = sh.b.consts.payer; if (!('script' in pa) || !('script' in pb) || pa.script.s !== pb.script.s) return { exhibited: false }; const p = envPolicy(rec.env, pa.script.s); if (canon(sh.b.consts) !== canon(p.destination) || !(p.minSweep <= sh.n)) return { exhibited: false }; return sweepRow(rec, sh); },
  // T21: the sweep with k ∈ keySigners, .key k as payee of a and payer of b → accepted
  sweep_with_key: rec => { const sh = sweepShape(rec); if (!sh || !sweepCommon(sh)) return { exhibited: false }; const pa = sh.a.consts.payee, pb = sh.b.consts.payer; if (!('key' in pa) || !('key' in pb) || pa.key.k !== pb.key.k || !rec.tx.keySigners.includes(pa.key.k)) return { exhibited: false }; return sweepRow(rec, sh); },
  // stepAll_ok_of_mem: stepAll v l = .ok r → every x ∈ l has stepFn v x = .ok y
  stepAll_ok_of_mem: rec => { if (!rec.ok || !rec.tx) return { exhibited: false }; const xs = subsOf(rec); return { exhibited: true, holds: xs.length === rec.tx.steps.length && xs.every(accepted), notes: xs.length + ' steps' }; },
  // exists_release_pos: 0 < Σ releasedBy s → ∃ x ∈ l, 0 < releasedBy s x
  exists_release_pos: rec => { if (!rec.tx || !rec.nodup) return { exhibited: false }; const ss = mentioned(rec).filter(s => drawnFrom(s, rec.tx) > 0); if (!ss.length) return { exhibited: false }; return { exhibited: true, holds: ss.every(s => rec.tx.steps.some(x => releasedBy(s, x) > 0)), notes: 'scripts ' + ss.join(' ') }; },
  // policy_of_release: 0 < releasedBy s x, stepFn (view env tx) x = .ok y → policyHolds env tx s
  policy_of_release: rec => { if (!rec.tx || !rec.view) return { exhibited: false }; const pairs = []; for (const s of mentioned(rec)) for (const x of subsOf(rec)) if (accepted(x) && releasedBy(s, [x.channel, x.step]) > 0) pairs.push([s, x]); if (!pairs.length) return { exhibited: false }; const bad = pairs.filter(([s]) => !policyHolds(rec.env, rec.tx, s)); return { exhibited: true, holds: !bad.length, notes: pairs.map(([s, x]) => 'script ' + s + ' at step ' + x.i).join(', ') }; },
  // T15: txFn = .ok r, 0 < drawnFrom s tx → drawnFrom s tx ≤ fundedInto (policy s) tx + carveOut
  pinned_destination: rec => { if (!rec.ok) return { exhibited: false }; const ss = mentioned(rec).filter(s => drawnFrom(s, rec.tx) > 0); if (!ss.length) return { exhibited: false }; const bad = ss.filter(s => { const p = envPolicy(rec.env, s); return !(B(drawnFrom(s, rec.tx)) <= B(fundedInto(s, p, rec.tx)) + B(p.carveOut)); }); return { exhibited: true, holds: !bad.length, notes: ss.map(s => 'script ' + s + ': released ' + drawnFrom(s, rec.tx) + ', landed ' + fundedInto(s, envPolicy(rec.env, s), rec.tx) + ' + carve-out ' + envPolicy(rec.env, s).carveOut).join('; ') }; },
  // T20: txFn = .ok r, 0 < drawnFrom s tx → minSweep ≤ drawnFrom s tx
  min_sweep_enforced: rec => { if (!rec.ok) return { exhibited: false }; const ss = mentioned(rec).filter(s => drawnFrom(s, rec.tx) > 0); if (!ss.length) return { exhibited: false }; const bad = ss.filter(s => !(B(envPolicy(rec.env, s).minSweep) <= B(drawnFrom(s, rec.tx)))); return { exhibited: true, holds: !bad.length, notes: ss.map(s => 'script ' + s + ': ' + drawnFrom(s, rec.tx) + ' ≥ ' + envPolicy(rec.env, s).minSweep).join('; ') }; },
  // hasTag_iff: hasTag t ts = true ↔ t ∈ ts
  hasTag_iff: rec => { if (!rec.tx || !rec.tx.steps.length) return { exhibited: false }; const ts = rec.tx.steps.map(tagOf); const probe = [...ts, Math.max(...ts) + 1]; return { exhibited: true, holds: probe.every(t => hasTag(t, ts) === ts.includes(t)), notes: 'tags ' + ts.join(' ') }; },
  // nodupTags_cons: nodupTags (t :: ts) = true ↔ t ∉ ts ∧ nodupTags ts = true
  nodupTags_cons: rec => { if (!rec.tx || !rec.tx.steps.length) return { exhibited: false }; const ts = rec.tx.steps.map(tagOf); let holds = true; for (let i = 0; i < ts.length; i++) { const t = ts[i], rest = ts.slice(i + 1); if (nodupTags([t, ...rest]) !== (!rest.includes(t) && nodupTags(rest))) holds = false; } return { exhibited: true, holds, notes: 'tags ' + ts.join(' ') }; },
  // nodupTags_ne: nodupTags (l.map tagOf) = true, x ≠ y ∈ l → tagOf x ≠ tagOf y
  nodupTags_ne: rec => { if (!rec.tx || rec.tx.steps.length < 2 || !nodupTags(rec.tx.steps.map(tagOf))) return { exhibited: false }; const ts = rec.tx.steps.map(tagOf); let holds = true; for (let i = 0; i < ts.length; i++) for (let j = 0; j < ts.length; j++) if (i !== j && canon(rec.tx.steps[i]) !== canon(rec.tx.steps[j]) && ts[i] === ts[j]) holds = false; return { exhibited: true, holds, notes: 'tags ' + ts.join(' ') }; },
  // T16: txFn = .ok r, (c, .fund n) ∈ steps, (c', .draw n' cert) ∈ steps → c.tag ≠ c'.tag
  no_serial_hop: rec => { if (!rec.ok) return { exhibited: false }; const funds = rec.tx.steps.filter(x => stepKind(x[1]) === 'fund'), draws = rec.tx.steps.filter(x => stepKind(x[1]) === 'draw'); if (!funds.length || !draws.length) return { exhibited: false }; let holds = true; for (const f of funds) for (const d of draws) if (f[0].consts.tag === d[0].consts.tag) holds = false; return { exhibited: true, holds, notes: funds.length + ' fund(s), ' + draws.length + ' draw(s)' }; },
  // T22: c.stage = .active d, cert.key ≠ c.consts.certKey → stepFn … (.draw n cert) = .error .certMismatch
  cert_wrong_key_refused: rec => over(subsOf(rec).filter(s => s.kind === 'draw' && activeD(s.channel) !== null && s.step.draw.cert.key !== s.channel.consts.certKey), s => 'error' in s.result && s.result.error === 'certMismatch'),
  // T24: accepted tx, a mutual on a channel with a script participant s → (env.policy s).consentKey ∈ tx.keySigners
  mutual_needs_consent: rec => { if (!rec.ok || !rec.tx) return { exhibited: false }; const mus = rec.tx.steps.filter(([, st]) => stepKind(st) === 'mutual'); const ss = uniq(mus.flatMap(([c]) => [c.consts.payer, c.consts.payee].filter(cr => 'script' in cr).map(cr => cr.script.s))); if (!ss.length) return { exhibited: false }; const bad = ss.filter(s => !rec.tx.keySigners.includes(envPolicy(rec.env, s).consentKey)); return { exhibited: true, holds: !bad.length, notes: ss.map(s => 'script ' + s + ': consent key ' + envPolicy(rec.env, s).consentKey + (bad.includes(s) ? ' did not sign' : ' signed')).join(', ') }; },
  // stepAll_of_txFn: txFn = .ok r → stepAll (view env tx) tx.steps = .ok r
  stepAll_of_txFn: rec => { if (!rec.ok) return { exhibited: false }; return { exhibited: true, holds: canon(stepAll(rec.view, rec.tx.steps)) === canon({ ok: rec.result }), notes: rec.tx.steps.length + ' steps' }; },
  // consents_key: consents v (.key k) ↔ .key k ∈ v.signers — over every key credential the transaction's channels carry
  consents_key: rec => { if (!rec.view || !rec.tx) return { exhibited: false }; const crs = rec.tx.steps.flatMap(([c]) => [c.consts.payer, c.consts.payee]).filter(cr => 'key' in cr); if (!crs.length) return { exhibited: false }; return { exhibited: true, holds: crs.every(cr => consents(rec.view, cr) === memCred(cr, rec.view.signers)), notes: crs.length + ' key credential(s)' }; },
  // consents_script: consents v (.script s) ↔ s ∈ v.consents — over every script credential the transaction's channels carry
  consents_script: rec => { if (!rec.view || !rec.tx) return { exhibited: false }; const crs = rec.tx.steps.flatMap(([c]) => [c.consts.payer, c.consts.payee]).filter(cr => 'script' in cr); if (!crs.length) return { exhibited: false }; return { exhibited: true, holds: crs.every(cr => consents(rec.view, cr) === rec.view.consents.includes(cr.script.s)), notes: crs.length + ' script credential(s)' }; },
  // not_mutual_of_isMutual_false: a step that isMutual calls non-mutual is no mutual — over every evaluated step
  not_mutual_of_isMutual_false: rec => { if (!rec.view) return { exhibited: false }; const xs = subsOf(rec); if (!xs.length) return { exhibited: false }; const bad = xs.filter(s => !isMutual(s.step) && s.kind === 'mutual'); return { exhibited: true, holds: !bad.length, notes: xs.length + ' step(s)' }; },
  // released_eq_releasedBy: stepFn v c st = .ok r, st not a mutual → released s (c, st) r = releasedBy s (c, st), for every script mentioned
  released_eq_releasedBy: rec => { if (!rec.tx) return { exhibited: false }; const ss = mentioned(rec); const xs = subsOf(rec).filter(s => accepted(s) && s.kind !== 'mutual'); if (!ss.length || !xs.length) return { exhibited: false }; const bad = []; for (const s of ss) for (const x of xs) if (released(s, [x.channel, x.step], x.result.ok) !== releasedBy(s, [x.channel, x.step])) bad.push('script ' + s + ' at step ' + x.i); return { exhibited: true, holds: !bad.length, notes: bad.join(', ') || (ss.length + ' script(s) over ' + xs.length + ' accepted non-mutual step(s)') }; },
  // releasedAll_eq_drawn: stepAll v l = .ok r, hasMutual l = false → releasedAll s l r = Σ releasedBy s
  releasedAll_eq_drawn: rec => { if (!rec.ok || !rec.tx || hasMutual(rec.tx.steps)) return { exhibited: false }; const ss = mentioned(rec); if (!ss.length) return { exhibited: false }; const bad = ss.filter(s => B(releasedAll(s, rec.tx.steps, rec.result)) !== B(drawnFrom(s, rec.tx))); return { exhibited: true, holds: !bad.length, notes: ss.map(s => 'script ' + s + ': left ' + releasedAll(s, rec.tx.steps, rec.result) + ', counted ' + drawnFrom(s, rec.tx)).join('; ') }; },
  // T23: txFn = .ok r, 0 < releasedAll s → releasedAll s ≤ fundedInto s (policy s) + carveOut
  script_release_bounded: rec => { if (!rec.ok || !rec.tx || hasMutual(rec.tx.steps)) return { exhibited: false }; const ss = mentioned(rec).filter(s => releasedAll(s, rec.tx.steps, rec.result) > 0); if (!ss.length) return { exhibited: false }; const bad = ss.filter(s => { const p = envPolicy(rec.env, s); return !(B(releasedAll(s, rec.tx.steps, rec.result)) <= B(fundedInto(s, p, rec.tx)) + B(p.carveOut)); }); return { exhibited: true, holds: !bad.length, notes: ss.map(s => 'script ' + s + ': left ' + releasedAll(s, rec.tx.steps, rec.result)).join('; ') }; },
  // I1–I7: an accepting inversion checks both directions on every evaluated step of its kind: accepted ⇔ the condition, and the accepted result is exactly the stated one
  fund_ok_iff: rec => iff(rec, 'fund', s => activeD(s.channel) !== null && s.step.fund.n !== 0 && memCred(s.channel.consts.payer, rec.view.signers), s => ({ ...s.channel, balance: s.channel.balance + s.step.fund.n })),
  draw_ok_iff: rec => iff(rec, 'draw', s => { const d = activeD(s.channel), { n, cert } = s.step.draw; return d !== null && certBinds(cert, s.channel.consts) && B(d) + B(n) <= B(cert.spent) && n <= s.channel.balance && memCred(s.channel.consts.payee, rec.view.signers); }, s => ({ ...s.channel, stage: { active: { drawn: activeD(s.channel) + s.step.draw.n } }, balance: s.channel.balance - s.step.draw.n })),
  notice_ok_iff: rec => iff(rec, 'notice', s => { const d = activeD(s.channel), t = s.step.notice.noticeEnds; return d !== null && B(rec.view.upper) + B(s.channel.consts.noticePeriod) <= B(t) && memCred(s.channel.consts.payer, rec.view.signers); }, s => ({ ...s.channel, stage: { underNotice: { drawn: activeD(s.channel), noticeEnds: s.step.notice.noticeEnds } } })),
  settle_ok_iff: rec => iff(rec, 'settle', s => { const u = underD(s.channel), { n, cert } = s.step.settle; return u !== null && certBinds(cert, s.channel.consts) && B(u.drawn) + B(n) <= B(cert.spent) && n <= s.channel.balance && memCred(s.channel.consts.payee, rec.view.signers); }, s => ({ ...s.channel, stage: 'settled', balance: s.channel.balance - s.step.settle.n })),
  withdraw_ok_iff: rec => iff(rec, 'withdraw', s => s.channel.stage === 'settled' && memCred(s.channel.consts.payer, rec.view.signers), () => null),
  reclaim_ok_iff: rec => iff(rec, 'reclaim', s => { const u = underD(s.channel); return u !== null && B(u.noticeEnds) <= B(rec.view.lower) && memCred(s.channel.consts.payer, rec.view.signers); }, () => null),
  mutual_ok_iff: rec => iff(rec, 'mutual', s => consents(rec.view, s.channel.consts.payer) && consents(rec.view, s.channel.consts.payee), s => s.step.mutual.next),
  // I8: txFn = .ok r ↔ nodupTags ∧ ¬ (1 < length ∧ hasMutual) ∧ stepAll (view) steps = .ok r
  txFn_ok_iff: rec => { if (!rec.tx) return { exhibited: false }; const nd = nodupTags(rec.tx.steps.map(tagOf)), solo = !(1 < rec.tx.steps.length && hasMutual(rec.tx.steps)); const sa = nd && solo ? stepAll(view(rec.env, rec.tx), rec.tx.steps) : null; const cond = nd && solo && sa !== null && 'ok' in sa; const holds = rec.ok ? (cond && canon(sa.ok) === canon(rec.result)) : !cond; return { exhibited: true, holds, notes: (rec.ok ? 'accepted' : 'refused ' + rec.reason) + ': nodup ' + nd + ', solo ' + solo }; },
  // T17: txFn = .ok r, (c, .draw n cert) ∈ steps, c.payee = .key k → k ∈ keySigners
  key_payee_needs_key: rec => { if (!rec.ok) return { exhibited: false }; const ds = rec.tx.steps.filter(x => stepKind(x[1]) === 'draw' && 'key' in x[0].consts.payee); if (!ds.length) return { exhibited: false }; return { exhibited: true, holds: ds.every(x => rec.tx.keySigners.includes(x[0].consts.payee.key.k)), notes: 'keys ' + ds.map(x => x[0].consts.payee.key.k).join(' ') }; },
};
const THEOREMS = [
  { id: 'T1', title: 'No premium', lean: ['draw_no_premium'], plain: 'A draw records exactly the value that left: the counter advances by n and the balance drops by n.', exhibit: 'an accepted draw' },
  { id: 'T2', title: 'The certificate is the ceiling', lean: ['draw_bounded_by_cert'], plain: 'After a draw the counter does not exceed the certified figure.', exhibit: 'an accepted draw' },
  { id: 'T3', title: 'The counter never decreases', lean: ['drawn_monotone'], plain: 'No continuing non-mutual step decreases the counter.', exhibit: 'an accepted non-mutual step whose pre- and post-stage both carry a counter' },
  { id: 'T4', title: 'A stale certificate moves nothing', lean: ['stale_cert_moves_nothing'], plain: 'If the certified figure is already drawn, an accepted draw is for zero and the balance is unchanged.', exhibit: 'an accepted draw whose certificate is at or below the counter' },
  { id: 'T5', title: 'A certificate binds one channel', lean: ['cert_wrong_tag_refused'], plain: 'A draw with a certificate for another tag is refused certMismatch before anything else is looked at.', exhibit: 'a draw on an active channel with a certificate of another tag' },
  { id: 'T6', title: 'Constants are preserved', lean: ['constants_preserved'], plain: 'Every continuing non-mutual step keeps the constants.', exhibit: 'an accepted continuing non-mutual step' },
  { id: 'T7', title: 'Funding is only funding', lean: ['fund_only_funds'], plain: 'A fund keeps the stage, strictly increases the balance, and refuses zero.', exhibit: 'an accepted fund' },
  { id: 'T8', title: 'Settle is the last draw', lean: ['settle_bounded'], plain: 'Settle is bounded by the certified remainder and leaves the channel settled.', exhibit: 'an accepted settle' },
  { id: 'T9', title: 'Only the payee draws', lean: ['draw_requires_payee'], plain: 'Draw and settle require the payee credential among the signers.', exhibit: 'an accepted draw or settle' },
  { id: 'T10', title: 'Only the payer funds, gives notice, withdraws and reclaims', lean: ['payer_steps_require_payer'], plain: 'Fund, notice, withdraw and reclaim require the payer credential.', exhibit: 'an accepted fund, notice, withdraw or reclaim' },
  { id: 'T11', title: 'Mutual needs both', lean: ['mutual_requires_both'], plain: 'A mutual step requires the consent of both participants: a key by signing, a script by its consent key.', exhibit: 'an accepted mutual step' },
  { id: 'T12', title: 'Notice cannot be shortened', lean: ['notice_respects_period'], plain: 'The notice ends no sooner than the notice period past the transaction’s upper bound.', exhibit: 'an accepted notice' },
  { id: 'T13', title: 'Reclaim waits', lean: ['reclaim_not_early'], plain: 'Reclaim is accepted only from a channel under notice whose notice ended before the transaction’s lower bound.', exhibit: 'an accepted reclaim' },
  { id: 'T14', title: 'The payee does not transact', lean: ['sweep_needs_no_key'], plain: 'With a script payee and the same script as payer at the destination, the sweep is accepted with no key signature at all.', exhibit: 'a two-step sweep with no key signers, script credentials on both sides, the destination pinned and the minimum met' },
  { id: 'T15', title: 'Pinned destination', lean: ['pinned_destination'], plain: 'In an accepted transaction, what a script payee’s channels release is covered by what lands in its destinations plus the carve-out.', exhibit: 'an accepted transaction that releases from a script payee' },
  { id: 'T16', title: 'One hop per transaction', lean: ['no_serial_hop'], plain: 'A channel funded in a transaction is not drawn in the same transaction.', exhibit: 'an accepted transaction with a fund and a draw' },
  { id: 'T17', title: 'A key payee still needs its key', lean: ['key_payee_needs_key'], plain: 'A key payee’s draw needs that key among the signers; policies stand in for scripts only.', exhibit: 'an accepted transaction drawing from a key payee' },
  { id: 'T18', title: 'Withdraw only after settlement', lean: ['withdraw_only_after_settle'], plain: 'Withdraw is accepted only from a settled channel.', exhibit: 'an accepted withdraw' },
  { id: 'T20', title: 'Minimum sweep', lean: ['min_sweep_enforced'], plain: 'A non-zero draw through a script payee meets the policy’s minimum sweep.', exhibit: 'an accepted transaction that releases from a script payee' },
  { id: 'T22', title: 'A certificate binds one key', lean: ['cert_wrong_key_refused'], plain: 'A draw with a certificate signed by another key is refused certMismatch before anything else is looked at.', exhibit: 'a draw on an active channel with a certificate of another key' },
  { id: 'T23', title: 'What leaves is what is counted', lean: ['script_release_bounded'], plain: 'In an accepted transaction the balance that actually left a script payee’s channels is covered by what landed in its destination plus the carve-out.', exhibit: 'an accepted transaction whose script payee channels lost balance' },
  { id: 'T24', title: 'Mutual needs consent', lean: ['mutual_needs_consent'], plain: 'An accepted transaction with a mutual on a channel with a script participant carries that script’s policy consent key among the key signers; a policy holding is never consent.', exhibit: 'an accepted transaction whose mutual names a script participant' },
  { id: 'I1', title: 'fund, exactly', lean: ['fund_ok_iff'], plain: 'fund is accepted exactly when the channel is active, the amount is non-zero and the payer signed; the result adds the amount to the balance.', exhibit: 'any evaluated fund step, accepted or refused' },
  { id: 'I2', title: 'draw, exactly', lean: ['draw_ok_iff'], plain: 'draw is accepted exactly when the channel is active, the certificate binds, the counter plus the amount is within the certified figure, the balance covers it and the payee signed; the result advances the counter and lowers the balance.', exhibit: 'any evaluated draw step' },
  { id: 'I3', title: 'notice, exactly', lean: ['notice_ok_iff'], plain: 'notice is accepted exactly when the channel is active, the notice ends no sooner than the period past the upper bound and the payer signed; the result records the notice end.', exhibit: 'any evaluated notice step' },
  { id: 'I4', title: 'settle, exactly', lean: ['settle_ok_iff'], plain: 'settle is accepted exactly when the channel is under notice, the certificate binds, the counter plus the amount is within the certified figure, the balance covers it and the payee signed; the result is settled with the balance lowered.', exhibit: 'any evaluated settle step' },
  { id: 'I5', title: 'withdraw, exactly', lean: ['withdraw_ok_iff'], plain: 'withdraw is accepted exactly when the channel is settled and the payer signed; the channel leaves the ledger.', exhibit: 'any evaluated withdraw step' },
  { id: 'I6', title: 'reclaim, exactly', lean: ['reclaim_ok_iff'], plain: 'reclaim is accepted exactly when the channel is under a notice that ended at or before the lower bound and the payer signed; the channel leaves the ledger.', exhibit: 'any evaluated reclaim step' },
  { id: 'I7', title: 'mutual, exactly', lean: ['mutual_ok_iff'], plain: 'mutual is accepted exactly when both participants consent — a key by signing, a script by its consent key; the result is the named continuation.', exhibit: 'any evaluated mutual step' },
  { id: 'I8', title: 'a transaction, exactly', lean: ['txFn_ok_iff'], plain: 'A transaction is accepted exactly when no tag repeats, a mutual is the solo channel step if present, and every step is accepted in order under the shared view.', exhibit: 'every transaction, accepted or refused' },
  { id: 'T21', title: 'The key-signed sweep works today', lean: ['sweep_with_key'], plain: 'With key credentials on both sides and the key among the signers, the two-step sweep is accepted.', exhibit: 'a two-step sweep with one key on both sides, signed' },
  { id: 'L1', title: 'A satisfied script is a signer', lean: ['script_in_view'], plain: 'A mentioned script whose policy holds is among the signers every step sees.', exhibit: 'a transaction mentioning a script whose policy holds' },
  { id: 'L2', title: 'The sweep', lean: ['sweep_accepted'], plain: 'Draw n from a, fund n into b: accepted whenever both credentials are among the signers.', exhibit: 'a two-step sweep whose credentials are satisfied' },
  { id: 'L3', title: 'The batch', lean: ['stepAll_ok_of_mem', 'stepAll_of_txFn', 'exists_release_pos', 'policy_of_release'], plain: 'Every step of an accepted batch was accepted, under the shared view; a positive release has a positive contributor; a step that releases for a script was authorised by its policy.', exhibit: 'an accepted batch; a transaction releasing from a script' },
  { id: 'L5', title: 'Consent', lean: ['consents_key', 'consents_script', 'not_mutual_of_isMutual_false'], plain: 'A key consents by its own signature; a script only when its consent key signed; a step isMutual calls non-mutual is no mutual.', exhibit: 'any transaction with a view' },
  { id: 'L6', title: 'What left', lean: ['released_eq_releasedBy', 'releasedAll_eq_drawn'], plain: 'For an accepted step the balance that left a script payee’s channel is exactly what the policy counts; over a batch the drops sum to the releases.', exhibit: 'an accepted step of a script payee channel; an accepted batch mentioning a script' },
  { id: 'L4', title: 'Tags', lean: ['hasTag_iff', 'nodupTags_cons', 'nodupTags_ne'], plain: 'hasTag decides membership; a tag-nodup list has a head not in its tail; distinct members carry distinct tags.', exhibit: 'any transaction with steps' },
];
const MISSING_THEOREM_IDS = ['T19'];
function theoremReport(record) {
  const rows = {};
  for (const th of THEOREMS) for (const name of th.lean) {
    if (record.boundary) { rows[name] = { exhibited: false, holds: true, notes: 'boundary refusal: no Lean value', by: [name] }; continue; }
    const p = PROPERTIES[name];
    if (!p) { rows[name] = { exhibited: false, holds: false, notes: 'no property for ' + name, threw: true, by: [name] }; continue; }
    try { const r = p(record); rows[name] = { exhibited: !!r.exhibited, holds: r.exhibited ? !!r.holds : true, notes: r.notes || '', by: [name] }; }
    catch (e) { rows[name] = { exhibited: true, holds: false, notes: 'threw: ' + (e && e.message), threw: true, by: [name] }; }
  }
  return rows;
}
function lampsOf(rows) {
  const lamps = {};
  for (const th of THEOREMS) {
    const rs = th.lean.map(n => rows[n]).filter(Boolean);
    const ex = rs.filter(r => r.exhibited);
    lamps[th.id] = { exhibited: ex.length > 0, holds: ex.every(r => r.holds), by: ex.map(r => r.by[0]), threw: rs.some(r => r.threw) };
  }
  return lamps;
}
// the Lean cell for a record: the corpus cell whose env and tx are exactly this record's
const corpusIndex = new WeakMap();
function indexCorpus(corpus) {
  if (!corpus) return null;
  let ix = corpusIndex.get(corpus);
  if (ix) return ix;
  ix = { tx: new Map(), step: new Map() };
  for (const cell of corpus.txCells || []) ix.tx.set(canon({ env: cell.env, tx: cell.tx }), cell);
  for (const cell of corpus.stepCells || []) ix.step.set(canon({ view: cell.view, channel: cell.channel, step: cell.step }), cell);
  corpusIndex.set(corpus, ix);
  return ix;
}
const resultOfRecord = r => (r.ok ? { ok: r.result } : { error: r.reason });
function leanCellOf(corpus, record) {
  if (!corpus || record.boundary || !record.tx) return { found: false, agrees: null, id: null };
  const ix = indexCorpus(corpus);
  const cell = ix.tx.get(canon({ env: record.env, tx: record.tx }));
  if (!cell) return { found: false, agrees: null, id: null };
  return { found: true, agrees: canon(cell.result) === canon(resultOfRecord(record)), id: cell.id, leanResult: cell.result };
}
/* @@CORE:theorems:END@@ */
/* @@CORE:suite@@ */
/* ---- the scenario checker: a story is a tree ------------------------------------ */
// one story step is one node: a slot move (alone, or before the transaction of the same step), a seed, a certificate, a policy, or a transaction
function applyStoryStep(sess, st) {
  let s = sess;
  if (st.slot !== undefined) { const mv = setSlot(s, st.slot); if (!mv.ok) throw new Error('slot ' + st.slot + ': ' + mv.reason); s = mv.session; if (!st.tx) return { session: s, record: null, kind: 'time' }; }
  if (st.seed) return { session: seedSession(s, st.seed), record: null, kind: 'seed' };
  if (st.cert) return { session: addCert(s, st.cert), record: null, kind: 'cert' };
  if (st.policy) return { session: setPolicy(s, st.policy[0], st.policy[1]), record: null, kind: 'policy' };
  if (st.tx) { const out = attempt(s, st.tx); return { session: out.session, record: out.record, kind: 'tx' }; }
  return { session: s, record: null, kind: 'note' };
}
function expectProblems(label, st, out, corpus) {
  const problems = [];
  const e = st.expect;
  const r = out.record;
  if (!e) { if (st.tx) problems.push(label + ': a transaction step without expectations'); return problems; }
  if (!r) { problems.push(label + ': expectations on a step that is not a transaction'); return problems; }
  if (e.ok !== undefined && r.ok !== e.ok) problems.push(label + ': expected ' + (e.ok ? 'accepted' : 'refused') + ', got ' + (r.ok ? 'accepted' : 'refused ' + r.reason + (r.field ? '/' + r.field : '')));
  if (e.reason !== undefined && r.reason !== e.reason) problems.push(label + ': expected refusal ' + e.reason + ', got ' + r.reason);
  if (e.field !== undefined && r.field !== e.field) problems.push(label + ': expected field ' + e.field + ', got ' + r.field);
  if (e.post) for (const tag of Object.keys(e.post)) {
    const c = out.session.ledger.channels.find(x => x.consts.tag === Number(tag));
    if (!c) { problems.push(label + ': expected channel ' + tag + ' after the step; it is gone'); continue; }
    for (const f of Object.keys(e.post[tag])) if (canon(c[f]) !== canon(e.post[tag][f])) problems.push(label + ': channel ' + tag + '.' + f + ' expected ' + canon(e.post[tag][f]) + ', got ' + canon(c[f]));
  }
  if (e.gone) for (const tag of e.gone) if (out.session.ledger.channels.some(x => x.consts.tag === tag)) problems.push(label + ': expected channel ' + tag + ' gone; it is still on the ledger');
  if (e.view) { if (!r.view) problems.push(label + ': expected a pinned view; the record has none'); else for (const f of Object.keys(e.view)) if (canon(r.view[f]) !== canon(e.view[f])) problems.push(label + ': view.' + f + ' expected ' + canon(e.view[f]) + ', got ' + canon(r.view[f])); }
  if (!r.boundary) {
    const shown = Object.keys(r.rows).filter(n => r.rows[n].exhibited).sort();
    if (!Array.isArray(e.exhibits)) problems.push(label + ': exhibits not pinned (the step shows ' + (shown.join(' ') || 'nothing') + ')');
    else if (canon(shown) !== canon(e.exhibits.slice().sort())) problems.push(label + ': exhibits pinned ' + e.exhibits.join(' ') + ', the step shows ' + (shown.join(' ') || 'nothing'));
    for (const n of Object.keys(r.rows)) { if (r.rows[n].threw) problems.push(label + ': property ' + n + ' ' + r.rows[n].notes); else if (r.rows[n].exhibited && !r.rows[n].holds) problems.push(label + ': theorem ' + n + ' BROKEN: ' + r.rows[n].notes); }
    if (!corpus) problems.push(label + ': no Lean corpus: parity not checked');
    else if (!r.cell.found) problems.push(label + ': the Lean was not asked about this exact transaction (no cell)');
    else if (!r.cell.agrees) problems.push(label + ': Lean cell ' + r.cell.id + ' disagrees: Lean ' + canon(r.cell.leanResult) + ', core ' + canon(resultOfRecord(r)));
  } else if (!e.boundary) problems.push(label + ': refused at the boundary (' + r.reason + '/' + r.field + ') where a Lean verdict was expected');
  return problems;
}
function checkScenario(sc, label, corpus) {
  const problems = [];
  let stepsRun = 0;
  const exhibited = new Set();
  const runBranch = (sess0, steps, lbl) => {
    const timeline = [];
    let sess = sess0;
    steps.forEach((st, i) => {
      const l = lbl + ' step ' + i;
      let out;
      try { out = applyStoryStep(sess, st); } catch (e) { problems.push(l + ': ' + (e && e.message)); return; }
      stepsRun++;
      if (out.record) { for (const n of Object.keys(out.record.rows)) if (out.record.rows[n].exhibited) exhibited.add(n); }
      problems.push(...expectProblems(l, st, out, corpus));
      timeline.push({ step: st, session: out.session, record: out.record, kind: out.kind });
      sess = out.session;
    });
    return timeline;
  };
  let root;
  try { root = seedSession(newSession(sc.params, { corpus }), sc.seed || {}); } catch (e) { return { problems: [label + ': seed: ' + (e && e.message)], timeline: [], forks: [], stepsRun: 0, exhibited: [] }; }
  const timeline = runBranch(root, sc.steps || [], label);
  const forks = [];
  for (const fk of sc.forks || []) {
    const at = fk.at;
    if (!Number.isInteger(at) || at < -1 || at >= timeline.length) { problems.push(label + ' fork ' + fk.id + ': departs after trunk step ' + at + ', which does not exist'); continue; }
    const from = at === -1 ? root : timeline[at].session;
    forks.push({ id: fk.id, title: fk.title, at, timeline: runBranch(from, fk.steps || [], label + ' fork ' + fk.id) });
  }
  if (!(sc.steps || []).length) problems.push(label + ': a story with no trunk steps');
  return { problems, timeline, forks, stepsRun, exhibited: [...exhibited].sort(), root };
}
/* ---- the corpus checker: every cell replayed, every theorem on every applied step -- */
function checkCorpus(corpus) {
  const reasons = [];
  let applied = 0, refused = 0, theoremChecks = 0, txCells = 0, stepCells = 0;
  if (!corpus || typeof corpus !== 'object') return { reasons: ['no corpus'], applied, refused, theoremChecks, txCells, stepCells };
  if (corpus.schema !== 'tally-trace/1') reasons.push('schema ' + corpus.schema + ', expected tally-trace/1');
  const v = (fn, what) => { try { fn(); return true; } catch (e) { if (e && e.boundary) { reasons.push(what + ': corrupted: ' + e.reason + '/' + e.field); return false; } throw e; } };
  for (const cell of corpus.stepCells || []) {
    stepCells++;
    if (!v(() => { vStepView(cell.view, 'view'); vChannel(cell.channel, 'channel'); vStep(cell.step, 'step'); if (!isObj(cell.result)) refuse('invalid-state', 'result'); if ('ok' in cell.result) { if (cell.result.ok !== null) vChannel(cell.result.ok, 'result.ok'); } else if (!LEAN_REASONS.includes(cell.result.error)) refuse('invalid-state', 'result.error'); }, 'step cell ' + cell.id)) continue;
    let r;
    try { r = stepFn(cell.view, cell.channel, cell.step); } catch (e) { reasons.push('step cell ' + cell.id + ': the core refused at the boundary: ' + e.message); continue; }
    if (canon(r) !== canon(cell.result)) reasons.push('step cell ' + cell.id + ': Lean ' + canon(cell.result) + ', core ' + canon(r));
    if ('ok' in cell.result) applied++; else refused++;
  }
  for (const cell of corpus.txCells || []) {
    txCells++;
    if (!v(() => { vEnv(cell.env, 'env'); vTx(cell.tx, 'tx'); if (!isObj(cell.result)) refuse('invalid-state', 'result'); if ('ok' in cell.result) { if (!Array.isArray(cell.result.ok)) refuse('invalid-state', 'result.ok'); cell.result.ok.forEach((c, i) => { if (c !== null) vChannel(c, 'result.ok[' + i + ']'); }); } else if (!LEAN_REASONS.includes(cell.result.error)) refuse('invalid-state', 'result.error'); }, 'tx cell ' + cell.id)) continue;
    // replay through the ledger layer: the cell's channels are the ledger, its steps the request
    const ledger = { channels: [] };
    for (const [c] of cell.tx.steps) if (!ledger.channels.some(x => x.consts.tag === c.consts.tag)) ledger.channels.push(c);
    const req = { steps: cell.tx.steps.map(([c, st]) => [c.consts.tag, st]), keySigners: cell.tx.keySigners, lower: cell.tx.lower, upper: cell.tx.upper };
    const dup = cell.tx.steps.some((p, i) => cell.tx.steps.some((q, j) => i !== j && p[0].consts.tag === q[0].consts.tag && canon(p[0]) !== canon(q[0])));
    let r;
    if (dup) { try { r = txFn(cell.env, cell.tx); } catch (e) { reasons.push('tx cell ' + cell.id + ': boundary: ' + e.message); continue; } if (canon(r) !== canon(cell.result)) reasons.push('tx cell ' + cell.id + ': Lean ' + canon(cell.result) + ', core ' + canon(r)); if ('ok' in cell.result) applied++; else refused++; continue; }
    const rec = step(ledger, cell.env, req);
    if (rec.boundary) { reasons.push('tx cell ' + cell.id + ': the core refused at the boundary: ' + rec.reason + '/' + rec.field); continue; }
    if (canon(resultOfRecord(rec)) !== canon(cell.result)) reasons.push('tx cell ' + cell.id + ': Lean ' + canon(cell.result) + ', core ' + canon(resultOfRecord(rec)));
    if (canon(rec.tx) !== canon(cell.tx)) reasons.push('tx cell ' + cell.id + ': the core rebuilt a different Tx from the ledger');
    if ('ok' in cell.result) applied++; else refused++;
    const rows = theoremReport(rec);
    for (const n of Object.keys(rows)) { theoremChecks++; if (rows[n].threw) reasons.push('tx cell ' + cell.id + ': property ' + n + ' ' + rows[n].notes); else if (rows[n].exhibited && !rows[n].holds) reasons.push('tx cell ' + cell.id + ': theorem ' + n + ' BROKEN: ' + rows[n].notes); }
  }
  if (!txCells && !stepCells) reasons.push('the corpus has no cells');
  return { reasons, applied, refused, theoremChecks, txCells, stepCells };
}
/* @@CORE:suite:END@@ */
export {
  NAT_MAX, isNat, parseNat, Boundary, natAdd, canon, sha256Hex,
  LEAN_REASONS, BOUNDARY_REASONS, REASONS, LEAN_GUARDS, TRANSCRIBED_DEFS, STEP_KINDS, STAGE_KINDS, DEFAULT_POLICY,
  vChannel, vStep, vEnv, vTx, vTxReq, vLedger, vStepView, vCert, vPolicy, stepKind, stageKind, credEq, memCred, chEq,
  certBinds, consents, drawnOf, stepFn, releasedBy, landedIn, drawnFrom, fundedInto, envPolicy, policyHolds, scriptsMentioned, view, hasTag, nodupTags, isMutual, hasMutual, stepAll, tagOf, txFn, released, releasedAll,
  stepFnChecked, txFnChecked, step, replay,
  newSession, seedSession, addCert, setPolicy, setSlot, attempt, heldSoFar, channelOf, bestCert,
  NAMES, SCRIPT_NAMES, nameOfKey, nameOfScript, credWord, CAST, WHO, STAGE_WORDS, REFUSAL_WORDS, explain,
  PROPERTIES, THEOREMS, MISSING_THEOREM_IDS, theoremReport, lampsOf, leanCellOf, resultOfRecord, indexCorpus,
  checkScenario, checkCorpus, applyStoryStep,
};
