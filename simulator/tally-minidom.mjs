/*
 * tally-minidom.mjs — the minimal DOM the gates drive the page with.
 *
 * Parser, selectors, events, values, dataset, classList, a recording canvas,
 * createElementNS, requestAnimationFrame calling back once with a frozen
 * clock, matchMedia, localStorage, fake timers the smoke drains. What the page
 * uses and this DOM lacks throws — loudly, never silently.
 */
import { createContext, runInContext } from 'node:vm';

const VOID = new Set(['meta', 'link', 'input', 'br', 'hr', 'img', 'source', 'wbr']);
const missing = (what) => { throw new Error('minidom: the page used ' + what + ', which the minimal DOM does not provide'); };

class ClassList {
  constructor(el) { this.el = el; }
  get _set() { return new Set((this.el._attrs.get('class') || '').split(/\s+/).filter(Boolean)); }
  _write(s) { this.el._attrs.set('class', [...s].join(' ')); }
  add(...cs) { const s = this._set; for (const c of cs) s.add(c); this._write(s); }
  remove(...cs) { const s = this._set; for (const c of cs) s.delete(c); this._write(s); }
  toggle(c, force) { const s = this._set; const on = force === undefined ? !s.has(c) : !!force; if (on) s.add(c); else s.delete(c); this._write(s); return on; }
  contains(c) { return this._set.has(c); }
}
class Node {
  constructor(doc) { this.ownerDocument = doc; this.parentNode = null; this.childNodes = []; }
  get parentElement() { return this.parentNode instanceof Element ? this.parentNode : null; }
  remove() { if (this.parentNode) { const i = this.parentNode.childNodes.indexOf(this); if (i >= 0) this.parentNode.childNodes.splice(i, 1); this.parentNode = null; } }
}
class Text extends Node {
  constructor(doc, data) { super(doc); this.nodeType = 3; this.data = String(data); }
  get textContent() { return this.data; }
  set textContent(v) { this.data = String(v); }
  cloneNode() { return new Text(this.ownerDocument, this.data); }
}
class Element extends Node {
  constructor(doc, tag, ns) {
    super(doc); this.nodeType = 1; this.tagName = tag.toUpperCase(); this.localName = tag.toLowerCase(); this.namespaceURI = ns || 'http://www.w3.org/1999/xhtml';
    this._attrs = new Map(); this._listeners = new Map(); this._value = undefined; this.classList = new ClassList(this);
    this.dataset = new Proxy({}, { get: (_, k) => { if (typeof k !== 'string') return undefined; const a = 'data-' + k.replace(/[A-Z]/g, m => '-' + m.toLowerCase()); return this._attrs.has(a) ? this._attrs.get(a) : undefined; }, set: (_, k, v) => { this._attrs.set('data-' + String(k).replace(/[A-Z]/g, m => '-' + m.toLowerCase()), String(v)); return true; }, has: (_, k) => this._attrs.has('data-' + String(k).replace(/[A-Z]/g, m => '-' + m.toLowerCase())), ownKeys: () => [...this._attrs.keys()].filter(k => k.startsWith('data-')).map(k => k.slice(5).replace(/-([a-z])/g, (_, c) => c.toUpperCase())), getOwnPropertyDescriptor: () => ({ enumerable: true, configurable: true }) });
  }
  // attributes
  setAttribute(k, v) { this._attrs.set(String(k), String(v)); }
  getAttribute(k) { return this._attrs.has(k) ? this._attrs.get(k) : null; }
  hasAttribute(k) { return this._attrs.has(k); }
  removeAttribute(k) { this._attrs.delete(k); }
  get id() { return this._attrs.get('id') || ''; }
  set id(v) { this._attrs.set('id', String(v)); }
  get className() { return this._attrs.get('class') || ''; }
  set className(v) { this._attrs.set('class', String(v)); }
  get hidden() { return this._attrs.has('hidden'); }
  set hidden(v) { if (v) this._attrs.set('hidden', ''); else this._attrs.delete('hidden'); }
  get disabled() { return this._attrs.has('disabled'); }
  set disabled(v) { if (v) this._attrs.set('disabled', ''); else this._attrs.delete('disabled'); }
  get open() { return this._attrs.has('open'); }
  set open(v) { const was = this.open; if (v) this._attrs.set('open', ''); else this._attrs.delete('open'); if (was !== !!v) this.dispatchEvent(new Ev('toggle')); }
  get selected() { return this._attrs.has('selected'); }
  set selected(v) { if (v) this._attrs.set('selected', ''); else this._attrs.delete('selected'); }
  get checked() { return this._attrs.has('checked'); }
  set checked(v) { if (v) this._attrs.set('checked', ''); else this._attrs.delete('checked'); }
  get title() { return this._attrs.get('title') || ''; }
  set title(v) { this._attrs.set('title', String(v)); }
  get style() { if (!this._style) this._style = {}; return this._style; }
  set style(v) { this._attrs.set('style', String(v)); }
  get max() { return this._attrs.get('max') || ''; } set max(v) { this._attrs.set('max', String(v)); }
  get min() { return this._attrs.get('min') || ''; } set min(v) { this._attrs.set('min', String(v)); }
  get type() { return this._attrs.get('type') || ''; }
  // value: select → the selected option, else the attribute
  get value() {
    if (this.localName === 'select') { const opts = this.options; const sel = opts.find(o => o.selected) || opts[0]; return sel ? sel.value : ''; }
    if (this._value !== undefined) return this._value;
    return this._attrs.get('value') || '';
  }
  set value(v) {
    if (this.localName === 'select') { const opts = this.options; let hit = false; for (const o of opts) { const on = !hit && o.value === String(v); if (on) hit = true; o.selected = on; } if (!hit) for (const o of opts) o.selected = false; return; }
    this._value = String(v);
  }
  get options() { return this.localName === 'select' ? this.children.filter(c => c.localName === 'option') : missing('options on a non-select'); }
  get children() { return this.childNodes.filter(c => c instanceof Element); }
  get firstChild() { return this.childNodes[0] || null; }
  get firstElementChild() { return this.children[0] || null; }
  get lastChild() { return this.childNodes[this.childNodes.length - 1] || null; }
  get textContent() { return this.childNodes.map(c => c.textContent).join(''); }
  set textContent(v) { this.childNodes = []; if (v !== '' && v !== null && v !== undefined) this.append(String(v)); }
  get innerHTML() { return this.textContent; }
  set innerHTML(v) { if (v === '') { this.childNodes = []; return; } missing('innerHTML assignment (' + String(v).slice(0, 40) + ')'); }
  // tree
  _adopt(c) { if (typeof c === 'string' || typeof c === 'number') return new Text(this.ownerDocument, c); if (!(c instanceof Node)) missing('append of a non-node'); c.remove(); return c; }
  append(...cs) { for (const c of cs) { const n = this._adopt(c); n.parentNode = this; this.childNodes.push(n); } }
  appendChild(c) { this.append(c); return c; }
  prepend(...cs) { for (const c of cs.reverse()) { const n = this._adopt(c); n.parentNode = this; this.childNodes.unshift(n); } }
  replaceChildren(...cs) { for (const c of this.childNodes.slice()) c.parentNode = null; this.childNodes = []; this.append(...cs); }
  insertBefore(n, ref) { const x = this._adopt(n); x.parentNode = this; const i = ref ? this.childNodes.indexOf(ref) : -1; if (i < 0) this.childNodes.push(x); else this.childNodes.splice(i, 0, x); return x; }
  removeChild(c) { c.remove(); return c; }
  contains(n) { for (let x = n; x; x = x.parentNode) if (x === this) return true; return false; }
  cloneNode(deep) { const e = new Element(this.ownerDocument, this.localName, this.namespaceURI); for (const [k, v] of this._attrs) e._attrs.set(k, v); e._value = this._value; if (deep) for (const c of this.childNodes) e.append(c.cloneNode(true)); return e; }
  get nextSibling() { const p = this.parentNode; if (!p) return null; const i = p.childNodes.indexOf(this); return p.childNodes[i + 1] || null; }
  closest(sel) { for (let e = this; e; e = e.parentElement) if (matches(e, sel)) return e; return null; }
  matches(sel) { return matches(this, sel); }
  // queries
  querySelector(sel) { return query(this, sel)[0] || null; }
  querySelectorAll(sel) { return query(this, sel); }
  getElementsByTagName(t) { return all(this).filter(e => e.localName === t.toLowerCase()); }
  // events
  addEventListener(t, fn) { if (!this._listeners.has(t)) this._listeners.set(t, []); this._listeners.get(t).push(fn); }
  removeEventListener(t, fn) { const l = this._listeners.get(t); if (l) { const i = l.indexOf(fn); if (i >= 0) l.splice(i, 1); } }
  dispatchEvent(ev) {
    ev.target = ev.target || this;
    for (let e = this; e; e = e.parentNode) { ev.currentTarget = e; for (const fn of (e._listeners && e._listeners.get(ev.type)) || []) fn.call(e, ev); if (!ev.bubbles || ev._stopped) break; }
    if (ev.type === 'click' && !ev.defaultPrevented) {
      if (this.localName === 'summary' && this.parentElement && this.parentElement.localName === 'details') this.parentElement.open = !this.parentElement.open;
      if (this.localName === 'input' && this.type === 'checkbox') this.checked = !this.checked;
    }
    return !ev.defaultPrevented;
  }
  click() { if (this.disabled) return; this.dispatchEvent(new Ev('click', { bubbles: true })); }
  focus() {} blur() {}
  getBoundingClientRect() { return { top: 0, left: 0, bottom: 0, right: 0, width: 0, height: 0 }; }
  scrollIntoView() {}
  get clientWidth() { return 640; }
  get clientHeight() { return 240; }
  // canvas
  getContext(kind) {
    if (this.localName !== 'canvas') missing('getContext on a ' + this.localName);
    if (!this._ctx) { const ops = []; const rec = new Proxy({ ops, canvas: this, measureText: () => ({ width: 10 }) }, { get: (t, k) => (k in t ? t[k] : (...a) => { ops.push([k, ...a]); }), set: (t, k, v) => { ops.push(['set', k, v]); return true; } }); this._ctx = rec; }
    return this._ctx;
  }
  get width() { return Number(this._attrs.get('width') || 0); } set width(v) { this._attrs.set('width', String(v)); }
  get height() { return Number(this._attrs.get('height') || 0); } set height(v) { this._attrs.set('height', String(v)); }
  toString() { return '<' + this.localName + (this.id ? '#' + this.id : '') + '>'; }
}
class Ev {
  constructor(type, init) { this.type = type; this.bubbles = !!(init && init.bubbles); this.defaultPrevented = false; this.target = null; this._stopped = false; Object.assign(this, init && init.detail ? { detail: init.detail } : {}); if (init && init.key) this.key = init.key; }
  preventDefault() { this.defaultPrevented = true; }
  stopPropagation() { this._stopped = true; }
}
function all(root) { const out = []; const walk = n => { for (const c of n.childNodes) if (c instanceof Element) { out.push(c); walk(c); } }; walk(root); return out; }
// selectors: tag, #id, .class, [attr], [attr="v"], :not(simple), descendant (space), child (>), comma
function parseSimple(s) {
  const parts = []; let rest = s;
  while (rest.length) {
    let m;
    if ((m = /^([a-zA-Z][\w-]*|\*)/.exec(rest))) parts.push({ k: 'tag', v: m[1].toLowerCase() });
    else if ((m = /^#([\w-]+)/.exec(rest))) parts.push({ k: 'id', v: m[1] });
    else if ((m = /^\.([\w-]+)/.exec(rest))) parts.push({ k: 'class', v: m[1] });
    else if ((m = /^\[([\w-]+)(?:=("([^"]*)"|'([^']*)'|([^\]]*)))?\]/.exec(rest))) parts.push({ k: 'attr', a: m[1], v: m[2] === undefined ? undefined : (m[3] !== undefined ? m[3] : m[4] !== undefined ? m[4] : m[5]) });
    else if ((m = /^:not\(([^)]+)\)/.exec(rest))) parts.push({ k: 'not', v: parseSimple(m[1]) });
    else missing('selector syntax ' + JSON.stringify(rest));
    rest = rest.slice(m[0].length);
  }
  return parts;
}
function matchSimple(e, parts) {
  return parts.every(p => p.k === 'tag' ? (p.v === '*' || e.localName === p.v) : p.k === 'id' ? e.id === p.v : p.k === 'class' ? e.classList.contains(p.v) : p.k === 'attr' ? (p.v === undefined ? e.hasAttribute(p.a) : e.getAttribute(p.a) === p.v) : p.k === 'not' ? !matchSimple(e, p.v) : false);
}
function parseSelector(sel) {
  return sel.split(',').map(s => s.trim()).filter(Boolean).map(s => {
    const toks = s.replace(/\s*>\s*/g, ' > ').split(/\s+/);
    const chain = []; let comb = ' ';
    for (const t of toks) { if (t === '>') { comb = '>'; continue; } chain.push({ comb, parts: parseSimple(t) }); comb = ' '; }
    return chain;
  });
}
function matchChain(e, chain) {
  let i = chain.length - 1;
  if (!matchSimple(e, chain[i].parts)) return false;
  let cur = e;
  for (i = i - 1; i >= 0; i--) {
    const comb = chain[i + 1].comb;
    if (comb === '>') { cur = cur.parentElement; if (!cur || !matchSimple(cur, chain[i].parts)) return false; }
    else { cur = cur.parentElement; while (cur && !matchSimple(cur, chain[i].parts)) cur = cur.parentElement; if (!cur) return false; }
  }
  return true;
}
function matches(e, sel) { return parseSelector(sel).some(chain => matchChain(e, chain)); }
function query(root, sel) { const chains = parseSelector(sel); return all(root).filter(e => chains.some(ch => matchChain(e, ch))); }

class Document {
  constructor() { this.documentElement = new Element(this, 'html'); this.head = new Element(this, 'head'); this.body = new Element(this, 'body'); this.documentElement.append(this.head, this.body); this.title = ''; this._listeners = new Map(); this.nodeType = 9; this.childNodes = [this.documentElement]; }
  createElement(t) { return new Element(this, t); }
  createElementNS(ns, t) { return new Element(this, t, ns); }
  createTextNode(s) { return new Text(this, s); }
  getElementById(id) { return all(this.documentElement).find(e => e.id === id) || null; }
  querySelector(s) { return query(this.documentElement, s)[0] || null; }
  querySelectorAll(s) { return query(this.documentElement, s); }
  addEventListener(t, fn) { if (!this._listeners.has(t)) this._listeners.set(t, []); this._listeners.get(t).push(fn); }
  dispatchEvent(ev) { ev.target = ev.target || this; for (const fn of this._listeners.get(ev.type) || []) fn.call(this, ev); return !ev.defaultPrevented; }
  get activeElement() { return this.body; }
}
// a tolerant HTML parser for the page's own markup (no innerHTML from scripts)
function parseInto(doc, parent, html) {
  const re = /<!--[\s\S]*?-->|<\/([a-zA-Z][\w-]*)\s*>|<([a-zA-Z][\w-]*)((?:\s+[\w:-]+(?:\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>]+))?)*)\s*(\/?)>|([^<]+)/g;
  const stack = [parent];
  let m;
  const decode = s => s.replace(/&amp;/g, '&').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&#39;/g, "'").replace(/&nbsp;/g, ' ');
  while ((m = re.exec(html))) {
    if (m[0].startsWith('<!--')) continue;
    if (m[1]) { const t = m[1].toLowerCase(); for (let i = stack.length - 1; i > 0; i--) if (stack[i].localName === t) { stack.length = i; break; } continue; }
    if (m[2]) {
      const tag = m[2].toLowerCase();
      const svg = tag === 'svg' || stack[stack.length - 1].namespaceURI === 'http://www.w3.org/2000/svg';
      const el = new Element(doc, tag, svg ? 'http://www.w3.org/2000/svg' : undefined);
      for (const a of (m[3] || '').matchAll(/([\w:-]+)(?:\s*=\s*("([^"]*)"|'([^']*)'|([^\s>]+)))?/g)) el._attrs.set(a[1], decode(a[3] !== undefined ? a[3] : a[4] !== undefined ? a[4] : a[5] !== undefined ? a[5] : ''));
      stack[stack.length - 1].append(el);
      if (!m[4] && !VOID.has(tag)) stack.push(el);
      continue;
    }
    if (m[5] !== undefined) { const t = decode(m[5]); if (t.trim() || stack.length > 1) stack[stack.length - 1].append(new Text(doc, t)); }
  }
}

/* ---- the window ------------------------------------------------------------- */
export function makeWindow(opts) {
  opts = opts || {};
  const doc = new Document();
  const timers = []; let tid = 0; let now = 1000;   // the frozen clock: it advances only when the smoke drains timers
  const storage = new Map();
  const win = {
    document: doc, console, Math, JSON, Object, Array, Number, String, Boolean, Date, Map, Set, WeakMap, Symbol, Promise, Error, TypeError, RangeError, BigInt, Proxy, Reflect, parseInt, parseFloat, isNaN, isFinite, encodeURIComponent, decodeURIComponent, TextEncoder, Uint8Array, Uint32Array, structuredClone,
    location: { search: opts.search || '', href: 'file:///tally.html' + (opts.search || ''), hash: '' },
    innerWidth: 1200, innerHeight: 800, scrollY: 0, devicePixelRatio: 1,
    localStorage: { getItem: k => (storage.has(k) ? storage.get(k) : null), setItem: (k, v) => storage.set(k, String(v)), removeItem: k => storage.delete(k) },
    matchMedia: q => ({ matches: false, media: q, addEventListener() {}, addListener() {} }),
    getComputedStyle: () => ({ getPropertyValue: () => '#888' }),
    requestAnimationFrame: cb => { timers.push({ id: ++tid, at: now, fn: () => cb(now), kind: 'raf' }); return tid; },
    cancelAnimationFrame: id => { const i = timers.findIndex(t => t.id === id); if (i >= 0) timers.splice(i, 1); },
    setTimeout: (fn, ms) => { timers.push({ id: ++tid, at: now + (ms || 0), fn, kind: 'timeout' }); return tid; },
    clearTimeout: id => { const i = timers.findIndex(t => t.id === id); if (i >= 0) timers.splice(i, 1); },
    setInterval: (fn, ms) => { const id = ++tid; timers.push({ id, at: now + (ms || 0), fn, kind: 'interval', ms: ms || 0 }); return id; },
    clearInterval: id => { const i = timers.findIndex(t => t.id === id); if (i >= 0) timers.splice(i, 1); },
    performance: { now: () => now },
    addEventListener(t, fn) { doc.addEventListener('window:' + t, fn); },
    dispatchEvent(ev) { return doc.dispatchEvent(Object.assign(ev, { type: 'window:' + ev.type })); },
    Event: Ev, KeyboardEvent: Ev, CustomEvent: Ev,
    scrollTo() {},
    // the smoke drains the fake timers: every animation ends at once (frozen clock), every delayed fx runs; errors surface
    drain(maxRounds) {
      let rounds = 0, ran = 0;
      while (timers.length && rounds++ < (maxRounds || 200)) {
        timers.sort((a, b) => a.at - b.at);
        const t = timers.shift();
        if (t.kind === 'interval') { if (t.ms === 0) throw new Error('minidom: an interval of 0 ms would spin'); if (rounds > 50) continue; t.at = now + t.ms; timers.push(t); }
        t.fn(); ran++;
      }
      return ran;
    },
    pendingTimers: () => timers.length,
    tick(ms) { now += ms; },
  };
  win.window = win; win.self = win; win.globalThis = win;
  Object.defineProperty(doc, 'defaultView', { value: win });
  return win;
}
// load the page: parse the body markup, then run each <script> in the window's context
export function runPage(html, win) {
  const doc = win.document;
  const t = /<title>([^<]*)<\/title>/.exec(html); if (t) doc.title = t[1];
  const body = /<body>([\s\S]*)<\/body>/.exec(html); if (!body) throw new Error('minidom: no <body>');
  const scripts = [];
  const markup = body[1].replace(/<script>([\s\S]*?)<\/script>/g, (_, s) => { scripts.push(s); return ''; });
  parseInto(doc, doc.body, markup);
  const ctx = createContext(win);
  for (const s of scripts) runInContext(s, ctx, { filename: 'tally.html#script' });
  return win;
}
