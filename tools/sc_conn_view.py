#!/usr/bin/env python3
"""sc_conn_view.py [--check] SRC OUTDIR: transcribe `Connection`'s spec vocabulary over `SpecConn` (scaffold SC-3, design §9.10).

Not a gate and carries no guarantee: it writes Verus source, which Verus then checks like any other. It reads the
`quic::conn` sources (SRC: a file, or the conn/ directory once it is split), takes the spec fns the 19 op relations
(`Connection::<op>_ensures`) reach, and rewrites each over the view by field substitution only:
  - a `Connection` receiver's field `f` becomes `<v>.<domain>.f` (DOMAIN below), a Vec or Ghost field loses its `@`
    (the view holds its view);
  - `Connection`/`Self` become `SpecConn`; a method keeps its name, a free fn its name;
  - the op relations themselves, the `wf` family and pub free fns that never mention `Connection` are not copied
    (the relations are written by hand in conn_step.rs; the free fns are imported).
Rerun it after the conn split (Task 10) to check that the transcription still matches the source text (`--check`).
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sc_vrename import vrename  # noqa: E402

NAMES = ([], [])  # SpecConn's methods and the transcribed free fns, set by main: every one is renamed `v_<name>`

# Connection's fields, by SpecConn domain (design §9.10: lc, close, out_log, crypto, streams, paths, cids, rec, live,
# plus the handshake's ids/parameters and the packet-number spaces). `pend` is not in the view: `settled` (part of the
# trait's `wf`) empties it at every pub call's boundary.
DOMAIN = {
    'now': 'now',  # top-level
    'hs_path': 'hs', 'ids': 'hs', 'local_tp': 'hs', 'peer_tp': 'hs', 'hs_done': 'hs',
    'paths': 'paths', 'chal_used': 'paths', 'spin': 'paths',
    'lc': 'lc', 'idle': 'lc',
    'recovery': 'rec',
    'recv_i': 'spaces', 'recv_h': 'spaces', 'recv_1': 'spaces',
    'sent_i': 'spaces', 'sent_h': 'spaces', 'sent_1': 'spaces',
    'probe_i': 'spaces', 'probe_h': 'spaces', 'probe_1': 'spaces',
    'live_i': 'live', 'live_h': 'live', 'complete': 'live',
    'crx_i': 'crypto', 'crx_h': 'crypto', 'crx_1': 'crypto', 'ctx_i': 'crypto', 'ctx_h': 'crypto',
    'streams': 'streams', 'dead': 'streams', 'events': 'streams',
    'local_cids': 'cids', 'peer_cids': 'cids', 'cid_updates': 'cids', 'tokens_registered': 'cids',
    'out_log': None, 'polled': None,
}
VIEWED = {'events', 'cid_updates', 'tokens_registered', 'out_log', 'polled'}  # Vec / Ghost: the view holds `@`
# Arguments taken by their views: a packet as `SpecPlain` (its frames as `Seq<SpecFrame>`), as the relations get them.
VIEW_ARGS = {
    'gate_spec': [('p: &PlainPacket', 'p: SpecPlain'), ('p.scid@', 'p.scid'), ('p.dcid@', 'p.dcid'),
                  ('count_ch(p.frames@)', 'count_ch(p.frames)')],
    'count_ch': [('s: Seq<Frame>', 's: Seq<SpecFrame>')],
}
SKIP = {'wf', 'settled', 'wf_parts', 'wf_streams', 'wf_amp', 'wf_pn', 'wf_log_paths', 'wf_dcids', 'wf_pieces',
        'pieces_with', 'pend_empty'}

SPEC = re.compile(r'^(\s*)(#\[verifier::opaque\]\s*)?(pub(\([a-z]+\))? )?(open(\((?:self|super|crate)\))? |closed )?spec fn (\w+)')


def read_src(p):
    if os.path.isdir(p):
        # mod.rs first: its `use` block is the one header() copies (the children hold only `use super::*`, T10)
        fs = sorted((f for f in os.listdir(p) if f.endswith('.rs')), key=lambda f: (f != 'mod.rs', f))
        return '\n'.join(open(os.path.join(p, f)).read() for f in fs)
    return open(p).read()


def defs_of(lines):
    d = {}
    i = 0
    while i < len(lines):
        m = SPEC.match(lines[i])
        if not m:
            i += 1
            continue
        name = m.group(7)
        a = i
        # doc comments and attributes above
        while a > 0 and (lines[a - 1].strip().startswith('///') or lines[a - 1].strip().startswith('#[')
                         or lines[a - 1].strip().startswith('//')):
            a -= 1
        j, depth, started = i, 0, False
        while j < len(lines):
            depth += lines[j].count('{') - lines[j].count('}')
            if '{' in lines[j]:
                started = True
            if started and depth <= 0:
                break
            j += 1
        method = len(m.group(1)) > 0
        if name not in d:
            d[name] = (method, lines[a:j + 1], m.group(3) is not None and m.group(4) is None)
        i = j + 1
    return d


def closure(d):
    # the op relations, and the API-level relations' extra vocabulary (next_timeout's)
    roots = [n for n in d if n.endswith('_ensures')] + ['timers_cover', 'crypto_held_ok']
    seen, st = set(), list(roots)
    while st:
        n = st.pop()
        if n in seen or n in SKIP:
            continue
        seen.add(n)
        for m in re.finditer(r'\b(\w+)\(', '\n'.join(d[n][1])):
            c = m.group(1)
            if c in d and c not in seen and c != n:
                st.append(c)
    return seen


def code_sub(ln, pat, rep):
    """`re.sub` on the code part of a line only: comments (RFC quotes above all) keep their text."""
    i = ln.find('//')
    return re.sub(pat, rep, ln) if i < 0 else re.sub(pat, rep, ln[:i]) + ln[i:]


def rewrite(name, method, text):
    sig = ' '.join(text)
    recv = {'self'} if method else set()
    for m in re.finditer(r'(\w+): (?:&)?Connection\b', sig):
        recv.add(m.group(1))
    out = []
    for ln in text:
        for r in recv:
            def sub(m):
                f = m.group(1)
                dom = DOMAIN[f]
                if dom is None:
                    path = '%s.%s' % (r, f)  # a top-level field of the view
                elif f == 'recovery':
                    path = '%s.rec' % r
                elif f == 'now':
                    path = '%s.now' % r
                else:
                    path = '%s.%s.%s' % (r, dom, f)
                return path + ('' if f in VIEWED else (m.group(2) or ''))
            ln = re.sub(r'\b%s\.(%s)\b(@)?(?!\s*\()' % (re.escape(r), '|'.join(DOMAIN)), sub, ln)
        ln = code_sub(ln, r'\bConnection\b', 'SpecConn')
        ln = code_sub(ln, r'\bSelf::', 'SpecConn::')
        ln = ln.replace('crate::', 'crate::')
        out.append(ln)
    if method:
        out = [l[4:] if l.startswith('    ') else l for l in out]
    return out


# ---------------------------------------------------------------------------------------------------------------------
# The step relations: `Connection::<op>_ensures` over the view, with the op's frame.
# ---------------------------------------------------------------------------------------------------------------------

# Inputs by their views (the relation is stated over what the composition above has: SpecPlain, Seq<u8>, ...).
PARAMS = [
    ('packets: Vec<PlainPacket>', 'packets: Seq<SpecPlain>'),
    ('error: Option<(u64, PlainPacket)>', 'error: Option<(u64, SpecPlain)>'),
    ('first: &PlainPacket', 'first: SpecPlain'),
    ('local_tp: &TransportParams', 'local_tp: TransportParams'),
    ('tp: &TransportParams', 'tp: TransportParams'),
    ('rand: &[u8; RAND_LEN]', 'rand: Seq<u8>'),
    ('tail: &[u8; 16]', 'tail: Seq<u8>'),
    ('data: &[u8]', 'data: Seq<u8>'),
    ('alpn: &[u8]', 'alpn: Seq<u8>'),
    ('reason: &[u8]', 'reason: Seq<u8>'),
    ('old_out: CapVec<u8>', 'old_out: Seq<u8>'),
    ('new_out: CapVec<u8>', 'new_out: Seq<u8>'),
    ('old_out: Vec<StreamEvent>', 'old_out: Seq<StreamEvent>'),
    ('new_out: Vec<StreamEvent>', 'new_out: Seq<StreamEvent>'),
    ('old_out: Vec<CidUpdate>', 'old_out: Seq<CidUpdate>'),
    ('new_out: Vec<CidUpdate>', 'new_out: Seq<CidUpdate>'),
    ('r: Option<OutDatagram>', 'r: Option<SpecOutDatagram>'),
    ('r: Option<Connection>', 'r: Option<SpecConn>'),
]
TEXT = [
    ('crate::protect::plains_view(packets@)', 'packets'), ('packets@', 'packets'), (', &h)', ', h)'),
    ('first.dcid@', 'first.dcid'), ('first.scid@', 'first.scid'), ('data@', 'data'), ('alpn@', 'alpn'),
    ('reason@', 'reason'), ('tail@', 'tail'), ('old_out@', 'old_out'), ('new_out@', 'new_out'), ('(d@', '(d'),
    (' d@', ' d'), ('c.wf() && ', ''),
]
# Conjuncts the trait states apart: `wf`/`settled` (ConnApi::wf), an output container's own invariants, the cost
# (x_conn_<op>, Task 20: every conjunct reading the old `Ghost<nat>` work count `r@`).
DROP = [re.compile(x) for x in (r'^new\.wf\(\)$', r'^new\.settled\(\)$', r'^new_out\.wf\(\)$',
                                r'^new_out\.cap\(\) == old_out\.cap\(\)$', r'\br@', r'^r matches Some\(c\) ==> c\.settled\(\)$')]


def conjuncts(body):
    """The `&&&` conjuncts of a relation body (lines between the signature and the closing brace), each with the
    comment lines above it."""
    out, cur, com = [], None, []
    for ln in body:
        st = ln.strip()
        if st.startswith('&&& '):
            if cur is not None:
                out.append(cur)
            cur = (com, [ln])
            com = []
        elif st.startswith('//') and (cur is None or True) and not st.startswith('//#') and not st.startswith('//='):
            com.append(ln)
        else:
            if cur is None:
                com.append(ln)
            else:
                cur[1].extend(com)
                com = []
                cur[1].append(ln)
    if cur is not None:
        out.append(cur)
    return out, com


def step_of(name, text, frames):
    op = name[:-len('_ensures')]
    t = '\n'.join(text)
    i = t.index('{')
    sig, body = t[:i], t[i + 1:t.rindex('}')]
    for a, b in PARAMS:
        sig = sig.replace(a, b)
    sig = re.sub(r',\s*r: Ghost<nat>,', ',', sig)
    sig = re.sub(r',\s*r: Ghost<nat>\)', ')', sig)
    sig = re.sub(r'pub open spec fn \w+_ensures', 'pub open spec fn conn_step_' + op, sig)
    sig = '\n'.join(code_sub(l, r'\bConnection\b', 'SpecConn') for l in sig.split('\n') if not l.strip().startswith('///'))
    sig = '\n'.join(l[4:] if l.startswith('    ') else l for l in sig.split('\n'))
    cs, tail = conjuncts([l for l in body.split('\n') if l.strip()])
    kept = []
    for com, lines in cs:
        j = '\n'.join(lines)
        first = j.strip()[4:].strip()
        flat = ' '.join(x.strip() for x in lines)[4:]
        if any(d.search(first) if d.pattern.startswith('^') else d.search(flat) for d in DROP):
            continue
        for a, b in TEXT:
            j = j.replace(a, b)
        j = '\n'.join(code_sub(l, r'\bConnection\b', 'SpecConn') for l in j.split('\n'))
        kept.append('\n'.join(l[4:] if l.startswith('    ') else l for l in com + j.split('\n')))
    fr = frames.get(op)
    if fr is not None:
        kept.append('    // The frame (design §9.10): every field the op never writes.\n    &&& frame_%s(old, new)' % op)
    doc = '/// `Connection::%s`\'s postcondition over the view (text unchanged but for the arguments\' views), less `wf`,\n' \
          '/// `settled` and the cost, which `ConnApi` states apart; plus the op\'s frame.' % op
    return doc + '\n' + sig.rstrip() + ' {\n' + '\n'.join(kept) + '\n}\n'


# ---------------------------------------------------------------------------------------------------------------------
# Frames: per op, the fields its body (and every `Connection` method it calls on `self`) never writes. The write set is
# over-approximated (a `&mut self` fn that assigns a field, calls a method on it, indexes it, or borrows it `&mut`), so
# the frame can only be weaker than the truth; the fill that implements ConnApi proves it.
# ---------------------------------------------------------------------------------------------------------------------
FIELDS = list(DOMAIN) + ['pend']


def exec_fns(src_):
    fns = {}
    pat = re.compile(r'^(\s*)(pub(\([a-z]+\))? )?fn (\w+)\s*[(<]')
    i = 0
    while i < len(src_):
        m = pat.match(src_[i])
        if not m:
            i += 1
            continue
        ind, n = m.group(1), m.group(4)
        j = i
        while j < len(src_) and not (src_[j] == ind + '{' or (src_[j].startswith(ind + ')') and src_[j].rstrip().endswith('{'))
                                     or (j == i and src_[j].rstrip().endswith(') {'))):
            j += 1
        if j >= len(src_):
            i += 1
            continue
        sig = '\n'.join(src_[i:j + 1])
        k, d = j, 0
        while k < len(src_):
            d += src_[k].count('{') - src_[k].count('}')
            if d <= 0:
                break
            k += 1
        fns.setdefault(n, []).append((sig, '\n'.join(src_[j:k + 1])))
        i = k + 1
    return fns


def writes(fns, n, seen):
    if n in seen:
        return set()
    seen.add(n)
    w = set()
    for sig, b in fns.get(n, []):
        if '&mut self' not in sig:
            continue
        for f in FIELDS:
            if re.search(r'self\.%s\b\s*(=[^=]|\.\w+\s*(::<[^>]*>)?\s*\(|\[|\.\w+\s*=[^=])' % f, b) \
                    or re.search(r'&mut self\.%s\b' % f, b):
                w.add(f)
        for c in re.findall(r'self\.(\w+)\s*\(', b) + re.findall(r'Self::(\w+)\s*\(', b):
            if c in fns:
                w |= writes(fns, c, seen)
    return w


def frame_of(op, w):
    """`frame_<op>(old, new)`: each domain none of whose fields `op` writes is equal; within a written domain, each
    unwritten field."""
    cl = []
    doms = {}
    for f, d in DOMAIN.items():
        doms.setdefault(d if d is not None else f, []).append(f)
    for d, fs in doms.items():
        if d in ('now',) or fs == [d] and DOMAIN[d] is None:
            if d not in w:
                cl.append('    &&& new.%s == old.%s' % (d, d))
            continue
        if d == 'rec':
            if 'recovery' not in w:
                cl.append('    &&& new.rec == old.rec')
            continue
        if not any(f in w for f in fs):
            cl.append('    &&& new.%s == old.%s' % (d, d))
        else:
            cl.extend('    &&& new.%s.%s == old.%s.%s' % (d, f, d, f) for f in fs if f not in w)
    body = '\n'.join(cl) if cl else '    true'
    return ('/// `%s` writes none of these (tools/sc_conn_view.py, from its body; ConnApi\'s fill proves it).\n'
            'pub open spec fn frame_%s(old: SpecConn, new: SpecConn) -> bool {\n%s\n}\n' % (op, op, body))


def emit(path, text, check):
    text = vrename(text, NAMES[0], NAMES[1], ['self', 'o', 'c', 'old', 'new'])
    if check:
        if open(path).read() != text:
            print('sc_conn_view: %s differs from the transcription (rerun without --check)' % path, file=sys.stderr)
            return False
        return True
    open(path, 'w').write(text)
    return True


def header(lines, what, frees=(), conn_names=()):
    o = ['//! GENERATED by tools/sc_conn_view.py from quic::conn (do not edit by hand; rerun the tool): ' + what,
         'use vstd::prelude::*;', '', 'use super::conn_view::*;']
    if 'step' in what:
        o += ['#[allow(unused_imports)]', 'use super::conn_vocab::*;']
        # the transcribed free fns by name, so they win over `crate::conn::*`'s `Connection` versions
        o += ['#[allow(unused_imports)]', '#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build', 'use super::conn_vocab::{%s};' % ', '.join(frees)]
    o += ['#[allow(unused_imports)]', 'use crate::conn::*;']
    if conn_names:
        # quic::conn's own free spec fns by name: some (`covers`) shadow a glob the source also imports
        o += ['#[allow(unused_imports)]', '#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build', 'use crate::conn::{%s};' % ', '.join(conn_names)]
    # the source's own imports (its crate-relative globs), so every name in a copied body resolves as it did there
    for ln in lines[:200]:
        if ln.startswith('verus!'):
            break
        if re.match(r'use (crate|byteq|wire)::', ln):
            o += ['#[allow(unused_imports)]', ln]
    if 'step' in what:
        o += ['#[allow(unused_imports)]', 'use crate::datagram::SpecPlain;']
    return o + ['', 'verus! {', '']


def main():
    check = '--check' in sys.argv
    a = [x for x in sys.argv[1:] if x != '--check']
    src, outdir = a
    lines = read_src(src).split('\n')
    d = defs_of(lines)
    closure_all = closure(d)
    keep = sorted(n for n in closure_all if not n.endswith('_ensures'))
    methods, frees = [], []
    for n in keep:
        method, text, pub = d[n]
        if not method and pub and 'Connection' not in '\n'.join(text):
            continue
        body = rewrite(n, method, text)
        for a_, b_ in VIEW_ARGS.get(n, []):
            j = '\n'.join(body)
            if a_ not in j:
                sys.exit('sc_conn_view: %s no longer has %r' % (n, a_))
            body = j.replace(a_, b_).split('\n')
        body = [re.sub(r'^(\s*)(pub(\([a-z]+\))? )?(open(\((?:self|super|crate)\))? |closed )?spec fn',
                       # T10 turned conn's `closed` spec fns into `open(super)` (child modules see the body); the view keeps them closed
                       lambda m: m.group(1) + 'pub ' + (m.group(4) or 'open ').replace('open(self) ', 'open ').replace('open(super) ', 'closed ').replace('open(crate) ', 'open ')
                       + 'spec fn', l) if SPEC.match(l) else l for l in body]
        (methods if method else frees).append(body)
    local = {re.search(r'spec fn (\w+)', '\n'.join(b)).group(1) for b in frees}
    conn_names = sorted(n for n, (m, t, pub) in d.items() if not m and pub and n not in local
                        and not n.endswith('_ensures') and n in closure_all)
    NAMES[0].extend(re.search(r'spec fn (\w+)', '\n'.join(b)).group(1) for b in methods)
    NAMES[1].extend(re.search(r'spec fn (\w+)', '\n'.join(b)).group(1) for b in frees)
    o = header(lines, "`Connection`'s spec vocabulary that the op relations read, over `SpecConn`\n"
               "//! (field substitution only).", (), conn_names)
    o.append('impl SpecConn {')
    for b in methods:
        o.extend('    ' + l if l else l for l in b)
        o.append('')
    if o[-1] == '':
        o.pop()
    o += ['}', '']
    for b in frees:
        o.extend(b)
        o.append('')
    o.append('} // verus!')
    # A child module sees the closed bodies (Rust privacy): ConnApi's satisfiability lemmas live there (Task 20).
    o += ['', '/// `ConnApi`\'s satisfiability lemmas (api/conn.rs `sat_ConnApi`), which read the closed bodies above.',
          '#[cfg(verus_keep_ghost)]', 'pub mod sat;',
          '', '/// The composition lemmas over the closed bodies above (transitivity, `keeps_later` opened; Task 23).',
          '#[cfg(verus_keep_ghost)]', 'pub mod trans;']
    ok = emit(os.path.join(outdir, 'conn_vocab.rs'), '\n'.join(o) + '\n', check)
    # the step relations and their frames
    fns = exec_fns(lines)
    ops = sorted(n[:-len('_ensures')] for n in d if n.endswith('_ensures'))
    # `accept` builds a connection: no old view to frame against.
    frames = {op: frame_of(op, writes(fns, op, set())) for op in ops if op in fns and op != 'accept'}
    free_names = sorted(re.search(r'spec fn (\w+)', '\n'.join(b)).group(1) for b in frees)
    o = header(lines, "`ConnApi`'s step relations: `Connection::<op>_ensures` over `SpecConn`, with\n"
               "//! each op's frame (design §9.10).", free_names, [n for n in conn_names if n not in free_names])
    for op in ops:
        if op in frames:
            o.append(frames[op])
        o.append(step_of(op + '_ensures', d[op + '_ensures'][1], frames))
    o.append('} // verus!')
    ok = emit(os.path.join(outdir, 'conn_step.rs'), '\n'.join(o) + '\n', check) and ok
    if not ok:
        sys.exit(1)
    print('sc_conn_view: %s %d methods, %d free fns, %d relations' % ('ok' if check else 'wrote', len(methods),
                                                                       len(frees), len(ops)))


if __name__ == '__main__':
    main()
