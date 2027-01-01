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
It also writes the bridge between the two (QC-9, T24C-3): api_spec/conn_vocab/unfold.rs (each closed `v_f` equals its
body) and SRC/bridge.rs (`Connection::view_spec` and, per accessor, `c.view_spec().v_f(a) == c.f(a)`).
`--check` (quick.sh, verify.sh) regenerates every output in memory and fails on any difference from the tree. It
carries no guarantee: Verus proves every bridge lemma, so a stale transcription fails there too; the check names the
cause (rerun the tool) instead of a failed proof.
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
    'lc': 'lc', 'idle': 'lc', 'hs_dl': 'hs',
    'recv_i': 'spaces', 'recv_h': 'spaces', 'recv_1': 'spaces',
    'sent_i': 'spaces', 'sent_h': 'spaces', 'sent_1': 'spaces',
    'live_i': 'live', 'live_h': 'live', 'complete': 'live',
    'crx_i': 'crypto', 'crx_h': 'crypto', 'crx_1': 'crypto', 'ctx_i': 'crypto', 'ctx_h': 'crypto',
    'tls_left': 'crypto',
    'streams': 'streams', 'dead': 'streams', 'events': 'streams',
    'local_cids': 'cids', 'peer_cids': 'cids', 'cid_updates': 'cids', 'tokens_registered': 'cids',
    'issued_g': 'cids', 'add_mark': 'cids', 'od_add': 'cids', 'routed_g': 'cids', 'dirty_g': 'cids',
    'out_log': None, 'rx_log': None, 'polled': None, 'tls_out': None,
    'redraw_at': None,
}
# View fields that are no Connection field (QC-6b): each space's sent packet numbers are the recovery's store's
# (`Connection::sent`), so the view packs them from `rs` and a body's `pns_of(<c>.rs.store(k))` reads them back.
VIRTUAL = {'sent_i': 'pns_of(self.rs.store(PacketKind::Initial))',
           'sent_h': 'pns_of(self.rs.store(PacketKind::Handshake))',
           'sent_1': 'pns_of(self.rs.store(PacketKind::OneRtt))'}
# View fields outside DOMAIN (CONN-IF, ruling QC6A2-R10): the budgeted chain's recovery `rs`, by its D18 view, so
# `conn_has_backlog` and `backlog_step`'s clause see its backlog. Not in DOMAIN, so no vocabulary body may read it (the
# transcription would mistype it) and no frame names it: frames come from the old chain's bodies, which do not reach
# every `rs` write of the budgeted chain (sends, ACKs, the pump), so a frame clause on it would be a false promise.
# `ld`, its whole history, likewise: `conn_rec_kept` and the send's relation say it only goes on.
EXTRA_VIEW = {'rs': 'Some(self.rs.view())', 'ld': 'self.rs.ld()'}
# Per op, the fields its body may write: the frame is every other field (`frame_of`). QC-6b froze these when it deleted
# the pre-cutover chain, whose bodies they were read from (`writes`, plus CONN-IF's QC6A2-R10: `backlog_step` pumps the
# recovery backlog, whose acknowledged and lost HANDSHAKE_DONE, NEW_CONNECTION_ID and RETIRE_CONNECTION_ID frames update
# `hs_done`, `local_cids` and `peer_cids`, RFC 9000 §13.3). Each frame is a public promise the fill proves on the
# budgeted twin: a set here only shrinks by a proof, and an op not listed takes `writes` of its `_b` body (or its own).
FRAME_WRITES = {
    'backlog_step': {'crx_1', 'crx_h', 'crx_i', 'ctx_h', 'ctx_i', 'dead', 'events', 'hs_done', 'local_cids', 'peer_cids', 'streams'},
    'close': {'dead', 'lc', 'now', 'streams'},
    'crypto_read': {'crx_1', 'crx_h', 'crx_i', 'lc'},
    'crypto_write': {'ctx_h', 'ctx_i', 'lc', 'tls_left', 'tls_out'},
    'discard_closed': {'cid_updates', 'crx_h', 'crx_i', 'ctx_h', 'ctx_i', 'events', 'lc', 'live_h', 'live_i', 'local_cids', 'recv_1', 'recv_h', 'recv_i', 'sent_h', 'sent_i'},
    'free_teardown': {'crx_1', 'crx_h', 'crx_i', 'ctx_h', 'ctx_i', 'dead'},
    'on_datagram': {'chal_used', 'cid_updates', 'crx_1', 'crx_h', 'crx_i', 'ctx_h', 'ctx_i', 'dead', 'events', 'idle', 'issued_g', 'lc', 'live_i', 'local_cids', 'now', 'paths', 'peer_cids', 'pend', 'redraw_at', 'recv_1', 'recv_h', 'recv_i', 'rx_log', 'sent_1', 'sent_h', 'sent_i', 'spin', 'streams'},  # not live_h: RFC 9001 §4.9.2, TLS ends the Handshake space, no packet does
    'on_handshake_complete': {'chal_used', 'cid_updates', 'complete', 'crx_h', 'crx_i', 'ctx_h', 'ctx_i', 'dead', 'hs_done', 'issued_g', 'lc', 'live_h', 'live_i', 'local_cids', 'now', 'peer_tp', 'redraw_at', 'recv_h', 'recv_i', 'sent_h', 'sent_i', 'spin', 'streams'},
    'on_peer_params': {'dead', 'lc', 'now', 'peer_tp', 'streams'},
    'on_reset_candidate': {'dead', 'lc', 'now', 'streams'},
    'on_timeout': {'cid_updates', 'ctx_h', 'ctx_i', 'dead', 'issued_g', 'lc', 'local_cids', 'now', 'paths', 'peer_cids', 'pend', 'redraw_at', 'sent_1', 'sent_h', 'sent_i', 'streams'},
    'on_tls_alert': {'dead', 'lc', 'now', 'streams'},
    'poll_cid_updates': {'add_mark', 'cid_updates', 'dirty_g', 'od_add', 'routed_g', 'tokens_registered'},
    'poll_stream_events': {'events', 'streams'},
    'poll_transmit': {'ctx_h', 'ctx_i', 'dead', 'hs_done', 'idle', 'lc', 'local_cids', 'now', 'out_log', 'paths', 'peer_cids', 'pend', 'polled', 'recv_1', 'recv_h', 'recv_i', 'sent_1', 'sent_h', 'sent_i', 'streams'},
    'stream_release': {'streams'},
    'stream_reset': {'streams'},
    'stream_stop_sending': {'streams'},
    'stream_write': {'streams'},
}
# Per op, what it keeps of a field it writes, by accessor: these move the connection IDs' bookkeeping in `local_cids` (one
# retired, pending again or sent) but neither issue one nor move the reset tokens' key (RFC 9000 §10.3.2). The ops that may
# issue say it by `conn_cids_by`.
KEPT_CIDS = ('cids.local_cids.reset_key_spec()', 'cids.local_cids.ever_spec()', 'cids.local_cids.active_spec()')
FRAME_KEPT = {op: KEPT_CIDS for op in ('backlog_step', 'discard_closed', 'poll_transmit')}
# Connection's fields (read from its struct by main): one a vocabulary body reads must have a DOMAIN entry.
FIELDS_ALL = set()
OPAQUE = set()  # vocabulary accessors marked #[verifier::opaque]: their unfold and bridge reveal them
# Accessors whose body is one `forall` that Z3 does not see to be its own copy when the module is large: the unfold has its own prover.
ALONE = {'crypto_held_ok'}
VIEWED = {'events', 'cid_updates', 'tokens_registered', 'out_log', 'rx_log', 'polled', 'tls_out', 'issued_g', 'add_mark', 'od_add', 'routed_g', 'dirty_g', 'tls_left'}  # Vec / Ghost: the view holds `@`

# Ops that only set the clock, to `clamped` of the call's time (each caller's own ensures says so).
CLOCKED = ('backlog_step',)
# Arguments taken by their views: a packet as `SpecPlain` (its frames as `Seq<SpecFrame>`), as the relations get them.
VIEW_ARGS = {
    'gate_spec': [('p: &PlainPacket', 'p: SpecPlain'), ('p.scid@', 'p.scid'), ('p.dcid@', 'p.dcid'),
                  ('count_ch(p.frames@)', 'count_ch(p.frames)')],
    'count_ch': [('s: Seq<Frame>', 's: Seq<SpecFrame>')],
}
SKIP = {'frame_refused', 'owed_kept', 'wf', 'settled', 'wf_parts', 'wf_streams', 'wf_amp', 'wf_pn', 'wf_log_paths', 'wf_dcids', 'wf_pieces',
        'pieces_with', 'pend_empty', 'rs_view', 'ld_run', 'rec_st'}
# QC6-CUT4 (ruling QC6CUT4-R1): `rs_view()`, `rs` by its view, is EXTRA_VIEW's `rs` itself: a body reads the budgeted
# chain's recovery only through it (the liveness clause's timers), and the transcription reads the view's field.
RS_VIEW = re.compile(r'\.rs_view\(\)')
LD_RUN = re.compile(r'\.ld_run\(\)')  # the same for the recovery's history, the view's `ld`

SPEC = re.compile(r'^(\s*)(#\[verifier::opaque\]\s*)?(pub(\([a-z]+\))? )?(open(\((?:self|super|crate)\))? |closed )?spec fn (\w+)')


def generated(path):
    """A file this tool writes (the bridge in conn/): never read back as source."""
    with open(path) as f:
        return f.readline().startswith('//! GENERATED by tools/sc_conn_view.py')


def read_src(p):
    if os.path.isdir(p):
        # mod.rs first: its `use` block is the one header() copies (the children hold only `use super::*`, T10)
        fs = sorted((f for f in os.listdir(p) if f.endswith('.rs') and not generated(os.path.join(p, f))),
                    key=lambda f: (f != 'mod.rs', f))
        return '\n'.join(open(os.path.join(p, f)).read() for f in fs)
    return open(p).read()


TWICE = set()  # spec fn names defs_of met more than once: it keeps the first, so main refuses one it would transcribe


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
        if name in d:
            TWICE.add(name)
        else:
            d[name] = (method, lines[a:j + 1], m.group(3) is not None and m.group(4) is None)
        i = j + 1
    return d


def closure(d):
    # the op relations, and the API-level relations' extra vocabulary (next_timeout's)
    roots = [n for n in d if n.endswith('_ensures')] + ['timers_cover', 'crypto_held_ok', 'rec_armed', 'ld_alone', 'burst_armed']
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
            for f, e in VIRTUAL.items():
                ln = ln.replace(e.replace('self.', r + '.'), '%s.%s.%s' % (r, DOMAIN[f], f))
        for r in recv:
            for m in re.finditer(r'\b%s\.(\w+)\b(?!\s*\()' % re.escape(r), ln.split('//')[0]):
                if m.group(1) in FIELDS_ALL and m.group(1) not in DOMAIN and m.group(1) != 'pend':
                    sys.exit('sc_conn_view: %s reads Connection.%s, which has no SpecConn domain (add it to DOMAIN and '
                             'SpecConn, or to VIRTUAL)' % (name, m.group(1)))
        for r in recv:
            def sub(m):
                f = m.group(1)
                dom = DOMAIN[f]
                if dom is None:
                    path = '%s.%s' % (r, f)  # a top-level field of the view
                elif f == 'now':
                    path = '%s.now' % r
                else:
                    path = '%s.%s.%s' % (r, dom, f)
                return path + ('' if f in VIEWED else (m.group(2) or ''))
            ln = re.sub(r'\b%s\.(%s)\b(@)?(?!\s*\()' % (re.escape(r), '|'.join(DOMAIN)), sub, ln)
        ln = code_sub(ln, RS_VIEW, '.rs')
        ln = code_sub(ln, LD_RUN, '.ld')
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
    ('crate::protect::plains_view(packets@)', 'packets'), ('crate::protect::error_view(error)', 'error'), ('packets@', 'packets'), (', &h)', ', h)'),
    ('first.dcid@', 'first.dcid'), ('first.scid@', 'first.scid'), ('data@', 'data'), ('alpn@', 'alpn'),
    ('reason@', 'reason'), ('tail@', 'tail'), ('old_out@', 'old_out'), ('new_out@', 'new_out'), ('(d@', '(d'),
    (' d@', ' d'), ('c.wf() && ', ''), ('.rs_view()', '.rs'), ('.ld_run()', '.ld'), ('rand@', 'rand'),
]
# Conjuncts the trait states apart: `wf`/`settled` (ConnApi::wf), an output container's own invariants, the cost
# (x_conn_<op>, Task 20: every conjunct reading the old `Ghost<nat>` work count `r@`), and what PATHS_STEP has over the views
# (`conn_owed_unsent`).
DROP = [re.compile(x) for x in (r'^new\.wf\(\)$', r'^new\.settled\(\)$', r'^new_out\.wf\(\)$',
                                r'^new_out\.cap\(\) == old_out\.cap\(\)$', r'\br@', r'^r matches Some\(c\) ==> c\.settled\(\)$', r'^r is None ==> new\.owed_kept\(old\)$')]


# QS-4b (G1, conn/stream_count.rs): per op, the stream-count relations ConnApi's step adds, over the relation's
# parameters. The op's pub fn ensures each over the views (as it does its frame) and `lemma_step_<op>` requires it so.
# on_datagram, poll_transmit and on_timeout carry theirs separately (QC-6a2/6a3).
STREAMS_STEP = {
    'stream_write': ['conn_peer_step_by(old, new, write_fin(id, data.len(), fin, r), None)',
                     'conn_hist_step(old, new, ISet::empty(), write_of(id, data, r))',
                     'write_open(old.streams.streams, id, data.len(), fin, r)', 'conn_judges_kept(old, new)'],
    'stream_reset': ['conn_peer_step_by(old, new, None, Some(id))', 'conn_hist_step(old, new, ISet::empty(), None)', 'conn_judges_kept(old, new)',
                     'conn_reset_queued(old, new, id, code)', 'conn_reset_recorded(old, new, id, code)'],
}
# Master clause A: `conn_hist_step` is each op's step on the received and written stream bytes (streams/hist.rs); the
# relations `conn_release_step` and `conn_poll_step` hold it already (`release_step`, `poll_steps`).
# CONN-IF: on_tls_alert and on_reset_candidate close (the Some to None arm) or keep the streams; on_handshake_complete
# keeps them or closes them (its close paths).
for _op in ('close', 'on_peer_params', 'backlog_step', 'on_tls_alert', 'on_reset_candidate', 'on_handshake_complete'):
    STREAMS_STEP[_op] = ['conn_peer_step(old, new)', 'conn_hist_step(old, new, ISet::empty(), None)', 'conn_judges_kept(old, new)']
# CONN-IF (H34-R1): stream_release's step: only `id`'s release, its removal and the slot's credit (conn/stream_count.rs).
# Ruling RSF-R1: the application's stop pends STOP_SENDING with its code (`conn_stop_queued`, conn/stream_count.rs), as
# stream_reset pends RESET_STREAM (`conn_reset_queued`).
# Its history step may stop `id` (`conn_hist_by`), and records its code (`conn_stop_recorded`); no other op stops one.
STREAMS_STEP['stream_stop_sending'] = ['conn_peer_step(old, new)', 'conn_hist_by(old, new, ISet::empty(), None, ISet::empty(), Some(id))',
                                       'conn_judges_kept(old, new)', 'conn_stop_recorded(old, new, id, code)'] + ['conn_stop_queued(old, new, id, code)',
                                                                       'conn_stop_kept(old, new, id)']
STREAMS_STEP['stream_release'] = ['conn_release_step(old, new, id)', 'conn_judges_kept(old, new)']
# Ruling H34F-R3 (SAT-OPEN): the receive, timer and transmit paths step the streams too (G1 across them for H3ServerG).
# on_datagram also keeps the peer limits; poll_transmit does not (its MAX_STREAMS commits raise them), nor on_timeout.
# Ruling H34F-R14: on_datagram's appended events weigh at most the packets' load (a STREAM frame delivers at most its
# own length, `Deliver { max: data.len() }`; buffered bytes beyond wait for backlog_step's `deliver_some`).
STREAMS_STEP['on_datagram'] = ['conn_peer_step(old, new)', 'conn_hist_step(old, new, packets_frames(packets), None)', 'conn_limits_kept(old, new)',
                               'old.streams.streams is None ==> new.streams.streams is None',
                               'h3s_events_load(ev_pushed(old.streams.events, new.streams.events)) <= plains_load(packets)']
STREAMS_STEP['on_timeout'] = ['conn_peer_step(old, new)', 'conn_hist_step(old, new, ISet::empty(), None)', 'conn_judges_kept(old, new)']
# QS-G (G9): backlog_step's delivery queues at most one `Data` event of at most `B_PUMP` bytes (`deliver_some_b`), so
# its events weigh at most `B_PUMP + 1` (QuicServerG::pump_backlog's cost).
# What the record reported does to what our streams' frames told the client (RFC 9000 §13.3) is `conn_told_report`, no step that keeps it.
STREAMS_STEP['backlog_step'] = [c.replace('conn_judges_kept(', 'conn_judged(') for c in STREAMS_STEP['backlog_step']] + ['conn_told_report(old, new)'] + [
    'h3s_events_load(ev_pushed(old.streams.events, new.streams.events)) <= crate::conn::B_PUMP as nat + 1']
STREAMS_STEP['poll_transmit'] = ['conn_peer_step(old, new)', 'conn_hist_sent(old, new, ISet::empty(), None, frame_set(new.v_polled()))',
                                 'frames_held(new.v_streams_view(), new.v_polled())', 'conn_credits_sent(old, new)']
# E6 (streams/turns.rs): beside each clause on the streams' history, that no stream waits longer to be read; backlog_step's brings it nearer.
for _op, _cs in STREAMS_STEP.items():
    _at = [i for i, c in enumerate(_cs) if c.startswith('conn_hist_')]
    if _at:
        _cs.insert(_at[0] + 1, 'conn_turn_served(old, new)' if _op == 'backlog_step' else 'conn_turn(old, new)')
# Ruling H34F-R15: poll_stream_events hands the events over and its streams take a `poll_steps` over them (each
# taken event returns its bytes' credit and lets its stream deliver again), so its frame no longer keeps the streams.
STREAMS_STEP['poll_stream_events'] = ['conn_poll_step(old, new)']
# CONN-IF (QC6A2-R10): the recovery pump's progress (conn/rec_view.rs), ensured by the op's pub fns like STREAMS_STEP.
# With it E5 (conn/stream_count.rs): the op ends no connection in silence but on its ground (`conn_rx_ended`). Of
# on_timeout only its first part, as its ground is its own (`v_timed_out`).
REC_STEP = {'backlog_step': ['conn_rec_step(old, new)', 'conn_ld_pumped(old, new)']}
# CONN-IF (QC6CUT2-R3): every other op that does not send leaves the recovery's weight no higher (a pump step, an ACK's
# or a loss's batching and a discard each keep or lower it; `api::recovery::rec_weight`). `rs` is in no frame: the
# budgeted chain writes it in sends, ACKs, the pump and discards, so only this relation speaks of it.
for _op in ('close', 'crypto_read', 'crypto_write', 'discard_closed', 'free_teardown', 'on_datagram',
            'on_handshake_complete', 'on_peer_params', 'on_reset_candidate', 'on_timeout', 'on_tls_alert',
            'poll_cid_updates', 'poll_stream_events', 'stream_release', 'stream_reset', 'stream_stop_sending',
            'stream_write'):
    REC_STEP[_op] = ['conn_rec_kept(old, new)']
# An op with no work of loss recovery takes no step of it; the one that completes the handshake gives up two spaces.
for _op in REC_STEP:
    if _op not in ('backlog_step', 'on_datagram', 'on_timeout', 'on_handshake_complete', 'discard_closed'):
        REC_STEP[_op] += ['conn_rec_same(old, new)']
REC_STEP['on_handshake_complete'] += ['conn_ld_completed(old, new)']
REC_STEP['discard_closed'] += ['conn_ld_closed(old, new)']
# RFC 9002: the timer takes the steps A.9 names and no other, and a send's history goes on too.
REC_STEP['on_timeout'] += ['conn_ld_timed(old, new)']
# RFC 9000 §10: a connection an op ended silently had its ground (conn/stream_count.rs: nowhere to send, or no packet
# number to send under). `on_timeout`'s are its own ensures (`v_timed_out`), but for
# its first part.
ENDED_STEP = {_op: ['conn_rx_ended(old, new)'] for _op in REC_STEP if _op != 'on_timeout'}
ENDED_STEP['poll_transmit'] = ['conn_tx_ended(old, new)']
ENDED_STEP['on_timeout'] = ['conn_ended_less(old, new)']
ENDED_STEP['on_reset_candidate'] = ['conn_tail_ended(old, new)']
# RFC 9000 §10.2.1: no op but a datagram makes a closing connection owe its close again (conn/stream_count.rs).
for _op in ('close', 'crypto_read', 'crypto_write', 'discard_closed', 'on_handshake_complete', 'on_peer_params', 'on_reset_candidate',
            'on_timeout', 'on_tls_alert'):
    ENDED_STEP[_op] += ['conn_owed_kept(old, new)']
# RFC 9000 §10.2: of the ops a turn starts with, the closing or draining period they begin ends after the turn.
for _op in ('close', 'on_datagram', 'on_reset_candidate'):
    ENDED_STEP[_op] += ['conn_shut_now(old, new)']
# row echo-held-records: a poll that sends nothing fills no table (the glue closes for a full one before it polls)
REC_STEP['poll_transmit'] = ['conn_ld_sent(old, new, r is None)', 'r is None && crate::conn::conn_table_stuck(new) ==> crate::conn::conn_table_stuck(old)',
                             # RFC 9000 §12.3: an open connection that can number no packet in some space is closed by the poll.
                             'r is None && new.v_phase_spec() is Open ==> !new.v_pn_out()',
                             # RFC 9000 §10.2.1: a connection closing with no close sent yet sends one, if the path takes it and it has a number.
                             'r is None && old.v_phase_spec() is Closing && old.v_closes() == 0 && !(new.v_phase_spec() is Closed) && !old.v_pn_out()'
                             ' ==> old.v_budget_at(old.paths.paths.active_spec()) < crate::conn::CLOSE_DATAGRAM_MAX']
# N7 (ruling COORD-R3, api_spec/conn_paths.rs): the paths held. Every other op's frame keeps `paths` whole. `echoes_out` (RFC 9000 §8.2.2,
# api_spec/echoes.rs): the PATH_CHALLENGEs still to answer; conn/api_impl.rs has it from the invariant (`lemma_step_echoes`).
PATHS_STEP = {
    'accept': ['conn_accept_paths(r, path)', 'conn_accept_chals(r)', 'conn_accept_tp(r, first.dcid, local_tp)', 'conn_accept_ld(r, path, now)',
               'conn_accept_rx(r, path)', 'conn_accept_recs(r)'],
    'on_datagram': ['conn_paths_within(old, new, path)', 'conn_paths_fresh(old, new)', 'crate::api_spec::conn_paths::conn_chals_in(old, new, rand, first)', 'conn_spin_kept(old, new)', 'conn_moved_asked(old, new)', 'conn_probes_kept(old, new)'],
    'on_timeout': ['conn_paths_timer(old, new, rand)', 'conn_paths_timed(old, new)', 'crate::api_spec::echoes::echoes_out(old, new, None)'],
    'on_handshake_complete': ['conn_spin_kept(old, new)'],
    'poll_transmit': ['conn_paths_kept(old, new)', 'conn_chals_sent(old, r)', 'conn_paths_sent(old, new, r)', 'crate::api_spec::echoes::echoes_out(old, new, r)', 'conn_sent_held(old, r)',
                      # RFC 9000 §19.16: no ID that the client retired is given again.
                      'crate::api_spec::ids_held::ids_lived(new, r)', 'conn_owed_unsent(old, new, r is None)', 'conn_limited(new, r)', 'crate::conn::sent_marked(new, r)', 'crate::api_spec::ld_sent::conn_sent_counted(old, new, r)',
                      # RFC 9000 §13.3: no STREAM frame begins with what a report said the client acknowledged (api_spec/ld_reported.rs).
                      'crate::api_spec::ld_reported::poll_anew(new, r)', 'crate::conn::log_spun(new.v_out_log(), new.paths.spin)'],
}
# RFC 9001 §4.9 (api_spec/crypto_log.rs): which ops end the handshake or process a Handshake packet, so that the CRYPTO
# bytes TLS writes find their space live. Every other op's frame keeps `live.complete` and `recv_h`.
HS_STEP = {
    'accept': ['crate::api_spec::crypto_log::hs_fresh(r)'],
    'on_datagram': ['crate::api_spec::crypto_log::hs_moved_by(old, new, packets)'],
    # RFC 9000 §4: what we may send starts from the client's transport parameters, which stand once known.
    'on_peer_params': ['peer_tp_stands(old, new)'],
    'poll_transmit': ['crate::api_spec::crypto_log::hs_same(old, new)', 'crate::api_spec::crypto_log::spaces_unrevived(old, new)'],
}
# Phase 9b P4 (rule 6): a datagram sent while Closing carries the recorded close (api_spec/p9c.rs), which the CRYPTO ops
# keep (conn/stream_count.rs; the other ops' `conn_no_revival` or frame says so).
# `on_datagram`: why a datagram closes the connection, that an error handed over with it does (conn/rfcq.rs),
# each frame judged in the state the frames before it left (conn/frame_stop.rs), and the packets logged (rfc_conn.rs).
# `poll_transmit`: what it acknowledges and retires is in that log (api_spec/acks.rs), and the ID a datagram went under is
# marked as used (conn/tx_went.rs); `on_reset_candidate`: only the token of such an ID ends the connection (rfc_resets.rs).
CLOSE_STEP = {
    'on_datagram': ['crate::conn::conn_close_refused(old, new, packets, crate::conn::error_code_v(error))',
                    'crate::conn::conn_error_ends(new, path, datagram_len, packets, error)',
                    'crate::conn::conn_frames_judged(old, new, path, datagram_len, packets, error)',
                    'crate::rfc_conn::conn_rx_logged(old, new, path, datagram_len, now, packets, error)',
                    'crate::rfc_conn::conn_frames_lawful(old, new, crate::conn::error_code_v(error))',
                    'crate::rfc_conn::conn_ends_last(old, new)',
                    'crate::rfc_conn::conn_closed_why(old, new, path, datagram_len, now, packets, error)',
                    # A connection that stays open has recorded no close (lifecycle's `wf`).
                    'new.v_phase_spec() is Open ==> new.v_close_spec() is None'],
    'poll_transmit': ['close_tx_ok(old, r)', 'crate::api_spec::acks::conn_acks_told(old, new, r)'],
    'crypto_read': ['conn_close_kept(old, new)'],
    'crypto_write': ['conn_close_kept(old, new)'],
}
# RFC 9000 §10.3.1 (rfc_resets.rs): only the token of an ID of the client's that we have used and that is not retired ends the
# connection; `sent_marked` above (conn/tx_went.rs): the ID a datagram went under counts as used from then on.
CLOSE_STEP['on_reset_candidate'] = ['crate::rfc_resets::reset_so(old, new, tail)']
# N9 (SCT-R10, conn/cid_log.rs): the ops that issue CIDs grow `issued_g` by their draws only; every other op's frame
# keeps it (only `issue_cids` writes it). Ensured by the op's pub fns like REC_STEP.
CIDS_STEP = {_op: ['conn_issued_by(old, new, rand_cids(rand))'] for _op in ('on_datagram', 'on_timeout',
                                                                           'on_handshake_complete')}
CIDS_STEP['discard_closed'] = ['conn_issued_by(old, new, Seq::empty())']
# RFC 9000 §5.1.1 (api_spec/conn_paths.rs): an ID still short after a datagram (its draw refused, or never made) is drawn
# again at once (`Connection::arm_redraw`).
REDRAW_STEP = {'on_datagram': ['new.v_phase_spec() is Open && crate::api_spec::conn_paths::v_wants_id(new) ==> new.redraw_at == crate::api_spec::conn_paths::v_at_once(new.now) || packets.len() == 0 && new.redraw_at == old.redraw_at && new.cids == old.cids && crate::api_spec::conn_paths::v_wants_id(old)',
                              'new.cids.issued_g == old.cids.issued_g']}
REDRAW_STEP['on_timeout'] = ['crate::api_spec::conn_paths::v_armed_kept(old, new)',
                             'new.v_phase_spec() is Open ==> crate::api_spec::conn_paths::v_short_refused(old, new, rand)',
                             # N9: the ghost record of the IDs issued is the connection's own.
                             'new.cids.local_cids.issued() == new.cids.issued_g']
# Only the completing call draws; an ID it leaves short is drawn again at once (`arm_redraw`).
REDRAW_STEP['on_handshake_complete'] = ['!old.live.complete && new.v_phase_spec() is Open && crate::api_spec::conn_paths::v_wants_id(new) ==> new.redraw_at == crate::api_spec::conn_paths::v_at_once(new.now)',
                                        'crate::api_spec::conn_paths::v_armed_kept(old, new)',
                                        'crate::api_spec::conn_paths::v_due_kept(old, new)']
# conn/crypto_out.rs: every CRYPTO frame sent stays a piece of its own level's bytes. `conn_issued_by` holds it for the ops
# above; the rest of the ops whose frame leaves a send context or the log open state it alone.
for _op in ('backlog_step', 'free_teardown', 'crypto_write', 'poll_transmit'):
    CIDS_STEP[_op] = ['crypto_step(old, new)']
# N11 (SCT-R10, ruling COORD-R5, conn/cid_route.rs): a poll folds the log into the routed CIDs, keeps the clean mark only
# for a fresh log (then the log was valid), and appends token updates only after the log.
CIDS_STEP['poll_cid_updates'] = [
    'new.cids.routed_g == route_fold(old.cids.routed_g, old.cids.cid_updates)',
    'new.cids.dirty_g == old.cids.dirty_g + (if log_fresh(old.cids.routed_g, old.cids.cid_updates) { 0nat } else { 1nat })',
    'old.cids.dirty_g == 0 && log_fresh(old.cids.routed_g, old.cids.cid_updates) ==> route_valid(old.cids.routed_g, '
    'old.cids.cid_updates)',
    'forall|i: int| old_out.len() + old.cids.cid_updates.len() <= i < new_out.len() ==> (#[trigger] new_out[i]) '
    'is AddToken || new_out[i] is RemoveToken',
    'new_out.len() <= old_out.len() + old.cids.cid_updates.len() + 2 * PEER_CID_CAP',
]


# Option R (api_spec/passes.rs): `on_datagram_ensures` takes `first`, so its relation is one pass over a datagram. The relation and its
# bridge are `conn_step_pass` / `lemma_step_pass`; `conn_step_on_datagram`, what `ConnApi::on_datagram` names, is the pass with `first`.
STEP_NAME = {'on_datagram': 'pass'}
# More of a relation's doc comment, and what follows the relation.
DOC_MORE = {'on_datagram': ' One pass over a datagram (`api_spec::passes`): its packets up\n'
                           '/// to the first in error, and that error. The `first` counts the datagram and starts the draws of `rand`; a further one, of the same\n'
                           '/// datagram, goes on from there.'}
STEP_AFTER = {'on_datagram': """
/// What `on_datagram` does: the first pass over its datagram, all of it unless a packet was in error (`conn_step_pass`).
pub open spec fn conn_step_on_datagram(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
) -> bool {
    conn_step_pass(old, new, path, datagram_len, packets, error, now, rand, true)
}

/// The connection is between two passes over a datagram that came on `path` at `now` (`api_spec::passes`): open, the datagram counted if it
/// has the path, two of its four challenge draws left for a move to another path (RFC 9000 §9.3), its clock at the datagram's.
pub open spec fn mid_dgram(v: SpecConn, path: PathId, now: u64) -> bool {
    &&& v.v_phase_spec() is Open
    &&& v.paths.chal_used <= 2
    &&& now <= v.now
    &&& v.paths.paths.has(path) ==> super::p6::resp_slack(v.out_log, v.paths.paths.path(path), path)
}
"""}
# Comment lines above an added clause in the relation.
CLAUSE_NOTE = {'old.streams.streams is None ==> new.streams.streams is None':
               "A received packet makes no streams: the client's transport parameters do."}
# quic::conn's free spec fns a relation names by their full path, not through the `use`.
QUALIFIED = ('paths_in',)


def clauses(cs):
    return '\n'.join(('    // %s\n' % CLAUSE_NOTE[c] if c in CLAUSE_NOTE else '') + '    &&& ' +
                     c.replace('crate::api_spec::conn_paths::', 'super::conn_paths::') for c in cs)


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


# A step stated as two relations: `op` -> (the second's name, what marks its conjuncts, the argument only they read, its doc).
# `ConnApi` names both, and `lemma_step_<op>` ensures both of the exec ensures, so no conjunct goes unchecked.
SPLIT = {'on_reset_candidate': ('conn_reset_at', 'reset_matches_on(', 'path', '''//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# If the last 16 bytes of the datagram are identical in value to a
//# stateless reset token, the endpoint MUST enter the draining period
//# and not send any further packets on this connection.
/// `on_reset_candidate` of a datagram that came by `path`: a token of an ID sent with on that path ends the connection, and no
/// other does (§10.3.1 compares with the tokens of the datagram's remote address).''')}


def step_of(name, text, frames):
    op = name[:-len('_ensures')]
    t = '\n'.join(text)
    i = t.index('{')
    sig, body = t[:i], t[i + 1:t.rindex('}')]
    for a, b in PARAMS:
        sig = sig.replace(a, b)
    sig = re.sub(r',\s*r: Ghost<nat>,', ',', sig)
    sig = re.sub(r',\s*r: Ghost<nat>\)', ')', sig)
    sig = re.sub(r'pub open spec fn \w+_ensures', 'pub open spec fn conn_step_' + STEP_NAME.get(op, op), sig)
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
        # a relation over the views, read by the ensures itself (`conn_took_logged`): here both are views already
        j = re.sub(r'\b(old|new)\.view_spec\(\)', r'\1', j)
        j = '\n'.join(code_sub(l, r'\bConnection\b', 'SpecConn') for l in j.split('\n'))
        for q in QUALIFIED:
            j = '\n'.join(code_sub(l, r'\b%s\(' % q, 'crate::conn::%s(' % q) for l in j.split('\n'))
        kept.append('\n'.join(l[4:] if l.startswith('    ') else l for l in com + j.split('\n')))
    second = ''
    if op in SPLIT:
        other, mark, arg, odoc = SPLIT[op]
        mine = [k for k in kept if mark in k]
        kept = [k for k in kept if mark not in k]
        head, n = re.subn(r'\bconn_step_%s\(' % STEP_NAME.get(op, op), other + '(', sig.rstrip())
        sig, m = re.subn(r'\b%s: \w+, ' % arg, '', sig)
        if not mine or n != 1 or m != 1:
            sys.exit('sc_conn_view: the split of %s finds no conjunct or no argument' % op)
        # the second takes only what its conjuncts read
        for pn, pt in re.findall(r'\b(\w+): ([\w<>&;\[\] ]+?)(?=[,)])', head):
            if not re.search(r'\b%s\b' % pn, '\n'.join(mine)):
                head = re.sub(r',\s*%s: %s(?=[,)])' % (pn, re.escape(pt)), '', head)
        second = '\n' + odoc + '\n' + head + ' {\n' + '\n'.join(mine) + '\n}\n'
    fr = frames.get(op)
    if fr is not None:
        kept.append('    // The frame (design §9.10): every field the op never writes.\n    &&& frame_%s(old, new)' % op)
    if op in STREAMS_STEP:
        kept.append('    // QS-4b (G1): the streams\' step and the peer limits (conn/stream_count.rs).\n' +
                    clauses(STREAMS_STEP[op]))
    if op in REC_STEP:
        kept.append('    // CONN-IF (QC6A2-R10): the recovery pump\'s progress (conn/rec_view.rs).\n' +
                    clauses(REC_STEP[op]))
    if op in ENDED_STEP:
        kept.append('    // RFC 9000 §10: a silent end has its ground (conn/stream_count.rs).\n' +
                    clauses(ENDED_STEP[op]))
    if op in PATHS_STEP:
        kept.append('    // N7 (COORD-R3): the paths held (api_spec/conn_paths.rs).\n' +
                    clauses(PATHS_STEP[op]))
    if op in HS_STEP:
        kept.append('    // RFC 9001 §4.9: the handshake\'s spaces (api_spec/crypto_log.rs).\n' +
                    clauses(HS_STEP[op]))
    if op in CLOSE_STEP:
        kept.append('    // 9b P4: the recorded close (api_spec/p9c.rs, conn/stream_count.rs).\n' +
                    clauses(CLOSE_STEP[op]))
    if op in CIDS_STEP:
        kept.append('    // N9 (SCT-R10): the CIDs issued grow by the op\'s draws only (conn/cid_log.rs).\n' +
                    clauses(CIDS_STEP[op]))
    if op in REDRAW_STEP:
        kept.append('    // RFC 9000 §5.1.1: an ID still short is drawn again at once, or a draw for it was a repeat.\n' +
                    '\n'.join('    &&& ' + c for c in REDRAW_STEP[op]))
    doc = '/// `Connection::%s`\'s postcondition over the view (text unchanged but for the arguments\' views), less `wf`,\n' \
          '/// `settled` and the cost, which `ConnApi` states apart; plus the op\'s frame.' % op
    return doc + DOC_MORE.get(op, '') + '\n' + sig.rstrip() + ' {\n' + '\n'.join(kept) + '\n}\n' + second + STEP_AFTER.get(op, '')


# ---------------------------------------------------------------------------------------------------------------------
# Frames: per op, the fields its body (and every `Connection` method it calls on `self`) never writes. The write set is
# over-approximated (a `&mut self` fn that assigns a field, calls a method on it, indexes it, or borrows it `&mut`), so
# the frame can only be weaker than the truth; the fill that implements ConnApi proves it.
# ---------------------------------------------------------------------------------------------------------------------
FIELDS = list(DOMAIN) + ['pend', 'rs']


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
            if d == 'now' and op in CLOCKED:
                cl.append('    &&& old.%s <= new.%s' % (d, d))
            elif d not in w:
                cl.append('    &&& new.%s == old.%s' % (d, d))
            continue
        if not any(f in w for f in fs):
            cl.append('    &&& new.%s == old.%s' % (d, d))
        else:
            cl.extend('    &&& new.%s.%s == old.%s.%s' % (d, f, d, f) for f in fs if f not in w)
    cl.extend('    &&& new.%s == old.%s' % (k, k) for k in FRAME_KEPT.get(op, ()))
    body = '\n'.join(cl) if cl else '    true'
    return ('/// `%s` writes none of these (tools/sc_conn_view.py, from its body; ConnApi\'s fill proves it).\n'
            'pub open spec fn frame_%s(old: SpecConn, new: SpecConn) -> bool {\n%s\n}\n' % (op, op, body))


def emit(path, text, check, rename=True):
    if rename:
        text = vrename(text, NAMES[0], NAMES[1], ['self', 'o', 'c', 'old', 'new'])
    if check:
        if not os.path.exists(path) or open(path).read() != text:
            print('sc_conn_view: %s differs from the transcription (rerun without --check)' % path, file=sys.stderr)
            return False
        return True
    open(path, 'w').write(text)
    return True


def header(lines, what, frees=(), conn_names=()):
    o = ['//! GENERATED by tools/sc_conn_view.py from quic::conn (do not edit by hand; rerun the tool): ' + what,
         'use vstd::prelude::*;', '', 'use super::conn_view::*;']
    if 'step' in what:
        o += ['#[allow(unused_imports)]', 'use super::conn_vocab::*;', '#[allow(unused_imports)]', 'use super::conn_paths::*;']
        # the transcribed free fns by name, so they win over `crate::conn::*`'s `Connection` versions
        o += ['#[allow(unused_imports)]', '#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build', 'use super::conn_vocab::{%s};' % ', '.join(frees)]
    o += ['#[allow(unused_imports)]', 'use crate::conn::*;']
    if conn_names:
        # quic::conn's own free spec fns by name: some (`covers`) shadow a glob the source also imports
        o += ['#[allow(unused_imports)]', '#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build', 'use crate::conn::{%s};' % ', '.join(conn_names)]
    # the source's own imports (its crate-relative globs), so every name in a copied body resolves as it did there
    for prev, ln in zip([''] + lines[:200], lines[:200]):
        if ln.startswith('verus!'):
            break
        # conn_view's names come in through the glob above (a copied `use` would come twice)
        if re.match(r'use (crate|byteq|wire)::', ln) and not ln.startswith('use crate::api_spec::conn_view::'):
            o += ['#[allow(unused_imports)]'] + ([prev] if prev.startswith('#[cfg(') else []) + [ln]
    if 'step' in what:
        o += ['#[allow(unused_imports)]', 'use crate::datagram::SpecPlain;']
    return o + ['', 'verus! {', '']


# ---------------------------------------------------------------------------------------------------------------------
# The bridge (T24-C ruling T24C-3, fill QC-9): the vocabulary is `closed` in api_spec::conn_vocab and `Connection`'s
# originals are closed or `open(super)` in conn, so no module sees both bodies. Two generated halves meet in the middle:
#   - api_spec/conn_vocab/unfold.rs (a child of the vocabulary, which sees its bodies): per `v_f`, `lemma_unfold_v_f`,
#     `v_f` equals its body (over other `v_*` names);
#   - conn/bridge.rs (a child of conn, which sees Connection's bodies and fields): `view_spec`, the field-by-field
#     packing into `SpecConn` (DOMAIN), and per `v_f`, `lemma_bridge_f`: for every connection and argument,
#     `c.view_spec().v_f(a) == c.f(a)`, proved by `f`'s unfold and its callees' bridges (call-DAG order).
# The vocabulary stays closed (S8 finding 4): only a proof that calls a bridge lemma sees an equality.
# ---------------------------------------------------------------------------------------------------------------------
STRUCT = {'hs': 'SpecHs', 'paths': 'SpecPaths', 'lc': 'SpecLifecycle', 'spaces': 'SpecSpaces', 'live': 'SpecLive',
          'crypto': 'SpecCrypto', 'streams': 'SpecStreams', 'cids': 'SpecCids'}


def split_top(s):
    out, cur, d = [], '', 0
    for ch in s:
        if ch in '(<[':
            d += 1
        elif ch in ')>]':
            d -= 1
        if ch == ',' and d == 0:
            out.append(cur)
            cur = ''
        else:
            cur += ch
    if cur.strip():
        out.append(cur)
    return [x.strip() for x in out if x.strip()]


def sig_parts(lines):
    """(name, method, [(param, type)], decreases, body lines) of a spec fn's text, comments dropped."""
    s = next(i for i, l in enumerate(lines) if SPEC.match(l))
    code = [l.split('//')[0].rstrip() for l in lines[s:]]
    code = [l for l in code if l.strip()]
    t = '\n'.join(code)
    m = re.search(r'spec fn (\w+)\(', t)
    i, j, d = m.end(), m.end(), 1
    while d:
        d += (t[j] == '(') - (t[j] == ')')
        j += 1
    ps = split_top(t[i:j - 1])
    method = bool(ps) and ps[0] == '&self'
    params = [tuple(x.strip() for x in p.split(':', 1)) for p in ps if p != '&self']
    rest = t[j:]
    k = rest.index('{')
    dec = re.search(r'decreases\s+(.*?),?\s*$', rest[:k], re.S)
    body = rest[k + 1:rest.rindex('}')].split('\n')
    body = [l for l in body if l.strip()]
    ind = min(len(l) - len(l.lstrip()) for l in body)
    return m.group(1), method, params, dec.group(1) if dec else None, [l[ind:] for l in body]


def callees(body, names, me):
    out = []
    for m in re.finditer(r'\bv_(\w+)\(', '\n'.join(body)):
        n = m.group(1)
        if n in names and n != me and n not in out:
            out.append(n)
    return out


# Unfold lemmas whose empty body Z3 does not close (incomplete quantifiers): the body to write instead.
HINTS = {
    'crypto_held_ok': [
        '    if v_crypto_held_ok(c) {',
        '        assert forall|k: PacketKind| #![trigger c.v_crypto_held(k)] c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER && c.v_crypto_base_spec(k) <= c.v_crypto_contiguous_spec(k)',
        '            && c.v_crypto_load(k) <= MAX_CRYPTO_BUFFER + crate::aead::MAX_UDP_PAYLOAD by {',
        '            assert(c.v_crypto_held(k) <= MAX_CRYPTO_BUFFER);',
        '        }',
        '    }',
    ],
}


def unfold_file(vdefs):
    o = ['//! GENERATED by tools/sc_conn_view.py from the vocabulary above (do not edit by hand; rerun the tool): each',
         '//! closed accessor of `SpecConn` equals its body. A child of the vocabulary module, so it sees the closed bodies;',
         '//! conn/bridge.rs, which sees `Connection`\'s, joins the two (T24C-3).',
         'use vstd::prelude::*;', '', 'use super::super::conn_view::*;', 'use super::*;', '', 'verus! {', '']
    for n, (method, params, dec, body) in vdefs.items():
        args = ', '.join(p for p, _ in params)
        sig = ', '.join(['this: SpecConn'] * method + ['%s: %s' % p for p in params])
        call = ('this.v_%s(%s)' if method else 'v_%s(%s)') % (n, args)
        b = [code_sub(l, r'\bself\b', 'this') for l in body]
        o += ['/// `v_%s`\'s body.' % n] + ['#[verifier::spinoff_prover]'] * (n in ALONE) + ['pub proof fn lemma_unfold_v_%s(%s)' % (n, sig),
              '    ensures', '        %s == ({' % call] + ['            ' + l for l in b] + ['        }),', '{']
        if n in OPAQUE:
            o.append('    reveal(%sv_%s);' % ('SpecConn::' if method else '', n))
        o += HINTS.get(n, []) + ['}', '']
    o.append('} // verus!')
    return '\n'.join(o) + '\n'


def conn_paths(src):
    """Each conn free spec fn's path from a child of conn: `super::<file>::f`, or `super::f` for mod.rs."""
    out = {}
    for f in sorted(os.listdir(src)):
        if not f.endswith('.rs') or generated(os.path.join(src, f)):
            continue
        for ln in open(os.path.join(src, f)).read().split('\n'):
            m = SPEC.match(ln)
            if m and not m.group(1):
                out.setdefault(m.group(7), 'super::' if f == 'mod.rs' else 'super::%s::' % f[:-3])
    return out


def bridge_arg(name, ctype, vtype):
    """(quantified variable, its vocabulary argument, its `Connection` argument)."""
    if vtype == 'SpecConn':
        return '%s: Connection' % name, '%s.view_spec()' % name, name
    if ctype == '&PlainPacket' and vtype == 'SpecPlain':
        return '%s: PlainPacket' % name, '%s@' % name, '&%s' % name
    if ctype == 'Seq<Frame>' and vtype == 'Seq<SpecFrame>':
        return '%s: Seq<Frame>' % name, 'frames_view(%s)' % name, name
    if ctype != vtype:
        sys.exit('sc_conn_view: no bridge for %s: %s (vocabulary %s)' % (name, ctype, vtype))
    return '%s: %s' % (name, ctype), name, name


def bridge_file(vdefs, cdefs, paths, steps=()):
    names = set(vdefs)
    # call-DAG order: callees first
    order, seen = [], set()

    def visit(n, stack):
        if n in seen:
            return
        if n in stack:
            sys.exit('sc_conn_view: the vocabulary is recursive through %s' % n)
        for c in callees(vdefs[n][3], names, n):
            visit(c, stack | {n})
        seen.add(n)
        order.append(n)
    for n in sorted(vdefs):
        visit(n, set())
    o = ['//! GENERATED by tools/sc_conn_view.py from quic::conn (do not edit by hand; rerun the tool): `view_spec`, a',
         '//! connection\'s `SpecConn`, and per vocabulary accessor the bridge `c.view_spec().v_f(a) == c.f(a)` (T24C-3).',
         '//! A child of conn, so it sees `Connection`\'s fields and bodies; each bridge uses the vocabulary\'s unfold',
         '//! (api_spec/conn_vocab/unfold.rs) and its callees\' bridges.',
         '#![allow(unused_imports)]', 'use vstd::prelude::*;', '', 'use super::*;', 'use crate::api_spec::conn_view::*;',
         'use crate::api_spec::conn_vocab::*;', 'use crate::api_spec::conn_step::*;', '#[cfg(verus_keep_ghost)]',
         'use crate::api_spec::conn_vocab::unfold::*;',
         '#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build',
         'use crate::api_spec::conn_vocab::{%s};' % ', '.join('v_' + n for n in sorted(vdefs) if not vdefs[n][0]),
         '', 'verus! {', '', 'impl Connection {',
         '    /// The connection\'s view (design §9.10): each domain packs its fields, Vec and Ghost fields by their views;',
         '    /// `pend` is not in it (`settled` empties it at every pub call\'s boundary).',
         '    pub open(super) spec fn view_spec(&self) -> SpecConn {', '        SpecConn {']
    doms = {}
    for f, dm in DOMAIN.items():
        doms.setdefault(dm if dm is not None else f, []).append(f)
    for dm, fs in doms.items():
        val = lambda f: VIRTUAL[f] if f in VIRTUAL else 'self.%s%s' % (f, '@' if f in VIEWED else '')
        if dm in STRUCT:
            o.append('            %s: %s { %s },' % (dm, STRUCT[dm], ', '.join('%s: %s' % (f, val(f)) for f in fs)))
        else:
            o.append('            %s: %s,' % (dm, val(fs[0])))
    o += ['            %s: %s,' % (f, e) for f, e in EXTRA_VIEW.items()]
    o += ['        }', '    }', '}', '']
    for n in order:
        method, vparams, dec, body = vdefs[n]
        cname, cmethod, cparams, _, _ = cdefs[n]
        if cmethod != method or len(cparams) != len(vparams):
            sys.exit('sc_conn_view: %s and v_%s differ in shape' % (cname, n))
        qs, va, ca = (['cn: Connection'] if method else []), [], []
        for (pn, ct), (pn2, vt) in zip(cparams, vparams):
            q, a, b = bridge_arg(pn, ct, vt)
            qs.append(q)
            va.append(a)
            ca.append(b)
        lhs = ('cn.view_spec().v_%s(%s)' if method else 'v_%s(%s)') % (n, ', '.join(va))
        rhs = ('cn.%s(%s)' % (n, ', '.join(ca))) if method else '%s%s(%s)' % (paths[n], n, ', '.join(ca))
        # both sides trigger: a relation reads either under its own binders (`forall|k| .. ack_term(k)`)
        trig = '#![trigger %s] #![trigger %s]' % (lhs, rhs)
        stmt = 'forall|%s| %s %s == %s' % (', '.join(qs), trig, lhs, rhs)
        unf = 'lemma_unfold_v_%s(%s)' % (n, ', '.join((['cn.view_spec()'] if method else []) + va))
        o += ['/// `v_%s` is `%s` on the view.' % (n, n)] + spin('lemma_bridge_%s' % n) + [
              'pub(super) proof fn lemma_bridge_%s()' % n, '    ensures', '        %s,' % stmt]
        if dec is not None:
            # a recursive accessor: by induction on its decreasing measure (one today: count_ch over a frame list)
            if n != 'count_ch':
                sys.exit('sc_conn_view: no induction template for the recursive v_%s' % n)
            o += ['{', '    assert forall|s: Seq<Frame>| %s %s == %s by {' % (trig, lhs, rhs),
                  '        lemma_bridge_count_ch_at(s);', '    }', '}', '',
                  '/// `lemma_bridge_count_ch` at one list, by induction on its length.',
                  'pub(super) proof fn lemma_bridge_count_ch_at(s: Seq<Frame>)', '    ensures',
                  '        v_count_ch(frames_view(s)) == super::helpers::count_ch(s),', '    decreases s.len(),', '{',
                  '    lemma_unfold_v_count_ch(frames_view(s));', '    if s.len() > 0 {',
                  '        assert(frames_view(s).drop_last() =~= frames_view(s.drop_last()));',
                  '        lemma_bridge_count_ch_at(s.drop_last());', '    }', '}', '']
            continue
        o.append('{')
        o += ['    lemma_bridge_%s();' % c for c in callees(body, set(vdefs), n)]
        o.append('    assert forall|%s| %s %s == %s by {' % (', '.join(qs), trig, lhs, rhs))
        if n in OPAQUE:
            # an opaque accessor (a caller's rlimit, QT2-R7): its conn body is revealed only here
            o.append('        reveal(%s);' % (('Connection::%s' if method else paths[n] + '%s') % n))
        o.append('        %s;' % unf)
        # a value holding closures (`rx_rec_req`): each closure field equal by extensionality
        for f in re.findall(r'(\w+): \|\w+: [^|]+\|', '\n'.join(body) if isinstance(body, list) else body):
            o.append('        assert(%s.%s =~= %s.%s);' % (lhs, f, rhs, f))
        o += ['    }', '}', '']
    o += list(steps)
    o.append('} // verus!')
    return '\n'.join(o) + '\n'


# Per op, its relation from today's ensures (the adequacy of the bridge): `Connection::<op>_ensures` and the op's frame
# give `conn_step_<op>` over the views. The step relation is that ensures with `v_` names (less `wf`, `settled` and the
# cost), so the proof is the bridges of the names it reads. `ConnApi`'s fill calls it after each op.
STEP_ARG = {
    '&PlainPacket': '%s@', 'Vec<PlainPacket>': 'crate::protect::plains_view(%s@)',
    'Option<(u64, PlainPacket)>': 'crate::protect::error_view(%s)', '&TransportParams': '*%s',
    '&[u8; RAND_LEN]': '%s@', '&[u8; 16]': '%s@', '&[u8]': '%s@', 'CapVec<u8>': '%s@', 'Vec<StreamEvent>': '%s@',
    'Vec<CidUpdate>': '%s@', 'Option<OutDatagram>': 'match %s { Some(d) => Some(d@), None => None }',
    'Option<Connection>': 'match %s { Some(c) => Some(c.view_spec()), None => None }',
}


# The lemmas that get a Z3 process of their own: the dear ones (docs/design/gatespeed.md). A process per lemma writes and reads
# the whole context again, which for these hundreds of one-line lemmas was nearly all of their modules' time.
SPIN = {'lemma_bridge_dgram_in', 'lemma_bridge_transmit_ok', 'lemma_step_pass', 'lemma_step_poll_transmit'}


def spin(name):
    return ['#[verifier::spinoff_prover]'] if name in SPIN else []


def step_lemmas(d, step_text, frames, names):
    sdefs = defs_of(step_text.split('\n'))
    o = []
    for n in sorted(x for x in d if x.endswith('_ensures')):
        op = n[:-len('_ensures')]
        _, _, cps, _, _ = sig_parts(d[n][1])
        step = STEP_NAME.get(op, op)
        _, _, vps, _, sbody = sig_parts(sdefs['conn_step_' + step][1])
        cps_kept = [p for p in cps if p[1] != 'Ghost<nat>']
        mine, theirs = [p for p, _ in vps], []
        if op in SPLIT:
            _, _, ops, _, obody = sig_parts(sdefs[SPLIT[op][0]][1])
            theirs, sbody = [p for p, _ in ops], sbody + obody
            both = dict(vps + ops)
            vps = [(p, both[p]) for p, _ in cps_kept if p in both]
        if len(cps_kept) != len(vps):
            sys.exit('sc_conn_view: %s and conn_step_%s differ in arity' % (n, op))
        args = []
        for (pn, ct), (_, vt) in zip(cps_kept, vps):
            if ct == 'Connection' and vt == 'SpecConn':
                args.append('%s.view_spec()' % pn)
            elif ct == vt:
                args.append(pn)
            elif ct in STEP_ARG:
                args.append(STEP_ARG[ct] % pn)
            else:
                sys.exit('sc_conn_view: no view for %s: %s (relation %s)' % (pn, ct, vt))
        req = ['        Connection::%s(%s),' % (n, ', '.join(p for p, _ in cps))]
        if op in frames:
            req.append('        frame_%s(old.view_spec(), new.view_spec()),' % op)
        sub = {vn: a for (vn, _), a in zip(vps, args)}
        for c in STREAMS_STEP.get(op, []) + REC_STEP.get(op, []) + ENDED_STEP.get(op, []) + PATHS_STEP.get(op, []) + HS_STEP.get(op, []) + \
                CLOSE_STEP.get(op, []) + CIDS_STEP.get(op, []) + REDRAW_STEP.get(op, []):
            req.append('        %s,' % re.sub(r'\b(%s)\b' % '|'.join(map(re.escape, sub)), lambda m: sub[m.group(1)], c))
        # the lemma's parameters: the ghost cost last
        lps = cps_kept + [p for p in cps if p[1] == 'Ghost<nat>']
        o += ['/// `%s`\'s ensures over the views is `conn_step_%s`.' % (n, step)] + spin('lemma_step_%s' % step) + [
              'pub(super) proof fn lemma_step_%s(%s)' % (step, ', '.join('%s: %s' % p for p in lps)), '    requires'] + req + \
             ['    ensures'] + \
             ['        conn_step_%s(%s),' % (step, ', '.join(a for a, (vn, _) in zip(args, vps) if not theirs or vn in mine))] + \
             (['        %s(%s),' % (SPLIT[op][0], ', '.join(a for a, (vn, _) in zip(args, vps) if vn in theirs))] if theirs else []) + ['{']
        o += ['    lemma_bridge_%s();' % c for c in callees(sbody, names, None)]
        o += ['}', '']
    return o


def vocab_defs(text):
    """The vocabulary's defs (name less `v_`): (method, params, decreases, body)."""
    out = {}
    lines = text.split('\n')
    for n, (method, tx, _) in defs_of(lines).items():
        if not n.startswith('v_'):
            continue
        for l in tx:
            a_ = l.strip()
            if a_ == '#[verifier::opaque]':
                OPAQUE.add(n[2:])
            elif a_.startswith('#[verifier') or a_.startswith('#![verifier'):
                # an attribute the unfold and bridge lemmas do not model: refuse it rather than emit unprovable lemmas
                # (docs/rca/2026-12-07-conn-view-opaque.md)
                sys.exit('sc_conn_view: %s carries %s, which the generated lemmas do not model' % (n, a_))
        name, m, params, dec, body = sig_parts(tx)
        out[n[2:]] = (m, params, dec, body)
    return out


# SAT-OPEN (ruling SATO-R3): the requires that exclude an Open connection. A method with one is witnessed only by
# `conn_sat` (its Closing view); every other method's relations need a witness from an Open view too.
EXCLUDES_OPEN = ('!(old(self).view().v_phase_spec() is Open)', 'conn_droppable(self.view())')


def spec_body(text, name):
    """The text of spec fn `name` in `text`, up to its closing brace at column 0."""
    i = text.find('pub open spec fn %s(' % name)
    if i < 0:
        sys.exit('sc_conn_view: api/conn.rs has no `pub open spec fn %s`' % name)
    return text[i:text.index('\n}\n', i)]


def sat_cover(outdir):
    """Every relation `ConnApi`'s methods name (`conn_step_<op>`, `next_timeout_ok`, `conn_droppable`) is witnessed by
    `conn_sat` (a Closing view) and, unless the method's requires excludes Open, by the `conn_sat_open*` family (an
    Open view), so no Open-state clause holds only vacuously in `sat` (docs/rca/2026-12-07-sat-open-vacuous.md)."""
    p = os.path.join(outdir, '..', 'api', 'conn.rs')
    try:
        t = open(p).read()
    except OSError as e:
        sys.exit('sc_conn_view: cannot read %s for the sat coverage check: %s' % (p, e))
    code = re.sub(r'//[^\n]*', '', t)
    i = code.index('pub trait ConnApi')
    trait = code[i:code.index('\n}\n', i)]
    closing = spec_body(code, 'conn_sat')
    opens = [m.group(1) for m in re.finditer(r'pub open spec fn (conn_sat_open\w*)\(', code)]
    if 'conn_sat_open' not in opens:
        sys.exit('sc_conn_view: api/conn.rs has no `conn_sat_open` (the Open witness)')
    open_text = '\n'.join(spec_body(code, n) for n in opens)
    bad = []
    for m in re.finditer(r'\n    fn (\w+)\((.*?)(?=\n    fn |\Z)', trait, re.S):
        name, body = m.group(1), m.group(2)
        req = body.split('ensures')[0]
        rels = sorted(set(re.findall(r'\b(conn_step_\w+|next_timeout_ok|conn_droppable)\(', body)))
        for r in rels:
            if not re.search(r'\b%s\(' % r, closing):
                bad.append('%s: %s has no witness in conn_sat' % (name, r))
            if not any(x in req for x in EXCLUDES_OPEN) and not re.search(r'\b%s\(' % r, open_text):
                bad.append('%s: %s has no Open-state witness in %s' % (name, r, '/'.join(opens)))
    if bad:
        sys.exit('sc_conn_view: ConnApi relations without a sat witness:\n  ' + '\n  '.join(bad))


def main():
    check = '--check' in sys.argv
    a = [x for x in sys.argv[1:] if x != '--check']
    src, outdir = a
    lines = read_src(src).split('\n')
    st = '\n'.join(lines)
    i = st.index('pub struct Connection {')
    FIELDS_ALL.update(re.findall(r'^    (\w+):', st[i:st.index('\n}', i)], re.M))
    d = defs_of(lines)
    closure_all = closure(d)
    if TWICE & closure_all:
        sys.exit('sc_conn_view: more than one spec fn named %s in %s: a call by name cannot say which to transcribe' % (', '.join(sorted(TWICE & closure_all)), src))
    keep = sorted(n for n in closure_all if not n.endswith('_ensures'))
    methods, frees = [], []
    for n in keep:
        method, text, pub = d[n]
        if not method and pub and not re.search(r'\bConnection\b', '\n'.join(text)):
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
                        and not n.endswith('_ensures') and n in closure_all and n not in QUALIFIED)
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
    o += ['', '/// Findings against the relations over the closed bodies above (`shell::critic` holds the server\'s).',
          '#[cfg(verus_keep_ghost)]', 'pub mod critic;']
    o += ['', '/// `ConnApi`\'s satisfiability lemmas (api/conn.rs `sat_ConnApi`), which read the closed bodies above.',
          '#[cfg(verus_keep_ghost)]', 'pub mod sat;',
          '', '/// The composition lemmas over the closed bodies above (transitivity, `keeps_later` opened; Task 23).',
          '#[cfg(verus_keep_ghost)]', 'pub mod trans;',
          '', '/// Each closed accessor above equals its body (the vocabulary\'s half of the bridge; tools/sc_conn_view.py).',
          '#[cfg(verus_keep_ghost)]', 'pub mod unfold;']
    vtext = vrename('\n'.join(o) + '\n', NAMES[0], NAMES[1], ['self', 'o', 'c', 'old', 'new'])
    ok = emit(os.path.join(outdir, 'conn_vocab.rs'), vtext, check, rename=False)
    vdefs = vocab_defs(vtext)
    cdefs = {n: sig_parts(d[n][1]) for n in vdefs}
    ok = emit(os.path.join(outdir, 'conn_vocab', 'unfold.rs'), unfold_file(vdefs), check, rename=False) and ok

    # the step relations and their frames
    fns = exec_fns(lines)
    ops = sorted(n[:-len('_ensures')] for n in d if n.endswith('_ensures'))
    for op in list(STREAMS_STEP) + list(REC_STEP) + list(ENDED_STEP) + list(PATHS_STEP) + list(HS_STEP) + list(CLOSE_STEP) + list(CIDS_STEP) + \
            list(FRAME_WRITES):
        if op not in ops:
            sys.exit('sc_conn_view: STREAMS_STEP names %s, which has no Connection::%s_ensures' % (op, op))
    # `accept` builds a connection: no old view to frame against.
    def write_set(op):
        if op in FRAME_WRITES:
            return FRAME_WRITES[op]
        w = writes(fns, op + '_b' if op + '_b' in fns else op, set())
        # VIRTUAL: a body that writes `rs` may move its stores' packet numbers.
        return w | set(VIRTUAL) if 'rs' in w else w
    frames = {op: frame_of(op, write_set(op)) for op in ops
              if (op in FRAME_WRITES or op in fns or op + '_b' in fns) and op != 'accept'}
    free_names = sorted(re.search(r'spec fn (\w+)', '\n'.join(b)).group(1) for b in frees)
    o = header(lines, "`ConnApi`'s step relations: `Connection::<op>_ensures` over `SpecConn`, with\n"
               "//! each op's frame (design §9.10).", free_names, [n for n in conn_names if n not in free_names])
    for op in ops:
        if op in frames:
            o.append(frames[op])
        o.append(step_of(op + '_ensures', d[op + '_ensures'][1], frames))
    o.append('} // verus!')
    stext = vrename('\n'.join(o) + '\n', NAMES[0], NAMES[1], ['self', 'o', 'c', 'old', 'new'])
    ok = emit(os.path.join(outdir, 'conn_step.rs'), stext, check, rename=False) and ok
    if os.path.isdir(src):
        steps = step_lemmas(d, stext, frames, set(vdefs))
        ok = emit(os.path.join(src, 'bridge.rs'), bridge_file(vdefs, cdefs, conn_paths(src), steps), check,
                  rename=False) and ok
    sat_cover(outdir)
    if not ok:
        sys.exit(1)
    print('sc_conn_view: %s %d methods, %d free fns, %d relations' % ('ok' if check else 'wrote', len(methods),
                                                                       len(frees), len(ops)))


if __name__ == '__main__':
    main()
