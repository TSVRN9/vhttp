//! A3 of the server's own lives (`master::replies_owed`): each `Reply` act writes the response owed to the bytes the acts before it
//! read, and every STREAM frame a life sent is a piece of what its stream holds. HTTP/3 of an open connection was handed the bytes
//! its life read (`h3s_heard`), and answered what those are owed (`theorem::answers_ok`); a connection that is not open sends only
//! CONNECTION_CLOSE.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::h3_run::acts_before;
use crate::h3_run::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::recs::all_close;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::wrote::packets_from;
use crate::wrote::*;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::streams::chunks_in;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::qsg::got::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::last_dgram;

#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;

verus! {

// =====================================================================================================================
// What the acts say is owed
// =====================================================================================================================

/// Acts `b` are `a`, then others that hand HTTP/3 nothing: no packet, no read.
pub open spec fn calm_on(a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& a.len() <= b.len()
    &&& a =~= b.take(a.len() as int)
    &&& forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Opened) && !(b[i] is Read)
}

pub proof fn lemma_same_bytes(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, id: u64)
    ensures
        read_bytes(h2, a, id) == read_bytes(h, a, id),
{
    lemma_bare_frames(h, a);
    lemma_bare_frames(h2, a);
    lemma_raw_frames(h, h2, a);
    lemma_bare_chunks(frames_in(h, a), id);
    lemma_bare_chunks(frames_in(h2, a), id);
}

/// The bytes read of a stream are the same after them, and in any history.
pub proof fn lemma_calm_bytes(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        calm_on(a, b),
    ensures
        read_bytes(h2, b, id) == read_bytes(h, a, id),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(b =~= a);
        lemma_same_bytes(h, h2, a, id);
    } else {
        let c = b.drop_last();
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|i: int| a.len() <= i < c.len() implies !(#[trigger] c[i] is Opened) && !(c[i] is Read) by {
            assert(c[i] == b[i]);
        }
        lemma_calm_bytes(h, h2, a, c, id);
        assert(!(b[b.len() - 1] is Opened) && !(b[b.len() - 1] is Read));
        assert(frames_in(h2, b) =~= frames_in(h2, c));
    }
}

/// Act `i` of life `l`: a `Reply` writes what is owed, and what is sent on a request stream was answered.
pub open spec fn owed_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int) -> bool {
    match l.acts[i] {
        Act::Reply { id } => holds_owed(h, cfg, l, l.acts.take(i), id) && unspoilt(h, l.acts.take(i), id),
        Act::Sent { ps, .. } => forall|x: int, y: int|
            0 <= x < ps.len() && 0 <= y < ps[x].frames.len() ==> owed_frame(h, cfg, l, l.acts.take(i), #[trigger] ps[x].frames[y]),
        _ => true,
    }
}

pub open spec fn owed_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f: SpecFrame) -> bool {
    f matches SpecFrame::Stream { stream_id, .. } ==> stream_id % 4 == 0 ==> was_replied(a, stream_id) && holds_owed(h, cfg, l, a, stream_id)
}

#[verifier::opaque]
pub open spec fn owed_all(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] owed_act(h, cfg, l, i)
}

/// `m` goes on from `l`: more acts, and the responses written stay.
pub open spec fn holds_on(l: Life, m: Life) -> bool {
    &&& l.acts.is_prefix_of(m.acts)
    &&& forall|id: u64| id % 4 == 0 && #[trigger] l.out.contains_key(id) ==> m.out.contains_key(id) && m.out[id] == l.out[id]
    &&& l.out.contains_key(3) ==> m.out.contains_key(3) && l.out[3].len() <= m.out[3].len()
}

/// `unspoilt` is of the acts alone, whatever the history.
pub proof fn lemma_unspoilt_hist(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, id: u64)
    ensures
        unspoilt(h2, a, id) == unspoilt(h, a, id),
{
    reveal(unspoilt);
    lemma_same_bytes(h, h2, a, id);
    reveal(stream_error);
}

/// A datagram sent stays answered where the responses written stay.
#[verifier::spinoff_prover]
proof fn lemma_frames_keep(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        holds_on(l, m),
        forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() ==> owed_frame(h, cfg, l, a, #[trigger] ps[x].frames[y]),
    ensures
        forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() ==> owed_frame(h2, cfg, m, a, #[trigger] ps[x].frames[y]),
{
    hide(read_bytes);
    assert forall|id: u64| #[trigger] read_bytes(h2, a, id) == read_bytes(h, a, id) by {
        lemma_same_bytes(h, h2, a, id);
    }
    assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() implies owed_frame(
        h2, cfg, m, a, #[trigger] ps[x].frames[y]) by {
        assert(owed_frame(h, cfg, l, a, ps[x].frames[y]));
    }
}

/// The acts there were stay as they should be.
#[verifier::spinoff_prover]
proof fn lemma_owed_keeps(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int)
    requires
        owed_all(h, cfg, l),
        holds_on(l, m),
        0 <= i < l.acts.len(),
    ensures
        owed_act(h2, cfg, m, i),
{
    hide(read_bytes);
    reveal(owed_all);
    assert(owed_act(h, cfg, l, i));
    let a = l.acts.take(i);
    assert(m.acts.take(i) =~= a && m.acts[i] == l.acts[i]) by {
        assert(l.acts =~= m.acts.take(l.acts.len() as int));
    }
    if let Act::Reply { id } = l.acts[i] {
        lemma_same_bytes(h, h2, a, id);
        lemma_unspoilt_hist(h, h2, a, id);
    }
    if let Act::Sent { ps, .. } = l.acts[i] {
        lemma_frames_keep(h, h2, cfg, l, m, a, ps);
    }
}

// =====================================================================================================================
// An open connection
// =====================================================================================================================

/// HTTP/3 of the open connection `q` heard on the client's stream `id` the bytes its life read there.
pub proof fn lemma_open_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        slot_told(h, cfg, l, q),
        h3_at(l.acts, q),
        held(q),
        streams_took_log(q.h3s.conn, q.log),
        q.h3s.conn.v_phase_spec() is Open,
        id % 2 == 0,
    ensures
        q.h3s.v_heard(id) == read_bytes(h, l.acts, id),
{
    let fs = got_frames(q.log, 0);
    lemma_told_frames(h, cfg.chains, l, q.log);
    lemma_bare_chunks(frames_in(h, l.acts), id);
    assert(says_of(l.acts, q, id)) by { reveal(h3_at) }
    reveal(held);
    lemma_log_read(q, id);
    let m = rfc_received(chunks_in(fs, id));
    let n = h3s_read(q.h3s, id).0;
    assert(rfc_prefix(m, rfc_contiguous(m)).take(n as int) =~= rfc_prefix(m, n));
}

/// What the open connection `q` wrote on request stream `id` is what the bytes its life read there are owed.
pub proof fn lemma_open_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        slot_told(h, cfg, l, q),
        h3_at(l.acts, q),
        held(q),
        streams_took_log(q.h3s.conn, q.log),
        conn_replied(cfg, q.h3s),
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        out_of(q).contains_key(id),
    ensures
        was_replied(l.acts, id),
        owed_reply(h, cfg, l.acts, id) matches Some(r) && h3::conn::spec_responses::response_wire(out_of(q)[id], r),
{
    lemma_open_heard(h, cfg, l, q, id);
    assert(says_of(l.acts, q, id)) by { reveal(h3_at) }
    lemma_out_of(q);
    assert(q.h3s.v_emitted(id) == (q.h3s.emitted)(id));
    assert(replied(cfg, q.h3s.v_heard(id), q.h3s.v_emitted(id))) by { reveal(conn_replied) }
}

/// What is known at a view of the connection `q` and of its life `l`.
#[verifier::opaque]
pub open spec fn known(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer) -> bool {
    &&& slot_told(h, cfg, l, q)
    &&& h3_at(l.acts, q)
    &&& held(q)
    &&& streams_took_log(q.h3s.conn, q.log)
    &&& conn_replied(cfg, q.h3s)
    &&& l.out == out_of(q)
    &&& said_all(l)
    &&& sents(l.acts) == sent_log(q)
}

/// The answers of a unit come last.
proof fn lemma_replies_last(p0: Option<SpecQuicServer>, q: SpecQuicServer, b: Seq<Act>, i: int, at: Option<(int, Seq<u8>)>)
    requires
        b.len() <= i < (b + said_acts(p0, q, b, at)).len(),
        (b + said_acts(p0, q, b, at))[i] is Reply,
    ensures
        q.h3s.conn.v_phase_spec() is Open,
        calm_on((b + said_acts(p0, q, b, at)).take(i), b + said_acts(p0, q, b, at)),
{
    if !(q.h3s.conn.v_phase_spec() is Open) {
        lemma_reads_kind(read_last(p0, q), b, all_ids());
        assert((b + said_acts(p0, q, b, at))[i] == said_acts(p0, q, b, at)[i - b.len()]);
        return;
    }
    let (r, p) = (reads_to(read_now(q), b, all_ids()), replies_to(q, b, all_ids()));
    let c = b + said_acts(p0, q, b, at);
    lemma_reads_kind(read_now(q), b, all_ids());
    lemma_replies_kind(q, b, all_ids());
    assert(said_acts(p0, q, b, at) == r + p);
    if i < b.len() + r.len() {
        assert(c[i] == r[i - b.len()]);
    }
    assert forall|k: int| i <= k < c.len() implies !(#[trigger] c[k] is Opened) && !(c[k] is Read) by {
        assert(c[k] == p[k - b.len() - r.len()]);
    }
}

/// Acts that hand HTTP/3 nothing leave what it read.
proof fn lemma_calm_read(a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        calm_on(a, b),
    ensures
        h3_read(b, id) == h3_read(a, id),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(b =~= a);
    } else {
        let c = b.drop_last();
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|i: int| a.len() <= i < c.len() implies !(#[trigger] c[i] is Opened) && !(c[i] is Read) by {
            assert(c[i] == b[i]);
        }
        lemma_calm_read(a, c, id);
        assert(!(b[b.len() - 1] is Read));
    }
}

/// A response first written, to a request that may have one (`answers_whole`), was written on bytes that allow it.
proof fn lemma_reply_unspoilt(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, a: Seq<Act>, em0: spec_fn(u64) -> Seq<u8>, id: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        calm_on(a, l.acts),
        id % 4 == 0,
        out_of(q).contains_key(id),
        (em0)(id).len() == 0,
        quictls::talked::answers_whole(em0, q.h3s),
    ensures
        unspoilt(h, a, id),
{
    reveal(unspoilt);
    reveal(known);
    lemma_out_of(q);
    assert((q.h3s.emitted)(id).len() > 0);
    assert(quictls::talked::whole_request(q.h3s, id)) by { reveal(quictls::talked::answers_whole) }
    lemma_open_heard(h, cfg, l, q, id);
    lemma_calm_bytes(h, h, a, l.acts, id);
    lemma_calm_read(a, l.acts, id);
    assert(says_of(l.acts, q, id)) by { reveal(h3_at) }
    assert(read_bytes(h, a, id) == q.h3s.v_heard(id));
    reveal(stream_error);
}

/// A `Reply` of the unit just done.
proof fn lemma_reply_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, p0: Option<SpecQuicServer>, q: SpecQuicServer, i: int, at: Option<(int, Seq<u8>)>,
    em0: spec_fn(u64) -> Seq<u8>)
    requires
        quictls::talked::answers_whole(em0, q.h3s),
        // what was not answered before had nothing written on it
        q.h3s.conn.v_phase_spec() is Open ==> forall|id: u64| id % 4 == 0 && !#[trigger] was_replied(b, id) ==> (em0)(id).len() == 0,
        known(h, cfg, l, q),
        l.acts == b + said_acts(p0, q, b, at),
        b.len() <= i < l.acts.len(),
        l.acts[i] is Reply,
    ensures
        owed_act(h, cfg, l, i),
{
    let id = l.acts[i]->Reply_id;
    reveal(known);
    lemma_replies_last(p0, q, b, i, at);
    let (r, p) = (reads_to(read_now(q), b, all_ids()), replies_to(q, b, all_ids()));
    lemma_reads_kind(read_now(q), b, all_ids());
    let k = i - b.len() - r.len();
    assert(p[k] == l.acts[i]) by {
        if i < b.len() + r.len() {
            assert(l.acts[i] == r[i - b.len()]);
        }
    }
    lemma_replies_wrote(q, b, all_ids(), k);
    lemma_open_owed(h, cfg, l, q, id);
    lemma_calm_bytes(h, h, l.acts.take(i), l.acts, id);
    assert(!was_replied(b, id));
    lemma_reply_unspoilt(h, cfg, l, q, l.acts.take(i), em0, id);
}

/// An answer is of a request stream that something was written on.
proof fn lemma_replies_wrote(q: SpecQuicServer, a: Seq<Act>, x: int, k: int)
    requires
        0 <= k < replies_to(q, a, x).len(),
        replies_to(q, a, x)[k] is Reply,
    ensures
        replies_to(q, a, x)[k]->Reply_id % 4 == 0,
        out_of(q).contains_key(replies_to(q, a, x)[k]->Reply_id),
        !was_replied(a, replies_to(q, a, x)[k]->Reply_id),
    decreases x,
{
    let r = replies_to(q, a, x - 1);
    if k < r.len() {
        assert(replies_to(q, a, x)[k] == r[k]);
        lemma_replies_wrote(q, a, x - 1, k);
    }
}

// =====================================================================================================================
// What is sent
// =====================================================================================================================

/// The transmits of a connection that was not open: every datagram they add to the log is a close.
proof fn lemma_shut_chain(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int, m: int)
    requires
        0 <= i <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
        !(chain[0].h3s.conn.v_phase_spec() is Open),
    ensures
        !(chain[i].h3s.conn.v_phase_spec() is Open),
        sent_log(chain[0]).len() <= m < sent_log(chain[i]).len() ==> all_close(sent_log(chain[i])[m]),
    decreases i,
{
    if i > 0 {
        lemma_shut_chain(h, n0, s0, now, paths, chain, k, i - 1, m);
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        let (p, q) = (chain[i - 1], chain[i]);
        quictls::qsg::sends::lemma_sent_transmit(p, now, q, Some(paths[i - 1]), ev_data(h[n0 + i - 1]));
        quictls::qsg::recs::lemma_rec_transmit(p, now, q, Some(paths[i - 1]), ev_data(h[n0 + i - 1]));
        let x = q.h3s.conn.v_out_log();
        assert(x == p.h3s.conn.v_out_log().push(last_dgram(q)));
        if sent_log(chain[0]).len() <= m < x.len() {
            if m < x.len() - 1 {
                assert(sent_log(q)[m] == sent_log(p)[m]);
            } else {
                assert(sent_log(q)[m] == last_dgram(q).packets);
                assert forall|a: int, b: int| 0 <= a < last_dgram(q).packets.len() && 0 <= b < last_dgram(q).packets[a].frames.len() implies
                    #[trigger] last_dgram(q).packets[a].frames[b] is ConnectionClose by {}
            }
        }
    }
}

/// So a transmit unit on such a connection sends closes alone.
pub proof fn lemma_shut_sends(old: SpecServer, c: ConnId, now: u64, new: SpecServer, m: int)
    requires
        sent_ok(old, c, now, new),
        !(old.slots[c].q.h3s.conn.v_phase_spec() is Open),
        sent_log(old.slots[c].q).len() <= m < sent_log(new.slots[c].q).len(),
    ensures
        all_close(sent_log(new.slots[c].q)[m]),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_shut_chain(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k, k, m);
    if chain[k + 1] != chain[k] {
        quictls::qsg::sends::lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        assert(sent_log(chain[k + 1]) =~= sent_log(chain[k]));
    }
}

/// A datagram of the transmit unit on slot `c`, whose life had done `a`: `m` is that life after it, and act `i` the datagram.
#[verifier::spinoff_prover]
proof fn lemma_sent_owed(old: SpecServer, c: ConnId, now: u64, new: SpecServer, l: Life, m: Life, i: int, x: int)
    requires
        sent_ok(old, c, now, new),
        known(old.hist, old.cfg, l, old.slots[c].q),
        known(new.hist, new.cfg, m, new.slots[c].q),
        calm_on(l.acts, m.acts),
        l.acts.len() <= i < m.acts.len(),
        m.acts[i] is Sent,
        sent_log(old.slots[c].q).len() <= x < sent_log(new.slots[c].q).len(),
        m.acts[i]->Sent_ps == sent_log(new.slots[c].q)[x],
    ensures
        owed_act(new.hist, old.cfg, m, i),
{
    let (p, q, ps, a) = (old.slots[c].q, new.slots[c].q, m.acts[i]->Sent_ps, m.acts.take(i));
    reveal(known);
    crate::reads::lemma_sent_took(old, c, now, new);
    lemma_out_same(p, q);
    assert(packets_from(m.out, ps));
    assert(calm_on(l.acts, a)) by {
        assert(a.take(l.acts.len() as int) =~= m.acts.take(l.acts.len() as int));
        assert forall|k: int| l.acts.len() <= k < a.len() implies !(#[trigger] a[k] is Opened) && !(a[k] is Read) by {
            assert(a[k] == m.acts[k]);
        }
    }
    assert forall|u: int, v: int| 0 <= u < ps.len() && 0 <= v < ps[u].frames.len() implies owed_frame(
        new.hist, old.cfg, m, a, #[trigger] ps[u].frames[v]) by {
        let f = ps[u].frames[v];
        assert(frame_from(m.out, f));
        if let SpecFrame::Stream { stream_id, .. } = f {
            if stream_id % 4 == 0 {
                if !(p.h3s.conn.v_phase_spec() is Open) {
                    lemma_shut_sends(old, c, now, new, x);
                    assert(false);
                }
                lemma_open_owed(old.hist, old.cfg, l, p, stream_id);
                lemma_calm_bytes(old.hist, new.hist, l.acts, a, stream_id);
                let k = choose|k: int| 0 <= k < l.acts.len() && #[trigger] l.acts[k] == (Act::Reply { id: stream_id });
                assert(a[k] == l.acts[k]) by {
                    assert(m.acts.take(l.acts.len() as int)[k] == m.acts[k]);
                }
            }
        }
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The lives at a view, and what was owed.
#[verifier::opaque]
pub open spec fn owed_told(s: SpecServer, w: World) -> bool {
    forall|j: int| 0 <= j < w.ls.len() ==> owed_all(s.hist, s.cfg, #[trigger] w.ls[j])
}

/// What is known of slot `c` at view `k` and of its life, for `lemma_open_owed`.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        ({
            let (s, w) = (run[k], led_of(run, units, k).0);
            let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
            &&& w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len()
            &&& known(s.hist, s.cfg, l, q)
        }),
{
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_h3_upto(h, cfg, run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(world_ok(s, w) && heard_ok(s, w) && logs_ok(s, w) && wrote(s, w)) by {
        reveal(led_at);
        reveal(sends_told);
    }
    lemma_who_in(s, w, c);
    assert(slots_held(s)) by { reveal(requests_ok) }
    crate::reads::lemma_held_at(s, c);
    reveal(held);
    assert(slots_answered(s)) by { reveal(answers_ok) }
    reveal(heard_ok);
    reveal(h3_told);
    lemma_logged_at(s, c);
    reveal(known);
}

/// `known` of slot `c`, whose life is one of `w`'s.
pub open spec fn known_at(s: SpecServer, w: World, c: ConnId) -> bool {
    w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len() && known(s.hist, s.cfg, w.ls[w.who[c]], s.slots[c].q)
}

#[verifier::opaque]
pub open spec fn all_known(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> known_at(s, w, c)
}

pub proof fn lemma_known_at(s: SpecServer, w: World, c: ConnId)
    requires
        all_known(s, w),
        s.slots.contains_key(c),
    ensures
        known_at(s, w, c),
{
    reveal(all_known);
}

/// `g` are the lives `w2` with what their connections wrote filled in.
#[verifier::opaque]
pub open spec fn filled_from(w2: World, g: World) -> bool {
    &&& g.who == w2.who && g.ls.len() == w2.ls.len()
    &&& forall|j: int| 0 <= j < g.ls.len() ==> (#[trigger] g.ls[j]).acts == w2.ls[j].acts && (!led(w2, j) ==> g.ls[j].out == w2.ls[j].out)
}

/// The datagrams of a unit, and the lives that sent them.
#[verifier::opaque]
pub open spec fn sends_on(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World) -> bool {
    &&& sends_new(old, new, w, g)
    &&& u is Transmit || logs_same(old, new)
}

/// One step of a run: the lives `w` before and `g` after it.
#[verifier::opaque]
pub open spec fn step_known(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World) -> bool {
    &&& stepped(old, u, new)
    &&& conns_on(old, u, new)
    &&& worlds_on(old, u, new, w, acts_next(old, u, new, w))
    &&& h3_told(old, w)
    &&& all_known(old, w)
    &&& all_known(new, g)
    &&& filled_from(acts_next(old, u, new, w), g)
    &&& sends_on(old, u, new, w, g)
}

proof fn lemma_all_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_known(run[k], led_of(run, units, k).0),
{
    reveal(all_known);
    assert forall|c: ConnId| #[trigger] run[k].slots.contains_key(c) implies known_at(run[k], led_of(run, units, k).0, c) by {
        lemma_slot_known(h, cfg, run, units, k, c);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_step_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        step_known(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0),
        grows(led_of(run, units, i).0.ls, led_of(run, units, i + 1).0.ls),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, i);
    lemma_step_facts(h, cfg, run, units, i);
    lemma_h3_upto(h, cfg, run, units, i);
    lemma_all_known(h, cfg, run, units, i);
    lemma_all_known(h, cfg, run, units, i + 1);
    assert(filled_from(acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0), led_of(run, units, i + 1).0)) by {
        reveal(led_next);
        reveal(filled_from);
    }
    reveal(sends_on);
    reveal(step_known);
}

/// Life `j` over a unit: the acts there were, and the responses written.
pub proof fn lemma_life_on(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int)
    requires
        step_known(old, u, new, w, g),
        0 <= j < w.ls.len(),
        j < g.ls.len(),
        life_grows(w.ls[j], g.ls[j]),
    ensures
        holds_on(w.ls[j], g.ls[j]),
{
    reveal(step_known);
    let w2 = acts_next(old, u, new, w);
    lemma_world_facts(old, u, new, w, w2);
    reveal(filled_from);
    if led(w2, j) {
        let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
        lemma_who_on(w, w2, c);
        lemma_who_in(old, w, c);
        lemma_who_in(new, w2, c);
        lemma_known_at(old, w, c);
        lemma_known_at(new, g, c);
        lemma_conns_at(old, u, new, c);
        lemma_kept_out(old.slots[c].q, new.slots[c].q);
        reveal(known);
    }
}

pub proof fn lemma_world_facts(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        worlds_on(old, u, new, w, w2),
    ensures
        world_ok(old, w),
        world_ok(new, w2),
        carried(w, w2),
{
    reveal(worlds_on);
}

proof fn lemma_kept_out(p: SpecQuicServer, q: SpecQuicServer)
    requires
        went_on(p, q),
    ensures
        forall|id: u64| id % 4 == 0 && #[trigger] out_of(p).contains_key(id) ==> out_of(q).contains_key(id) && out_of(q)[id] == out_of(p)[id],
        out_of(p).contains_key(3) ==> out_of(q).contains_key(3) && out_of(p)[3].len() <= out_of(q)[3].len(),
{
    reveal(went_on);
    lemma_out_grows(p, q);
}

/// An act that a unit added to life `j`, a `Reply`.
#[verifier::spinoff_prover]
proof fn lemma_new_reply(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int, n: int)
    requires
        step_known(old, u, new, w, g),
        0 <= j < g.ls.len(),
        acts_before(w, j).len() <= n < g.ls[j].acts.len(),
        g.ls[j].acts[n] is Reply,
    ensures
        owed_act(new.hist, new.cfg, g.ls[j], n),
{
    reveal(step_known);
    let w2 = acts_next(old, u, new, w);
    lemma_world_facts(old, u, new, w, w2);
    lemma_before_well(old, w, j);
    reveal(filled_from);
    let b = lemma_life_moved(old, u, new, w, w2, j);
    lemma_life_said(old, u, new, w, w2, j);
    if n < b.len() {
        assert(!is_said(b[n]));
        assert(g.ls[j].acts[n] == b[n]);
    }
    let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
    lemma_who_in(new, w2, c);
    lemma_known_at(new, g, c);
    let q = new.slots[c].q;
    lemma_conns_at(old, u, new, c);
    lemma_who_in(old, w, c);
    lemma_who_on(w, w2, c);
    let em0 = if old.slots.contains_key(c) { old.slots[c].q.h3s.emitted } else { quictls::talked::silent() };
    if old.slots.contains_key(c) {
        let p = old.slots[c].q;
        assert(went_on(p, q));
        assert(took_logged(p, q)) by { reveal(went_on) }
        lemma_open_before(p, q);
        assert(quictls::talked::answers_whole(em0, q.h3s)) by { reveal(went_on) }
        if q.h3s.conn.v_phase_spec() is Open {
            lemma_known_at(old, w, c);
            assert forall|id: u64| id % 4 == 0 && !#[trigger] was_replied(b, id) implies (em0)(id).len() == 0 by {
                assert(acts_before(w, j) == w.ls[j].acts);
                lemma_unsaid_read(acts_before(w, j), b, id);
                assert(h3_at(w.ls[j].acts, p)) by { reveal(known) }
                assert(says_of(w.ls[j].acts, p, id)) by { reveal(h3_at) }
                lemma_out_of(p);
            }
        }
    } else {
        assert forall|id: u64| #[trigger] (em0)(id).len() == 0 by {
            reveal(quictls::talked::silent);
        }
    }
    lemma_reply_owed(new.hist, new.cfg, g.ls[j], b, conn_in(old, c), q, n, taken_up(old, u, new), em0);
}

/// A transmit unit's acts are its datagrams.
pub proof fn lemma_sends_calm(old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World)
    requires
        w.who.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
    ensures
        ({
            let w2 = acts_next(old, Unit::Transmit { slot: c, now }, new, w);
            w2.ls.len() == w.ls.len() && calm_on(w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts)
        }),
{
    reveal(acts_next);
    reveal(moved_next);
    let l = w.ls[w.who[c]];
    let xs = sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, c, now, new));
    let m = more(l, xs).acts;
    assert(m == l.acts + xs);
    assert(m.take(l.acts.len() as int) =~= l.acts);
    assert forall|k: int| l.acts.len() <= k < m.len() implies !(#[trigger] m[k] is Opened) && !(m[k] is Read) by {
        assert(m[k] == xs[k - l.acts.len()]);
    }
}

/// The unit that sent a datagram, on the slot whose log it is in.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_by(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int, n: int) -> (r: (ConnId, int))
    requires
        stepped(old, u, new),
        sends_on(old, u, new, w, g),
        0 <= j < g.ls.len(),
        acts_before(w, j).len() <= n < g.ls[j].acts.len(),
        g.ls[j].acts[n] is Sent,
    ensures
        logged_since(old, new, r.0, r.1, g.ls[j].acts[n]->Sent_at, g.ls[j].acts[n]->Sent_ps),
        g.who.contains_key(r.0) && g.who[r.0] == j,
        u is Transmit && u->Transmit_slot == r.0 && sent_ok(old, r.0, u->Transmit_now, new),
{
    reveal(sends_on);
    reveal(stepped);
    let (at, ps) = (g.ls[j].acts[n]->Sent_at, g.ls[j].acts[n]->Sent_ps);
    let (c, x) = choose|c: ConnId, x: int| #[trigger] logged_since(old, new, c, x, at, ps) && g.who.contains_key(c) && g.who[c] == j;
    assert(u is Transmit);
    if u->Transmit_slot != c {
        assert(new.slots[c] == old.slots[c]);
    }
    (c, x)
}

/// An act that a unit added to life `j`, a datagram.
#[verifier::spinoff_prover]
proof fn lemma_new_sent(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int, n: int)
    requires
        step_known(old, u, new, w, g),
        0 <= j < g.ls.len(),
        acts_before(w, j).len() <= n < g.ls[j].acts.len(),
        g.ls[j].acts[n] is Sent,
    ensures
        owed_act(new.hist, old.cfg, g.ls[j], n),
{
    reveal(step_known);
    let w2 = acts_next(old, u, new, w);
    let (c, x) = lemma_sent_by(old, u, new, w, g, j, n);
    lemma_world_facts(old, u, new, w, w2);
    lemma_known_at(old, w, c);
    lemma_known_at(new, g, c);
    reveal(filled_from);
    lemma_who_on(w, w2, c);
    lemma_sends_calm(old, c, u->Transmit_now, new, w);
    lemma_sent_owed(old, c, u->Transmit_now, new, w.ls[j], g.ls[j], n, x);
}

/// One step of a run.
#[verifier::spinoff_prover]
proof fn lemma_owed_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].cfg == cfg && run[i + 1].cfg == cfg,
        owed_told(run[i], led_of(run, units, i).0),
    ensures
        owed_told(run[i + 1], led_of(run, units, i + 1).0),
{
    let (w, g) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_step_known(h, cfg, run, units, i);
    assert forall|j: int| 0 <= j < g.ls.len() implies owed_all(run[i + 1].hist, cfg, #[trigger] g.ls[j]) by {
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], g.ls[j]));
            lemma_life_on(run[i], units[i], run[i + 1], w, g, j);
            assert(owed_all(run[i].hist, cfg, w.ls[j])) by { reveal(owed_told) }
        }
        assert forall|n: int| 0 <= n < g.ls[j].acts.len() implies #[trigger] owed_act(run[i + 1].hist, cfg, g.ls[j], n) by {
            if n < acts_before(w, j).len() {
                lemma_owed_keeps(run[i].hist, run[i + 1].hist, cfg, w.ls[j], g.ls[j], n);
            } else if g.ls[j].acts[n] is Reply {
                lemma_new_reply(run[i], units[i], run[i + 1], w, g, j, n);
            } else if g.ls[j].acts[n] is Sent {
                lemma_new_sent(run[i], units[i], run[i + 1], w, g, j, n);
            }
        }
        reveal(owed_all);
    }
    reveal(owed_told);
}

/// At every view of a run, its lives answered and sent what was owed.
#[verifier::spinoff_prover]
pub proof fn lemma_owed_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        owed_told(run[k], led_of(run, units, k).0),
    decreases k,
{
    if k == 0 {
        reveal(owed_told);
    } else {
        lemma_owed_upto(h, cfg, run, units, k - 1);
        crate::compose::lemma_run_cfg(h, cfg, run, units, k - 1);
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        lemma_owed_step(h, cfg, run, units, k - 1);
    }
}

/// `replies_owed` of one life, from what its frames are pieces of.
proof fn lemma_owed_life(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        owed_all(h, cfg, l),
        said_all(l),
        out_formed(l),
        reads_well(h, l.acts),
    ensures
        replies_owed(h, cfg, l),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies says_owed(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        let a = l.acts.take(i);
        assert(owed_act(h, cfg, l, i)) by { reveal(owed_all) }
        assert(read_well(h, l.acts, i)) by { reveal(reads_well) }
        if let Act::Sent { ps, .. } = l.acts[i] {
            lemma_sent_in(l.acts, i);
            let k = choose|k: int| 0 <= k < sents(l.acts).len() && #[trigger] sents(l.acts)[k] == ps;
            assert(packets_from(l.out, sents(l.acts)[k]));
            assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() implies stream_said(
                h, cfg, l, a, #[trigger] ps[x].frames[y]) by {
                assert(frame_from(l.out, ps[x].frames[y]));
                assert(owed_frame(h, cfg, l, a, ps[x].frames[y]));
            }
        }
    }
}

/// What an act sent is among what the acts sent.
proof fn lemma_sent_in(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        a[i] is Sent,
    ensures
        exists|k: int| 0 <= k < sents(a).len() && #[trigger] sents(a)[k] == a[i]->Sent_ps,
    decreases a.len(),
{
    let b = a.drop_last();
    if i < b.len() {
        lemma_sent_in(b, i);
        let k = choose|k: int| 0 <= k < sents(b).len() && #[trigger] sents(b)[k] == b[i]->Sent_ps;
        assert(sents(a)[k] == a[i]->Sent_ps);
    } else {
        assert(sents(a)[sents(b).len() as int] == a[i]->Sent_ps);
    }
}

/// A3 of every life of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_replies(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        replies_owed(h, cfg, ls[j]),
{
    let n = units.len() as int;
    let (s, w) = (run[n], led_of(run, units, n).0);
    assert(ls == w.ls) by { reveal(lives_are) }
    lemma_owed_upto(h, cfg, run, units, n);
    crate::compose::lemma_run_cfg(h, cfg, run, units, n);
    let l = ls[j];
    assert(owed_all(s.hist, cfg, l)) by { reveal(owed_told) }
    assert(owed_all(h, cfg, l)) by {
        assert(l.acts.is_prefix_of(l.acts)) by { assert(l.acts.take(l.acts.len() as int) =~= l.acts) }
        assert forall|i: int| 0 <= i < l.acts.len() implies #[trigger] owed_act(h, cfg, l, i) by {
            lemma_owed_keeps(s.hist, h, cfg, l, l, i);
        }
        reveal(owed_all);
    }
    lemma_wrote_upto(h, cfg, run, units, n);
    assert(wrote(s, w)) by { reveal(led_at) }
    lemma_reads_run(h, cfg, run, units, ls, j);
    lemma_owed_life(h, cfg, l);
}

} // verus!
