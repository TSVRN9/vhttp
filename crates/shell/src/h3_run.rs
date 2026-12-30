//! `h3_seen` of the acts is HTTP/3's state (master clause A1 for the lives): at every view of a run, what the acts of a life say was
//! read of each stream is what HTTP/3 of its connection has read, while that is open (`h3_told`), and each `Read` act is one that the
//! packets before it allow (`reads_well`). The frames are those of the connection's log (`quictls::qsg::got`), which the life's
//! `Opened` acts are (`told_by`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::*;
use crate::exact::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::compose::lemma_new_slot_accepted;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::*;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::h3s_cut::read_upto;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
#[cfg(verus_keep_ghost)]
use quictls::closing_read::read_before;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quic::streams::{chunks_in, fin_in};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::no_rx;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::got::*;
use tls::config::SpecCertChain;

verus! {

// =====================================================================================================================
// The frames of the acts are those of the log
// =====================================================================================================================

/// The frames alone.
pub open spec fn bare(g: Seq<Fr>) -> Seq<SpecFrame> {
    g.map_values(|x: Fr| x.f)
}

pub proof fn lemma_bare_frames(h: Seq<Ev>, a: Seq<Act>)
    ensures
        bare(frames_in(h, a)) == got_frames(raw(h, a), 0),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(bare(frames_in(h, a)) =~= got_frames(raw(h, a), 0));
    } else {
        lemma_bare_frames(h, a.drop_last());
        assert(raw(h, a).drop_last() =~= raw(h, a.drop_last()));
        assert(raw(h, a).last() == raw1(h, a.last()));
        assert(bare(frames_in(h, a)) =~= got_frames(raw(h, a), 0));
    }
}

/// The acts name their packets' frames whatever the history is.
pub proof fn lemma_raw_frames(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>)
    ensures
        got_frames(raw(h, a), 0) == got_frames(raw(h2, a), 0),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_raw_frames(h, h2, a.drop_last());
        assert(raw(h, a).drop_last() =~= raw(h, a.drop_last()));
        assert(raw(h2, a).drop_last() =~= raw(h2, a.drop_last()));
    }
}

/// `norm` keeps every packet and its frames.
pub proof fn lemma_norm_frames(x: Seq<TlsCall>)
    ensures
        got_frames(norm(x), 0) == got_frames(x, 0),
    decreases x.len(),
{
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        lemma_norm_frames(a);
        assert(a.push(e) =~= x);
        lemma_norm_push(a, e);
        if kept(e) {
            let p = plain(e, seen_in(a, e));
            assert(norm(a).push(p).drop_last() =~= norm(a));
            assert(got_frames(norm(x), 0) =~= got_frames(x, 0));
        } else {
            assert(got_frames(x, 0) =~= got_frames(a, 0));
        }
    }
}

/// The frames that a life's acts received are those of its connection's log.
pub proof fn lemma_told_frames(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, log: Seq<TlsCall>)
    requires
        told_by(h, chains, l, log),
    ensures
        bare(frames_in(h, l.acts)) == got_frames(log, 0),
{
    reveal(told_by);
    lemma_bare_frames(h, l.acts);
    lemma_norm_frames(raw(h, l.acts));
    lemma_norm_frames(log);
}

pub proof fn lemma_bare_chunks(g: Seq<Fr>, id: u64)
    ensures
        stream_chunks(g, id) == chunks_in(bare(g), id),
    decreases g.len(),
{
    if g.len() > 0 {
        lemma_bare_chunks(g.drop_last(), id);
        assert(bare(g).drop_last() =~= bare(g.drop_last()));
        assert(bare(g).last() == g.last().f);
    }
}

pub proof fn lemma_bare_end(g: Seq<Fr>, id: u64, n: nat)
    ensures
        ended_at(g, id, n) == fin_in(bare(g), id, n),
{
    let b = bare(g);
    assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]).f == b[i] by {}
    if fin_in(b, id, n) {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i] matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id == id && fin
            && offset + data.len() == n);
        assert(g[i].f == b[i]);
    }
}

/// `read_ok` reads the frames alone, so it holds in any history once it holds in one.
proof fn lemma_read_ok_any(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, id: u64, n: nat, fin: bool)
    requires
        read_ok(h, a, id, n, fin),
    ensures
        read_ok(h2, a, id, n, fin),
{
    lemma_bare_frames(h, a);
    lemma_bare_frames(h2, a);
    lemma_raw_frames(h, h2, a);
    lemma_bare_chunks(frames_in(h, a), id);
    lemma_bare_chunks(frames_in(h2, a), id);
    lemma_bare_end(frames_in(h, a), id, n);
    lemma_bare_end(frames_in(h2, a), id, n);
}

// =====================================================================================================================
// What the folds over the acts read
// =====================================================================================================================

/// The acts `a`, then others that are no read and no answer.
pub open spec fn unsaid(a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
    &&& forall|i: int| a.len() <= i < b.len() ==> !is_said(#[trigger] b[i])
}

pub proof fn lemma_unsaid_read(a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        unsaid(a, b),
    ensures
        h3_read(b, id) == h3_read(a, id),
        was_replied(b, id) == was_replied(a, id),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
            assert(b[i] == a[i]);
        }
        assert forall|i: int| a.len() <= i < c.len() implies !is_said(#[trigger] c[i]) by {
            assert(b[i] == c[i]);
        }
        lemma_unsaid_read(a, c, id);
        assert(!is_said(b[b.len() - 1]));
        lemma_replied_push(c, b.last(), id);
        assert(c.push(b.last()) =~= b);
    }
}

proof fn lemma_replied_push(a: Seq<Act>, x: Act, id: u64)
    ensures
        was_replied(a.push(x), id) == (was_replied(a, id) || x == (Act::Reply { id })),
{
    let b = a.push(x);
    if was_replied(a, id) {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Reply { id });
        assert(b[i] == a[i]);
    }
    if x == (Act::Reply { id }) {
        assert(b[a.len() as int] == x);
    }
    if was_replied(b, id) {
        let i = choose|i: int| 0 <= i < b.len() && #[trigger] b[i] == (Act::Reply { id });
        if i < a.len() {
            assert(a[i] == b[i]);
        }
    }
}

proof fn lemma_read_push(a: Seq<Act>, x: Act, id: u64)
    ensures
        h3_read(a.push(x), id) == match x {
            Act::Read { id: i, n, fin } if i == id => (n, fin),
            _ => h3_read(a, id),
        },
{
    assert(a.push(x).drop_last() =~= a);
}

/// After the reads of the streams below `x`, those are read as HTTP/3 has them.
pub proof fn lemma_reads_to(at: ReadTo, a: Seq<Act>, x: int, id: u64)
    requires
        0 <= x <= all_ids(),
    ensures
        h3_read(a + reads_to(at, a, x), id) == if id % 2 == 0 && id < x { at(id) } else { h3_read(a, id) },
        was_replied(a + reads_to(at, a, x), id) == was_replied(a, id),
    decreases x,
{
    if x == 0 {
        assert(a + reads_to(at, a, x) =~= a);
    } else {
        lemma_reads_to(at, a, x - 1, id);
        let (r, i) = (reads_to(at, a, x - 1), (x - 1) as u64);
        if i % 2 == 0 && h3_read(a, i) != at(i) {
            let y = Act::Read { id: i, n: at(i).0, fin: at(i).1 };
            assert(a + r.push(y) =~= (a + r).push(y));
            lemma_read_push(a + r, y, id);
            lemma_replied_push(a + r, y, id);
        }
    }
}

/// After the answers on the streams below `x`, those that something was written on are answered.
proof fn lemma_replies_to(q: SpecQuicServer, a: Seq<Act>, b: Seq<Act>, x: int, id: u64)
    requires
        0 <= x <= all_ids(),
        was_replied(b, id) == was_replied(a, id),
    ensures
        h3_read(b + replies_to(q, a, x), id) == h3_read(b, id),
        was_replied(b + replies_to(q, a, x), id) == (was_replied(a, id) || id % 4 == 0 && id < x && out_of(q).contains_key(id)),
    decreases x,
{
    if x == 0 {
        assert(b + replies_to(q, a, x) =~= b);
    } else {
        lemma_replies_to(q, a, b, x - 1, id);
        let (r, i) = (replies_to(q, a, x - 1), (x - 1) as u64);
        if i % 4 == 0 && !was_replied(a, i) && out_of(q).contains_key(i) {
            let y = Act::Reply { id: i };
            assert(b + r.push(y) =~= (b + r).push(y));
            lemma_read_push(b + r, y, id);
            lemma_replied_push(b + r, y, id);
        }
    }
}

// =====================================================================================================================
// One connection and its life
// =====================================================================================================================

/// Of stream `id`, the acts `a` say what HTTP/3 of connection `q` has read, and whether it answered it.
pub open spec fn says_of(a: Seq<Act>, q: SpecQuicServer, id: u64) -> bool {
    &&& id % 2 == 0 ==> h3_read(a, id) == h3s_read(q.h3s, id)
    &&& id % 4 == 0 ==> was_replied(a, id) == out_of(q).contains_key(id)
}

/// And so of every stream, while `q` is open.
#[verifier::opaque]
pub open spec fn h3_at(a: Seq<Act>, q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Open ==> forall|id: u64| #[trigger] says_of(a, q, id)
}

/// Every read of `a` is one that `act_ok` allows after the acts before it: further than the last of its stream, in order, of bytes that
/// came, and to an end only where a FIN is; and each request is answered once.
pub open spec fn read_well(h: Seq<Ev>, a: Seq<Act>, i: int) -> bool {
    match a[i] {
        Act::Read { id, n, fin } => id % 2 == 0 && read_ok(h, a.take(i), id, n, fin),
        Act::Reply { id } => id % 4 == 0 && !was_replied(a.take(i), id),
        _ => true,
    }
}

#[verifier::opaque]
pub open spec fn reads_well(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> #[trigger] read_well(h, a, i)
}

/// What the acts `a` had read before the unit is where HTTP/3 of `q` reads on from.
pub open spec fn reads_from(a: Seq<Act>, q: SpecQuicServer, id: u64) -> bool {
    &&& id % 2 == 0 ==> h3_read(a, id).0 <= h3s_read(q.h3s, id).0 && (h3_read(a, id).1 ==> h3s_read(q.h3s, id) == h3_read(a, id))
    &&& id % 4 == 0 && was_replied(a, id) ==> out_of(q).contains_key(id)
}

/// What a unit's reads and answers make of a life that goes on from where its connection was.
proof fn lemma_said_at(p0: Option<SpecQuicServer>, q: SpecQuicServer, a: Seq<Act>, at: Option<(int, Seq<u8>)>)
    requires
        q.h3s.conn.v_phase_spec() is Open ==> forall|id: u64| #[trigger] reads_from(a, q, id),
    ensures
        h3_at(a + said_acts(p0, q, a, at), q),
{
    reveal(h3_at);
    if q.h3s.conn.v_phase_spec() is Open {
        let (r, p) = (reads_to(read_now(q), a, all_ids()), replies_to(q, a, all_ids()));
        assert(a + (r + p) =~= (a + r) + p);
        assert forall|id: u64| #[trigger] says_of(a + said_acts(p0, q, a, at), q, id) by {
            assert(reads_from(a, q, id));
            lemma_reads_to(read_now(q), a, all_ids(), id);
            lemma_replies_to(q, a, a + r, all_ids(), id);
        }
    }
}

/// `reads_well` in a longer history, with more acts that are no read and no answer.
pub proof fn lemma_well_more(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        reads_well(h, a),
        unsaid(a, b),
    ensures
        reads_well(h2, b),
{
    reveal(reads_well);
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] read_well(h2, b, i) by {
        if i < a.len() {
            assert(b[i] == a[i]);
            assert(read_well(h, a, i));
            assert(b.take(i) =~= a.take(i)) by {
                assert forall|k: int| 0 <= k < i implies b[k] == a[k] by {}
            }
            if let Act::Read { id, n, fin } = a[i] {
                lemma_read_ok_any(h, h2, a.take(i), id, n, fin);
            }
        } else {
            assert(!is_said(b[i]));
        }
    }
}

proof fn lemma_well_push(h: Seq<Ev>, a: Seq<Act>, x: Act)
    requires
        reads_well(h, a),
        x matches Act::Read { id, n, fin } ==> id % 2 == 0 && read_ok(h, a, id, n, fin),
        x matches Act::Reply { id } ==> id % 4 == 0 && !was_replied(a, id),
    ensures
        reads_well(h, a.push(x)),
{
    reveal(reads_well);
    let b = a.push(x);
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] read_well(h, b, i) by {
        if i < a.len() {
            assert(read_well(h, a, i));
            assert(b.take(i) =~= a.take(i));
        } else {
            assert(b.take(i) =~= a);
        }
    }
}

/// Read up to `at`, stream `id` is read in order, of bytes that the frames `fs` carry, to an end only where a FIN is.
pub open spec fn read_in(fs: Seq<SpecFrame>, at: ReadTo, id: u64) -> bool {
    &&& at(id).0 <= rfc_contiguous(rfc_received(chunks_in(fs, id)))
    &&& at(id).1 ==> fin_in(fs, id, at(id).0)
}

/// `at` goes on from what the acts `a` had read of stream `id`.
pub open spec fn read_on(a: Seq<Act>, at: ReadTo, id: u64) -> bool {
    id % 2 == 0 ==> h3_read(a, id).0 <= at(id).0 && (h3_read(a, id).1 ==> at(id) == h3_read(a, id))
}

/// The bytes that the packets of the log of `q` carry are there to be read after the acts `b`, the life's and idle ones.
proof fn lemma_read_there(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, b: Seq<Act>, q: SpecQuicServer, at: ReadTo, id: u64)
    requires
        told_by(h, chains, l, q.log),
        acts_idle(l.acts, b),
        read_in(got_frames(q.log, 0), at, id),
    ensures
        at(id).0 <= bytes_in(frames_in(h, b), id).len(),
        at(id).1 ==> ended_at(frames_in(h, b), id, at(id).0),
{
    let m = Life { acts: b, ..l };
    assert(h.take(h.len() as int) =~= h);
    lemma_told_idle(h, h, chains, l, m, q.log);
    lemma_told_frames(h, chains, m, q.log);
    lemma_bare_chunks(frames_in(h, b), id);
    lemma_bare_end(frames_in(h, b), id, at(id).0);
}

/// Each read of a unit is one that `act_ok` allows.
proof fn lemma_reads_well_to(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, q: SpecQuicServer, at: ReadTo, x: int)
    requires
        0 <= x <= all_ids(),
        told_by(h, chains, l, q.log),
        reads_well(h, l.acts),
        forall|id: u64| #[trigger] read_on(l.acts, at, id),
        forall|id: u64| #[trigger] read_in(got_frames(q.log, 0), at, id),
    ensures
        reads_well(h, l.acts + reads_to(at, l.acts, x)),
    decreases x,
{
    let a = l.acts;
    if x == 0 {
        assert(a + reads_to(at, a, x) =~= a);
    } else {
        lemma_reads_well_to(h, chains, l, q, at, x - 1);
        let (r, i) = (reads_to(at, a, x - 1), (x - 1) as u64);
        if i % 2 == 0 && h3_read(a, i) != at(i) {
            let (n, fin) = at(i);
            let y = Act::Read { id: i, n, fin };
            assert(a + r.push(y) =~= (a + r).push(y));
            lemma_reads_to(at, a, x - 1, i);
            lemma_reads_kind(at, a, x - 1);
            lemma_idle_more(a, r);
            assert(read_on(a, at, i));
            assert(read_in(got_frames(q.log, 0), at, i));
            lemma_read_there(h, chains, l, a + r, q, at, i);
            lemma_well_push(h, a + r, y);
        }
    }
}

proof fn lemma_replies_well_to(h: Seq<Ev>, q: SpecQuicServer, a: Seq<Act>, b: Seq<Act>, x: int)
    requires
        0 <= x <= all_ids(),
        reads_well(h, b),
        forall|id: u64| #[trigger] was_replied(b, id) == was_replied(a, id),
    ensures
        reads_well(h, b + replies_to(q, a, x)),
    decreases x,
{
    if x == 0 {
        assert(b + replies_to(q, a, x) =~= b);
    } else {
        lemma_replies_well_to(h, q, a, b, x - 1);
        let (r, i) = (replies_to(q, a, x - 1), (x - 1) as u64);
        if i % 4 == 0 && !was_replied(a, i) && out_of(q).contains_key(i) {
            let y = Act::Reply { id: i };
            assert(b + r.push(y) =~= (b + r).push(y));
            assert(was_replied(b, i) == was_replied(a, i));
            lemma_replies_to(q, a, b, x - 1, i);
            lemma_well_push(h, b + r, y);
        }
    }
}

/// The acts `b` had read what HTTP/3 of the connection had before the unit, `p`, if that was open.
#[verifier::opaque]
pub open spec fn read_until(b: Seq<Act>, p: Option<SpecQuicServer>) -> bool {
    (p matches Some(o) ==> o.h3s.conn.v_phase_spec() is Open) ==> forall|id: u64| id % 2 == 0 ==> #[trigger] h3_read(b, id) == read_before(p)(id)
}

/// The reads and answers of a unit that left the connection open.
proof fn lemma_open_well(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, p0: Option<SpecQuicServer>, q: SpecQuicServer, at: Option<(int, Seq<u8>)>)
    requires
        told_by(h, chains, l, q.log),
        reads_well(h, l.acts),
        streams_took_log(q.h3s.conn, q.log),
        quic::h3_server_api::h3s_held_ok(q.h3s),
        q.h3s.conn.v_phase_spec() is Open,
        forall|id: u64| #[trigger] reads_from(l.acts, q, id),
    ensures
        reads_well(h, l.acts + said_acts(p0, q, l.acts, at)),
{
    let (a, at) = (l.acts, read_now(q));
    assert forall|id: u64| #[trigger] read_in(got_frames(q.log, 0), at, id) by {
        lemma_log_read(q, id);
    }
    assert forall|id: u64| #[trigger] read_on(a, at, id) by {
        assert(reads_from(a, q, id));
    }
    let (r, p) = (reads_to(at, a, all_ids()), replies_to(q, a, all_ids()));
    lemma_reads_well_to(h, chains, l, q, at, all_ids());
    assert forall|id: u64| #[trigger] was_replied(a + r, id) == was_replied(a, id) by {
        lemma_reads_to(at, a, all_ids(), id);
    }
    lemma_replies_well_to(h, q, a, a + r, all_ids());
    assert(a + (r + p) =~= (a + r) + p);
}

/// Stream `id` of what HTTP/3 read last.
proof fn lemma_last_one(a: Seq<Act>, p0: Option<SpecQuicServer>, q: SpecQuicServer, at: ReadTo, id: u64)
    requires
        read_until(a, p0),
        read_ended(p0, q, at),
    ensures
        read_in(got_frames(q.log, 0), at, id),
        read_on(a, at, id),
{
    let was = read_before(p0);
    assert(read_upto(was(id), got_frames(q.log, 0), at, id));
    assert(id % 2 == 0 ==> h3_read(a, id) == was(id)) by { reveal(read_until) }
}

/// What HTTP/3 read last, in the unit that closed the connection for it.
proof fn lemma_last_well(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, p0: Option<SpecQuicServer>, q: SpecQuicServer)
    requires
        told_by(h, chains, l, q.log),
        reads_well(h, l.acts),
        read_until(l.acts, p0),
        read_ended(p0, q, read_last(p0, q)),
    ensures
        reads_well(h, l.acts + reads_to(read_last(p0, q), l.acts, all_ids())),
{
    hide(read_ended);
    let (a, at) = (l.acts, read_last(p0, q));
    assert forall|id: u64| #[trigger] read_in(got_frames(q.log, 0), at, id) by {
        lemma_last_one(a, p0, q, at, id);
    }
    assert forall|id: u64| #[trigger] read_on(a, at, id) by {
        lemma_last_one(a, p0, q, at, id);
    }
    lemma_reads_well_to(h, chains, l, q, at, all_ids());
}

/// The reads and answers of a unit.
proof fn lemma_said_well(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, p0: Option<SpecQuicServer>, q: SpecQuicServer, at: Option<(int, Seq<u8>)>)
    requires
        told_by(h, chains, l, q.log),
        reads_well(h, l.acts),
        streams_took_log(q.h3s.conn, q.log),
        quic::h3_server_api::h3s_held_ok(q.h3s),
        q.h3s.conn.v_phase_spec() is Open ==> forall|id: u64| #[trigger] reads_from(l.acts, q, id),
        read_until(l.acts, p0),
    ensures
        reads_well(h, l.acts + said_acts(p0, q, l.acts, at)),
{
    if q.h3s.conn.v_phase_spec() is Open {
        lemma_open_well(h, chains, l, p0, q, at);
    } else if exists|r: ReadTo| #[trigger] read_ended(p0, q, r) {
        lemma_last_well(h, chains, l, p0, q);
    } else if at is Some && reset_now(p0, q, at->Some_0.1) {
        let x = Act::Reset { at: at->Some_0.0 };
        lemma_well_push(h, l.acts, x);
        assert(l.acts + seq![x] =~= l.acts.push(x));
    } else {
        assert(l.acts + said_acts(p0, q, l.acts, at) =~= l.acts);
    }
}

// =====================================================================================================================
// The connections of a run
// =====================================================================================================================

/// The streams of every connection took the frames of the packets of its log.
#[verifier::opaque]
pub open spec fn slots_logged(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> streams_took_log(s.slots[c].q.h3s.conn, s.slots[c].q.log)
}

/// A unit's step of a connection that logs no packet.
proof fn lemma_same_logged(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b.log == a.log,
        conn_rx_run(a.h3s.conn, b.h3s.conn, Seq::empty()),
    ensures
        took_logged(a, b),
{
    quictls::api_spec::qs_acts::lemma_no_rx_refl(a.log);
    lemma_logged_quiet(a, b);
}

#[verifier::spinoff_prover]
proof fn lemma_slot_logged(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        took_logged(old.slots[c].q, new.slots[c].q),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    if a == b {
        lemma_rx_run_refl(a.h3s.conn);
        lemma_same_logged(a, b);
        return;
    }
    let gs = crate::reads::lemma_slot_took(old, u, new, c);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            match shell_route(old, d, from) {
                SpecRoute::Existing(c1) => {
                    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                        path_of(old.slots[c1], from, path, new.slots[c1]) && #[trigger] receive_step(
                            old.slots[c1].q, d, path, now, rnd, new.slots[c1].q, ev);
                    assert(c1 == c);
                    lemma_got_receive(a, d, path, now, rnd, b, ev);
                },
                SpecRoute::Reset(c1) => {
                    let tail = d.subrange(d.len() - 16, d.len() as int);
                    let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(old.slots[c1].q, tail, now, new.slots[c1].q, ev);
                    assert(c1 == c);
                    lemma_reset_rx(a, tail, now, b, ev);
                    quictls::qsg::reads::lemma_reads_reset(a, tail, now, b, ev);
                    lemma_same_logged(a, b);
                },
                _ => {
                    assert(false);
                },
            }
        },
        Unit::Told { c: c1, d, from, now } => {
            assert(c1 == c);
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(a, tail, now, b, ev);
            lemma_reset_rx(a, tail, now, b, ev);
            quictls::qsg::reads::lemma_reads_reset(a, tail, now, b, ev);
            lemma_same_logged(a, b);
        },
        Unit::Pump { now, rnd } => {
            let (c1, ev, prog) = choose|c1: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(c1) && old.slots.contains_key(c1) && new.slots.contains_key(c1) && #[trigger] pump_step(
                    old.slots[c1].q, now, rnd, new.slots[c1].q, ev, prog) && units_frame(old, new, Some(c1));
            lemma_got_pump(a, now, rnd, b, ev, prog);
        },
        Unit::Timer { now, rnd } => {
            let (c1, ev) = choose|c1: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(c1) && old.slots.contains_key(c1) && new.slots.contains_key(c1) && #[trigger] timeout_step(
                    old.slots[c1].q, now, rnd.conn, new.slots[c1].q, ev) && units_frame(old, new, Some(c1));
            lemma_timeout_rx(a, now, rnd.conn, b, ev);
            assert(gs =~= Seq::empty());
            lemma_same_logged(a, b);
        },
        Unit::Transmit { slot, now } => {
            assert(slot == c);
            crate::reads::lemma_sent_took(old, slot, now, new);
            assert(gs =~= Seq::empty());
            lemma_same_logged(a, b);
        },
        Unit::Slot { c: c1 } => {
            lemma_call_rx(a, b);
            assert(gs =~= Seq::empty());
            lemma_same_logged(a, b);
        },
        Unit::Part { .. } => {
            assert(b.log == a.log);
            assert(gs =~= Seq::empty());
            lemma_same_logged(a, b);
        },
        _ => {},
    }
}

/// The streams of every connection after a unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_logged(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        slots_logged(old),
    ensures
        slots_logged(new),
{
    reveal(slots_logged);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) implies streams_took_log(new.slots[c].q.h3s.conn, new.slots[c].q.log) by {
        if old.slots.contains_key(c) {
            lemma_slot_logged(old, u, new, c);
            lemma_took_log_step(old.slots[c].q, new.slots[c].q);
        } else {
            let (d, now, rnd, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
            lemma_got_accept(d, 0, now, rnd, tp, new.slots[c].q, ev);
        }
    }
}

// =====================================================================================================================
// The lives of a run
// =====================================================================================================================

/// The lives say what HTTP/3 of their connections read, and each read is one that the packets before it allow.
#[verifier::opaque]
pub open spec fn h3_told(s: SpecServer, w: World) -> bool {
    &&& slots_logged(s)
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> h3_at(w.ls[w.who[c]].acts, s.slots[c].q)
    &&& forall|j: int| 0 <= j < w.ls.len() ==> reads_well(s.hist, (#[trigger] w.ls[j]).acts)
}

/// What a unit does to the connections reads and answers nothing.
pub open spec fn unsaid_all(a: Seq<Life>, b: Seq<Life>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|j: int| 0 <= j < b.len() ==> unsaid(if j < a.len() { a[j].acts } else { Seq::empty() }, (#[trigger] b[j]).acts)
}

proof fn lemma_unsaid_one(ls: Seq<Life>, j: int, xs: Seq<Act>)
    requires
        0 <= j < ls.len(),
        forall|i: int| 0 <= i < xs.len() ==> !is_said(#[trigger] xs[i]),
    ensures
        unsaid_all(ls, ls.update(j, more(ls[j], xs))),
{
    let b = ls.update(j, more(ls[j], xs));
    assert forall|k: int| 0 <= k < b.len() implies unsaid(ls[k].acts, (#[trigger] b[k]).acts) by {}
}

proof fn lemma_log_unsaid(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        forall|i: int| 0 <= i < log_acts(log, n, k, at, r, m).len() ==> !is_said(#[trigger] log_acts(log, n, k, at, r, m)[i]),
    decreases k,
{
    if k > n && k > 0 {
        lemma_log_unsaid(log, n, k - 1, at, r, m);
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        let y = act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m));
        assert(!is_said(y));
        assert forall|i: int| 0 <= i < ys.len() implies !is_said(#[trigger] ys[i]) by {
            if i < xs.len() {
                assert(!is_said(xs[i]));
                assert(ys[i] == xs[i]);
            } else {
                assert(ys == xs.push(y));
            }
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_moved_unsaid(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
    ensures
        unsaid_all(w.ls, moved_next(old, u, new, w).ls),
{
    reveal(moved_next);
    let (n, r) = (old.hist.len() as int, draw_ix(old.hist));
    assert forall|c: ConnId| old.slots.contains_key(c) implies w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len() by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    match u {
        Unit::Observe { e } => if e is Clock {
            let b = tick_next(old, w).ls;
            assert forall|j: int| 0 <= j < b.len() implies unsaid(w.ls[j].acts, (#[trigger] b[j]).acts) by {}
        },
        Unit::Datagram { d, from, now, rnd } => match shell_route(old, d, from) {
            SpecRoute::Existing(c) => if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
                let (x, y, j) = (old.slots[c].q.log, new.slots[c].q.log, w.who[c]);
                lemma_log_unsaid(y, x.len() as int, y.len() as int, n, r, w.ls[j].acts.len());
                lemma_unsaid_one(w.ls, j, heard_more(w.ls[j], x, y, n, r));
            },
            SpecRoute::NewInitial => if new.slots != old.slots {
                let q = new.slots[new_slot(old, new)].q;
                lemma_log_unsaid(q.log, 1, q.log.len() as int, n, r, 0);
            },
            _ => {},
        },
        Unit::Pump { .. } => {
            let c = pumped(old, u, new).0;
            crate::fed_once::lemma_pumped(old, u, new);
            let (x, y, j) = (old.slots[c].q.log, new.slots[c].q.log, w.who[c]);
            let at = stash_ix(old.hist, w.owner, j, old.slots[c]);
            lemma_log_unsaid(y, x.len() as int, y.len() as int, at, r, w.ls[j].acts.len());
            lemma_unsaid_one(w.ls, j, heard_more(w.ls[j], x, y, at, r));
        },
        Unit::Transmit { slot, .. } => {
            lemma_unsaid_one(w.ls, w.who[slot], sent_acts(n, old.slots[slot].q, new.slots[slot].q, new.hist.len() - n, crate::sealed::unit_gens(old, slot, u->Transmit_now, new)));
        },
        Unit::Slot { c } => if !new.slots.contains_key(c) {
            lemma_unsaid_one(w.ls, w.who[c], seq![Act::Gone { at: n }]);
        },
        _ => {},
    }
}

/// Where a unit's reads go on from: `a` were the acts before the unit, none if it made the connection, `b` those it did first.
proof fn lemma_from_old(p: SpecQuicServer, q: SpecQuicServer, a: Seq<Act>, b: Seq<Act>)
    requires
        h3_at(a, p),
        unsaid(a, b),
        crate::reads::reads_kept(p, q),
        q.h3s.conn.v_phase_spec() is Open ==> p.h3s.conn.v_phase_spec() is Open,
        quictls::talked::spoke_on(p.h3s, q.h3s),
    ensures
        q.h3s.conn.v_phase_spec() is Open ==> forall|id: u64| #[trigger] reads_from(b, q, id),
{
    reveal(h3_at);
    if q.h3s.conn.v_phase_spec() is Open {
        lemma_out_grows(p, q);
        assert forall|id: u64| #[trigger] reads_from(b, q, id) by {
            assert(says_of(a, p, id));
            assert(crate::reads::read_kept(p, q, id));
            lemma_unsaid_read(a, b, id);
        }
    }
}

proof fn lemma_from_new(q: SpecQuicServer, b: Seq<Act>)
    requires
        unsaid(Seq::empty(), b),
    ensures
        forall|id: u64| #[trigger] reads_from(b, q, id),
{
    assert forall|id: u64| #[trigger] reads_from(b, q, id) by {
        lemma_unsaid_read(Seq::empty(), b, id);
    }
}

/// A transmit, or an event of the shell's own: nothing is read or answered.
proof fn lemma_still_at(p: SpecQuicServer, q: SpecQuicServer, a: Seq<Act>, b: Seq<Act>)
    requires
        h3_at(a, p),
        unsaid(a, b),
        conn_rx_run(p.h3s.conn, q.h3s.conn, Seq::empty()),
        conn_read_still(p.h3s.conn, q.h3s.conn),
        q.h3s.emitted == p.h3s.emitted,
        quic::h3_server_api::h3s_held_ok(p.h3s),
        quic::h3_server_api::h3s_held_ok(q.h3s),
    ensures
        h3_at(b, q),
{
    reveal(h3_at);
    if q.h3s.conn.v_phase_spec() is Open {
        assert(p.h3s.conn.v_phase_spec() is Open) by {
            reveal(conn_read_still);
        }
        lemma_out_same(p, q);
        assert forall|id: u64| #[trigger] says_of(b, q, id) by {
            assert(says_of(a, p, id));
            quic::h3s_rxrun::lemma_read_same(p.h3s, q.h3s, id);
            lemma_unsaid_read(a, b, id);
        }
    }
}

/// Slot `c`, there before and after a step.
pub open spec fn conn_on(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    &&& old.slots.contains_key(c) ==> went_on(old.slots[c].q, new.slots[c].q) && held(old.slots[c].q) && (u is Transmit || u is Observe
        ==> stood_still(old.slots[c].q, new.slots[c].q))
    &&& !old.slots.contains_key(c) ==> quictls::talked::answers_whole(quictls::talked::silent(), new.slots[c].q.h3s)
}

/// What a step of the run says of the connections, for the lives.
#[verifier::opaque]
pub open spec fn conns_on(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] new.slots.contains_key(c) ==> held(new.slots[c].q) && conn_on(old, u, new, c)
}

pub proof fn lemma_conns_at(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        conns_on(old, u, new),
        new.slots.contains_key(c),
    ensures
        held(new.slots[c].q),
        conn_on(old, u, new, c),
{
    reveal(conns_on);
}

/// A step of the run.
#[verifier::opaque]
pub open spec fn stepped(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    unit_ok(old, u, new)
}

/// The lives `w` before the unit and `w2` after it.
#[verifier::opaque]
pub open spec fn worlds_on(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& world_ok(old, w)
    &&& world_ok(new, w2)
    &&& carried(w, w2)
    &&& heard_ok(new, w2)
    &&& w2 == acts_next(old, u, new, w)
}

/// The acts of life `j` before the unit from `w`: none, if the unit began it.
pub open spec fn acts_before(w: World, j: int) -> Seq<Act> {
    if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }
}

/// Life `j`'s acts after a unit: the unit's, then what HTTP/3 of its connection did.
pub proof fn lemma_life_said(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        w2 == acts_next(old, u, new, w),
        world_ok(new, w2),
        0 <= j < w2.ls.len(),
    ensures
        ({
            let b = moved_next(old, u, new, w).ls[j].acts;
            &&& u is Transmit || u is Observe || !led(w2, j) ==> w2.ls[j].acts == b
            &&& !(u is Transmit || u is Observe) ==> forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j ==> w2.ls[j].acts == b
                + said_acts(conn_in(old, c), new.slots[c].q, b, taken_up(old, u, new))
        }),
{
    let m = moved_next(old, u, new, w);
    reveal(acts_next);
    if !(u is Transmit || u is Observe) {
        assert(w2.who == m.who);
        let b = m.ls[j].acts;
        if led(m, j) {
            let d = leader(m, j);
            assert(m.who.contains_key(d) && m.who[d] == j);
            assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j implies w2.ls[j].acts == b + said_acts(conn_in(old, c), new.slots[c].q, b, taken_up(old, u, new)) by {
                assert(d == c) by { reveal(world_ok) }
            }
            assert(w2.who.contains_key(d) && w2.who[d] == j);
        } else {
            assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies w2.who[c] != j by {
                assert(m.who.contains_key(c));
            }
        }
    }
}

/// Life `j` over a unit: `b`, that read and answered nothing.
pub proof fn lemma_life_moved(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int) -> (b: Seq<Act>)
    requires
        stepped(old, u, new),
        worlds_on(old, u, new, w, w2),
        0 <= j < w2.ls.len(),
        reads_well(old.hist, acts_before(w, j)),
    ensures
        b == moved_next(old, u, new, w).ls[j].acts,
        unsaid(acts_before(w, j), b),
        reads_well(new.hist, b),
{
    reveal(stepped);
    reveal(worlds_on);
    let m = moved_next(old, u, new, w);
    lemma_moved(old, u, new, w);
    lemma_moved_unsaid(old, u, new, w);
    assert(unsaid(acts_before(w, j), m.ls[j].acts));
    lemma_well_more(old.hist, new.hist, acts_before(w, j), m.ls[j].acts);
    m.ls[j].acts
}

/// What any step of a connection, `p` to `q`, says for its life.
#[verifier::opaque]
pub open spec fn went_on(p: SpecQuicServer, q: SpecQuicServer) -> bool {
    &&& took_logged(p, q)
    &&& crate::reads::reads_kept(p, q)
    &&& quictls::talked::spoke_on(p.h3s, q.h3s)
    &&& quictls::talked::answers_whole(p.h3s.emitted, q.h3s)
}

/// What a transmit or an event of the shell's own says.
#[verifier::opaque]
pub open spec fn stood_still(p: SpecQuicServer, q: SpecQuicServer) -> bool {
    &&& conn_rx_run(p.h3s.conn, q.h3s.conn, Seq::empty())
    &&& conn_read_still(p.h3s.conn, q.h3s.conn)
    &&& q.h3s.emitted == p.h3s.emitted
}

#[verifier::opaque]
pub open spec fn held(q: SpecQuicServer) -> bool {
    quic::h3_server_api::h3s_held_ok(q.h3s)
}

/// The reads of `q`'s next unit go on from the acts `b`.
#[verifier::opaque]
pub open spec fn goes_from(b: Seq<Act>, q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Open ==> forall|id: u64| #[trigger] reads_from(b, q, id)
}

/// After a transmit or an event of the shell's own.
proof fn lemma_slot_still(p: SpecQuicServer, q: SpecQuicServer, a: Seq<Act>, b: Seq<Act>)
    requires
        stood_still(p, q),
        held(p),
        held(q),
        h3_at(a, p),
        unsaid(a, b),
    ensures
        h3_at(b, q),
{
    reveal(stood_still);
    reveal(held);
    lemma_still_at(p, q, a, b);
}

/// A connection that is open after a step was before it.
pub proof fn lemma_open_before(p: SpecQuicServer, q: SpecQuicServer)
    requires
        took_logged(p, q),
    ensures
        q.h3s.conn.v_phase_spec() is Open ==> p.h3s.conn.v_phase_spec() is Open,
{
    reveal(took_logged);
    reveal(conn_rx_run);
}

/// Where a connection that was there reads on from.
proof fn lemma_slot_from(p: SpecQuicServer, q: SpecQuicServer, a: Seq<Act>, b: Seq<Act>)
    requires
        went_on(p, q),
        h3_at(a, p),
        unsaid(a, b),
    ensures
        goes_from(b, q),
{
    reveal(went_on);
    reveal(goes_from);
    lemma_open_before(p, q);
    lemma_from_old(p, q, a, b);
}

/// Where a unit's own acts leave what was read: where it was before.
pub proof fn lemma_read_until(p: Option<SpecQuicServer>, a: Seq<Act>, b: Seq<Act>)
    requires
        unsaid(a, b),
        match p {
            Some(o) => h3_at(a, o),
            None => a == Seq::<Act>::empty(),
        },
    ensures
        read_until(b, p),
{
    reveal(read_until);
    reveal(h3_at);
    assert forall|id: u64| id % 2 == 0 && (p matches Some(o) ==> o.h3s.conn.v_phase_spec() is Open) implies #[trigger] h3_read(b, id) == read_before(p)(id) by {
        lemma_unsaid_read(a, b, id);
        if let Some(o) = p {
            assert(says_of(a, o, id));
        }
    }
}

/// The reads and answers of a unit on the connection `q`, before the unit `p0`, of life `l`, which did `b` first.
proof fn lemma_slot_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, p0: Option<SpecQuicServer>, q: SpecQuicServer, at: Option<(int, Seq<u8>)>)
    requires
        slot_told(h, cfg, l, q),
        l.acts == b + said_acts(p0, q, b, at),
        read_until(b, p0),
        reads_well(h, b),
        streams_took_log(q.h3s.conn, q.log),
        held(q),
        goes_from(b, q),
    ensures
        h3_at(l.acts, q),
        reads_well(h, l.acts),
{
    reveal(held);
    reveal(goes_from);
    lemma_said_at(p0, q, b, at);
    lemma_told_less(h, cfg.chains, l, b, p0, q, at);
    lemma_said_well(h, cfg.chains, Life { acts: b, ..l }, p0, q, at);
}

/// Slot `c` leads the life it did, or a new one, whose acts before the unit are what HTTP/3 of its connection had read.
pub proof fn lemma_slot_before(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        h3_told(old, w),
        worlds_on(old, u, new, w, w2),
        w2.who.contains_key(c),
    ensures
        new.slots.contains_key(c),
        0 <= w2.who[c] < w2.ls.len(),
        reads_well(old.hist, acts_before(w, w2.who[c])),
        if old.slots.contains_key(c) { h3_at(acts_before(w, w2.who[c]), old.slots[c].q) } else { acts_before(w, w2.who[c]) == Seq::<Act>::empty() },
{
    reveal(worlds_on);
    lemma_who_in(new, w2, c);
    lemma_who_in(old, w, c);
    lemma_who_on(w, w2, c);
    lemma_before_well(old, w, w2.who[c]);
    reveal(h3_told);
}

/// The life of slot `c` after the unit, whose own acts were `b`.
pub proof fn lemma_slot_after(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, b: Seq<Act>)
    requires
        worlds_on(old, u, new, w, w2),
        w2.who.contains_key(c),
        0 <= w2.who[c] < w2.ls.len(),
        b == moved_next(old, u, new, w).ls[w2.who[c]].acts,
    ensures
        w2.ls[w2.who[c]].acts == if u is Transmit || u is Observe { b } else { b + said_acts(conn_in(old, c), new.slots[c].q, b, taken_up(old, u, new)) },
        slot_told(new.hist, new.cfg, w2.ls[w2.who[c]], new.slots[c].q),
{
    reveal(worlds_on);
    lemma_life_said(old, u, new, w, w2, w2.who[c]);
    reveal(heard_ok);
}

/// The streams of slot `c` in a server whose connections' all took their logs.
pub proof fn lemma_logged_at(s: SpecServer, c: ConnId)
    requires
        slots_logged(s),
        s.slots.contains_key(c),
    ensures
        streams_took_log(s.slots[c].q.h3s.conn, s.slots[c].q.log),
{
    reveal(slots_logged);
}

/// A transmit or an event of the shell's own makes no connection.
proof fn lemma_still_there(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        stepped(old, u, new),
        u is Transmit || u is Observe,
        new.slots.contains_key(c),
    ensures
        old.slots.contains_key(c),
{
    reveal(stepped);
    lemma_h3_still(old, u, new, c);
}

/// One unit, on the life of slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_h3_slot(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        stepped(old, u, new),
        conns_on(old, u, new),
        worlds_on(old, u, new, w, w2),
        h3_told(old, w),
        slots_logged(new),
        w2.who.contains_key(c),
    ensures
        h3_at(w2.ls[w2.who[c]].acts, new.slots[c].q),
        reads_well(new.hist, w2.ls[w2.who[c]].acts),
{
    lemma_slot_before(old, u, new, w, w2, c);
    lemma_conns_at(old, u, new, c);
    let (j, q) = (w2.who[c], new.slots[c].q);
    let a = acts_before(w, j);
    let b = lemma_life_moved(old, u, new, w, w2, j);
    lemma_slot_after(old, u, new, w, w2, c, b);
    if u is Transmit || u is Observe {
        lemma_still_there(old, u, new, c);
        lemma_slot_still(old.slots[c].q, q, a, b);
    } else {
        if old.slots.contains_key(c) {
            lemma_slot_from(old.slots[c].q, q, a, b);
        } else {
            lemma_from_new(q, b);
            reveal(goes_from);
        }
        lemma_read_until(conn_in(old, c), a, b);
        lemma_logged_at(new, c);
        lemma_slot_said(new.hist, new.cfg, w2.ls[j], b, conn_in(old, c), q, taken_up(old, u, new));
    }
}

/// The slots that lead lives are the connections there are.
pub proof fn lemma_who_in(s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
    ensures
        w.who.contains_key(c) == s.slots.contains_key(c),
        w.who.contains_key(c) ==> 0 <= w.who[c] < w.ls.len(),
{
    assert(w.who.dom().contains(c) == s.slots.dom().contains(c));
}

pub proof fn lemma_who_on(w: World, w2: World, c: ConnId)
    requires
        carried(w, w2),
        w2.who.contains_key(c),
    ensures
        if w.who.contains_key(c) { w2.who[c] == w.who[c] } else { w2.who[c] >= w.ls.len() },
{
}

pub proof fn lemma_before_well(old: SpecServer, w: World, j: int)
    requires
        h3_told(old, w),
        0 <= j,
    ensures
        reads_well(old.hist, acts_before(w, j)),
{
    reveal(h3_told);
    reveal(reads_well);
}

/// The acts before a unit's reads received what the life did.
pub proof fn lemma_told_less(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, b: Seq<Act>, p0: Option<SpecQuicServer>, q: SpecQuicServer, at: Option<(int, Seq<u8>)>)
    requires
        told_by(h, chains, l, q.log),
        l.acts == b + said_acts(p0, q, b, at),
    ensures
        told_by(h, chains, Life { acts: b, ..l }, q.log),
{
    reveal(told_by);
    reveal(acts_in);
    let a = l.acts;
    lemma_said_kind(p0, q, b, at);
    lemma_idle_more(b, said_acts(p0, q, b, at));
    assert(raw(h, b) =~= raw(h, a).take(b.len() as int));
    assert forall|i: int| b.len() <= i < a.len() implies !kept(#[trigger] raw(h, a)[i]) by {
        assert(!is_rx(a[i]));
    }
    lemma_norm_idle(raw(h, b), raw(h, a));
    assert forall|i: int| 0 <= i < b.len() implies match #[trigger] b[i] {
        Act::Opened { at, seen, .. } => since_ok(h, b, i, at, seen),
        Act::Refused { at, seen, code, .. } => since_ok(h, b, i, at, seen) && code != quic::codes::KEY_UPDATE_ERROR,
        Act::Tls { rand, .. } => 0 <= rand < h.len() && h[rand] is Rand,
        _ => true,
    } by {
        assert(a[i] == b[i]);
        assert forall|k: int| 0 <= k < i implies #[trigger] b[k] == a[k] by {}
        match a[i] {
            Act::Opened { at, seen, .. } => { assert(since_ok(h, a, i, at, seen)); },
            Act::Refused { at, seen, .. } => { assert(since_ok(h, a, i, at, seen)); },
            _ => {},
        }
    }
}

/// A transmit or an event of the shell's own, on a connection there: it reads and writes nothing for HTTP/3.
#[verifier::spinoff_prover]
proof fn lemma_h3_still(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Transmit || u is Observe,
        new.slots.contains_key(c),
    ensures
        old.slots.contains_key(c),
        conn_rx_run(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, Seq::empty()),
        conn_read_still(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
        new.slots[c].q.h3s.emitted == old.slots[c].q.h3s.emitted,
{
    if let Unit::Transmit { slot, now } = u {
        if slot == c {
            crate::reads::lemma_sent_took(old, c, now, new);
        } else {
            lemma_rx_run_refl(old.slots[c].q.h3s.conn);
            lemma_still_refl(old.slots[c].q.h3s.conn);
        }
    } else {
        lemma_rx_run_refl(old.slots[c].q.h3s.conn);
        lemma_still_refl(old.slots[c].q.h3s.conn);
    }
}

/// One unit, on a life that no slot leads after it.
proof fn lemma_h3_unled(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        stepped(old, u, new),
        worlds_on(old, u, new, w, w2),
        h3_told(old, w),
        0 <= j < w2.ls.len(),
        !led(w2, j),
    ensures
        reads_well(new.hist, w2.ls[j].acts),
{
    lemma_before_well(old, w, j);
    let b = lemma_life_moved(old, u, new, w, w2, j);
    assert(w2.ls[j].acts == b) by {
        reveal(worlds_on);
        lemma_life_said(old, u, new, w, w2, j);
    }
}

/// One unit.
proof fn lemma_h3_unit(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        stepped(old, u, new),
        conns_on(old, u, new),
        worlds_on(old, u, new, w, w2),
        h3_told(old, w),
    ensures
        h3_told(new, w2),
{
    assert(slots_logged(new)) by {
        reveal(stepped);
        reveal(h3_told);
        lemma_unit_logged(old, u, new);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies h3_at(w2.ls[w2.who[c]].acts, new.slots[c].q) by {
        lemma_h3_slot(old, u, new, w, w2, c);
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies reads_well(new.hist, (#[trigger] w2.ls[j]).acts) by {
        if led(w2, j) {
            let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
            lemma_h3_slot(old, u, new, w, w2, c);
        } else {
            lemma_h3_unled(old, u, new, w, w2, j);
        }
    }
    reveal(h3_told);
}

/// A step of a connection first writes on a request stream only for a request that may have a response.
proof fn lemma_moved_whole(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
        quic::h3_server_api::h3s_held_ok(a.h3s),
        quictls::api_spec::qs_view::h3_on(a),
    ensures
        quictls::talked::answers_whole(a.h3s.emitted, b.h3s),
{
    hide(quic::h3_server_api::h3s_held_ok);
    if a == b {
        reveal(quictls::talked::answers_whole);
    } else {
        reveal(quictls::api::qs_reset_step);
        quictls::talked::lemma_whole_step(a, b);
    }
}

/// What a run's step says of slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_conn_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        forall|c: ConnId| #[trigger] run[k + 1].slots.contains_key(c) && run[k].slots.contains_key(c) ==> quictls::talked::spoke_on(
            run[k].slots[c].q.h3s,
            run[k + 1].slots[c].q.h3s,
        ),
        run[k + 1].slots.contains_key(c),
    ensures
        held(run[k + 1].slots[c].q),
        conn_on(run[k], units[k], run[k + 1], c),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(unit_ok(old, u, new));
    assert(slots_held(old) && slots_held(new)) by { reveal(requests_ok) }
    crate::reads::lemma_held_at(new, c);
    reveal(held);
    if old.slots.contains_key(c) {
        crate::reads::lemma_held_at(old, c);
        lemma_slot_logged(old, u, new, c);
        assert(crate::reads::reads_kept(old.slots[c].q, new.slots[c].q)) by {
            reveal(crate::reads::reads_ok);
            assert(crate::reads::conn_reads(run, units, c));
            let gs = choose|gs: Seq<Seq<SpecFrame>>| #[trigger] crate::reads::reads_with(run, units, c, gs);
            assert(crate::reads::slot_keeps(run, c, k));
        }
        assert(quictls::talked::answers_whole(old.slots[c].q.h3s.emitted, new.slots[c].q.h3s)) by {
            crate::why_run::lemma_led_known(h, cfg, run, units, k);
            lemma_led_told(h, cfg, run, units, k);
            let w = led_of(run, units, k).0;
            assert(w.who.contains_key(c)) by { reveal(world_ok) }
            assert(crate::why_run::led_ok(w.ls[w.who[c]], old.slots[c].q)) by { reveal(crate::why_run::all_led) }
            assert(conn_ok(run, c));
            reveal(conn_ok);
            assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c));
            lemma_moved_whole(cert_names(old.cfg), old.slots[c].q, new.slots[c].q);
        }
        reveal(went_on);
        if u is Transmit || u is Observe {
            lemma_h3_still(old, u, new, c);
            reveal(stood_still);
        }
    } else {
        let (d, now, rnd, tp, ev) = lemma_new_slot_accepted(old, u, new, c);
        quictls::talked::lemma_whole_accept(d, 0, now, rnd, tp, new.slots[c].q, ev);
    }
}

/// What `lemma_h3_unit` takes of a run's step.
#[verifier::spinoff_prover]
pub proof fn lemma_step_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        stepped(run[i], units[i], run[i + 1]),
        conns_on(run[i], units[i], run[i + 1]),
        worlds_on(run[i], units[i], run[i + 1], led_of(run, units, i).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
{
    lemma_led_told(h, cfg, run, units, i);
    lemma_said_next(h, cfg, run, units, i);
    reveal(stepped);
    reveal(worlds_on);
    reveal(sends_told);
    reveal(conns_on);
    assert forall|c: ConnId| #[trigger] run[i + 1].slots.contains_key(c) implies held(run[i + 1].slots[c].q) && conn_on(run[i], units[i], run[i + 1], c) by {
        lemma_conn_on(h, cfg, run, units, i, c);
    }
}

/// `h3_told` of lives with the same acts.
proof fn lemma_h3_filled(s: SpecServer, w: World, f: World)
    requires
        h3_told(s, w),
        world_ok(s, w),
        f.who == w.who,
        f.ls.len() == w.ls.len(),
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w.ls[j].acts,
    ensures
        h3_told(s, f),
{
    reveal(h3_told);
}

/// One step of a run.
#[verifier::spinoff_prover]
proof fn lemma_h3_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        h3_told(run[i], led_of(run, units, i).0),
    ensures
        h3_told(run[i + 1], led_of(run, units, i + 1).0),
{
    lemma_step_facts(h, cfg, run, units, i);
    let w = led_of(run, units, i).0;
    let w2 = acts_next(run[i], units[i], run[i + 1], w);
    lemma_h3_unit(run[i], units[i], run[i + 1], w, w2);
    reveal(worlds_on);
    reveal(led_next);
    lemma_h3_filled(run[i + 1], w2, led_of(run, units, i + 1).0);
}

/// At every view of a run, what the acts of its lives say HTTP/3 has read and answered is what it has.
pub proof fn lemma_h3_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        h3_told(run[k], led_of(run, units, k).0),
    decreases k,
{
    if k == 0 {
        assert(first_view(run[0])) by { reveal(server_ok_run) }
        reveal(h3_told);
        reveal(slots_logged);
    } else {
        let i = k - 1;
        lemma_h3_upto(h, cfg, run, units, i);
        lemma_h3_step(h, cfg, run, units, i);
    }
}

// =====================================================================================================================
// `h3_seen` of the acts is HTTP/3's state
// =====================================================================================================================

pub proof fn lemma_read_id(a: Seq<Act>, id: u64)
    ensures
        !read_ids(a).contains(id) ==> h3_read(a, id) == (0nat, false),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_read_id(a.drop_last(), id);
    }
}

/// Of stream `id`, what HTTP/3's rules are applied to (`rfc_h3_close`, `rfc_h3_abort`) is what HTTP/3 of the open connection `q` has
/// read: its first `h3s_read` bytes, which are all that h3 holds of a stream of the client's or of a request it is receiving, and begin
/// with what it kept of a request whose head it has.
pub open spec fn seen_of(h: Seq<Ev>, l: Life, a: Seq<Act>, q: SpecQuicServer, id: u64) -> bool {
    let (t, v) = (h3_seen(h, l, a), q.h3s);
    let (n, fin) = h3s_read(v, id);
    &&& id % 2 == 0 ==> h3_read(a, id) == (n, fin) && read_bytes(h, a, id).len() == n
    &&& id % 4 == 0 ==> {
        &&& t.req.contains_key(id) ==> t.req[id] == read_bytes(h, a, id)
        &&& !t.req.contains_key(id) ==> (n, fin) == (0nat, false)
        &&& v.conn.streams.streams is Some && v.h3.v_req_receiving(id) ==> v.h3.v_req_hist(id).0 == read_bytes(h, a, id)
        &&& v.conn.streams.streams is Some && v.h3.v_req_known(id) && v.h3.v_req_state(id)->0.head ==> v.h3.v_req_hist(id).0.is_prefix_of(
            read_bytes(h, a, id),
        )
    }
    &&& id % 4 == 2 ==> {
        &&& t.uni.contains_key(id) ==> t.uni[id] == read_bytes(h, a, id)
        &&& !t.uni.contains_key(id) ==> (n, fin) == (0nat, false)
        &&& v.conn.streams.streams is Some && v.h3.v_uni_known(id) ==> v.h3.v_uni_hist(id).0 == read_bytes(h, a, id)
    }
}

/// The streams of `h3_seen` are what HTTP/3 of an open connection has read of them.
#[verifier::spinoff_prover]
pub proof fn lemma_seen_of(s: SpecServer, w: World, c: ConnId, id: u64)
    requires
        h3_told(s, w),
        heard_ok(s, w),
        slots_held(s),
        w.who.contains_key(c),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        seen_of(s.hist, w.ls[w.who[c]], w.ls[w.who[c]].acts, s.slots[c].q, id),
{
    let (h, l, q) = (s.hist, w.ls[w.who[c]], s.slots[c].q);
    let a = l.acts;
    let fs = got_frames(q.log, 0);
    assert(slot_told(h, s.cfg, l, q)) by { reveal(heard_ok) }
    lemma_told_frames(h, s.cfg.chains, l, q.log);
    lemma_bare_chunks(frames_in(h, a), id);
    assert(streams_took_log(q.h3s.conn, q.log) && says_of(a, q, id)) by {
        reveal(h3_told);
        reveal(slots_logged);
        reveal(h3_at);
    }
    lemma_log_read(q, id);
    lemma_read_id(a, id);
    let m = rfc_received(chunks_in(fs, id));
    let n = h3s_read(q.h3s, id).0;
    assert(rfc_prefix(m, rfc_contiguous(m)).take(n as int) =~= rfc_prefix(m, n));
}

/// `h3_seen` of the acts is HTTP/3's state: at every view of a run, for every connection that is open and every stream, of the life
/// that the fold gives the connection. What it says of a stream is by equality, so an act too few is refused as one too many is.
pub proof fn lemma_seen_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, id: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let w = led_of(run, units, k).0;
            &&& w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len()
            &&& seen_of(run[k].hist, w.ls[w.who[c]], w.ls[w.who[c]].acts, run[k].slots[c].q, id)
        }),
{
    let w = led_of(run, units, k).0;
    lemma_h3_upto(h, cfg, run, units, k);
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(world_ok(run[k], w) && heard_ok(run[k], w)) by {
        reveal(led_at);
        reveal(sends_told);
    }
    lemma_who_in(run[k], w, c);
    assert(slots_held(run[k])) by { reveal(requests_ok) }
    lemma_seen_of(run[k], w, c, id);
}

/// So at every view of the run (`story::accounted_by` has it): the state that judges a close by what HTTP/3 read (D1, D2) is the acts'.
#[verifier::opaque]
pub open spec fn seen_told(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId, id: u64|
        0 <= k <= units.len() && run[k].slots.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
            ==> #[trigger] seen_at(run, units, k, c, id)
}

/// Stream `id` of connection `c` at view `k`, and the acts so far of the life the fold gives it.
pub open spec fn seen_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, id: u64) -> bool {
    let w = led_of(run, units, k).0;
    &&& w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len()
    &&& seen_of(run[k].hist, w.ls[w.who[c]], w.ls[w.who[c]].acts, run[k].slots[c].q, id)
}

pub proof fn lemma_seen_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        seen_told(run, units),
{
    hide(server_ok_run);
    reveal(seen_told);
    assert forall|k: int, c: ConnId, id: u64|
        0 <= k <= units.len() && run[k].slots.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open implies
            #[trigger] seen_at(run, units, k, c, id) by {
        lemma_seen_run(h, cfg, run, units, k, c, id);
    }
}

/// Every read of every life of a run is one that the packets before it allow (`read_ok`), and each request is answered once.
pub proof fn lemma_reads_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        reads_well(h, ls[j].acts),
{
    let (n, a) = (units.len() as int, ls[j].acts);
    lemma_h3_upto(h, cfg, run, units, n);
    assert(reads_well(run[n].hist, a)) by {
        reveal(h3_told);
        reveal(lives_are);
    }
    lemma_well_more(run[n].hist, h, a, a);
}

/// `reads_heard`.
pub proof fn lemma_lift_reads(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        reads_heard(h, ls[j]),
{
    lemma_reads_run(h, cfg, run, units, ls, j);
    reveal(reads_well);
    assert forall|i: int| 0 <= i < ls[j].acts.len() implies ((#[trigger] ls[j].acts[i]) matches Act::Read { id, n, fin } ==> id % 2 == 0
        && read_ok(h, ls[j].acts.take(i), id, n, fin)) by {
        assert(read_well(h, ls[j].acts, i));
    }
}

} // verus!
