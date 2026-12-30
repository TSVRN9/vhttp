//! RFC 9114 §4.1.2: no `Reply` comes for a request whose bytes HTTP/3 had read as a stream error at an earlier clock read
//! (`master::error_known`). Bytes that end in an error end in it whatever comes behind them (`lemma_error_stays`); and what a step first
//! writes on a request stream is the application's answer to one that h3, which has seen no error there, lets it answer, or h3's own to
//! bytes it hears only now (`quictls::talked::began_one`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::h3_run::acts_before;
use crate::h3_run::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::owed::*;
use crate::theorem::*;
use crate::wrote::*;
use h3::api_spec::h3_own::{own_answer, rfc_own_status};
use h3::request::{rfc_request_stream, Phase, SpecReqEvent};
use quic::h3s_cuts::fed_of;
use quic::h3s_rxall::h3s_read;
use quic::reassembly::*;
use quic::route::ConnId;
use quic::streams::chunks_in;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// =====================================================================================================================
// The bytes read
// =====================================================================================================================

/// What was read of a stream is there after more packets too.
#[verifier::spinoff_prover]
proof fn lemma_more_bytes(g: Seq<Fr>, f: Seq<Fr>, id: u64, n: nat)
    requires
        n <= bytes_in(g, id).len(),
    ensures
        n <= bytes_in(g + f, id).len(),
        bytes_in(g + f, id).take(n as int) == bytes_in(g, id).take(n as int),
{
    let (x, y) = (stream_chunks(g, id), stream_chunks(g + f, id));
    lemma_chunks_more(g, f, id);
    lemma_received_grown(x, y);
    let (a, b) = (rfc_received(x), rfc_received(y));
    lemma_contiguous_mono(a, b);
    lemma_contiguous_exists(a);
    assert forall|i: int| 0 <= i < n implies bytes_in(g + f, id).take(n as int)[i] == bytes_in(g, id).take(n as int)[i] by {
        assert(a.contains_key(i as nat));
    }
    assert(bytes_in(g + f, id).take(n as int) =~= bytes_in(g, id).take(n as int));
}

proof fn lemma_chunks_more(g: Seq<Fr>, f: Seq<Fr>, id: u64)
    ensures
        frames_grown(stream_chunks(g, id), stream_chunks(g + f, id)),
    decreases f.len(),
{
    if f.len() == 0 {
        assert(g + f =~= g);
    } else {
        lemma_chunks_more(g, f.drop_last(), id);
        assert((g + f).drop_last() =~= g + f.drop_last());
        assert((g + f).last() == f.last());
    }
}

/// What is read is there.
#[verifier::spinoff_prover]
proof fn lemma_read_got(h: Seq<Ev>, a: Seq<Act>, id: u64)
    requires
        reads_well(h, a),
    ensures
        h3_read(a, id).0 <= bytes_in(frames_in(h, a), id).len(),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_well_cut(h, a, a.len() - 1);
        assert(a.take(a.len() - 1) =~= b);
        lemma_read_got(h, b, id);
        assert(read_well(h, a, a.len() - 1)) by { reveal(reads_well) }
        lemma_frames_push(h, a);
        lemma_more_bytes(frames_in(h, b), frames_in(h, a).skip(frames_in(h, b).len() as int), id, h3_read(b, id).0);
        if let Act::Read { id: i, n, .. } = a.last() {
            assert(frames_in(h, a) =~= frames_in(h, b));
        }
    }
}

proof fn lemma_well_cut(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        reads_well(h, a),
        0 <= n <= a.len(),
    ensures
        reads_well(h, a.take(n)),
{
    reveal(reads_well);
    assert forall|i: int| 0 <= i < n implies #[trigger] read_well(h, a.take(n), i) by {
        assert(read_well(h, a, i));
        assert(a.take(n).take(i) =~= a.take(i));
    }
}

/// The frames before the last act are the first of those after it.
proof fn lemma_frames_push(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 0,
    ensures
        ({
            let (g, f) = (frames_in(h, a.drop_last()), frames_in(h, a));
            g.len() <= f.len() && f == g + f.skip(g.len() as int)
        }),
{
    let (g, f) = (frames_in(h, a.drop_last()), frames_in(h, a));
    assert(f =~= g + f.skip(g.len() as int));
}

/// An error stays, whatever is read behind it.
#[verifier::spinoff_prover]
proof fn lemma_error_more(b: Seq<u8>, c: Seq<u8>, f0: bool, f1: bool)
    requires
        rfc_request_stream(b, f0).1 is Some,
        b.is_prefix_of(c),
        f0 ==> f1 && c == b,
    ensures
        rfc_request_stream(c, f1).1 == rfc_request_stream(b, f0).1,
        !f0 ==> rfc_request_stream(c, f1) == rfc_request_stream(b, f0),
{
    hide(h3::request::rfc_req);
    if !f0 {
        let d = c.skip(b.len() as int);
        assert(b + d =~= c);
        h3::api_spec::h3_stays::lemma_req_stays(b, d, Phase::AwaitHeaders, Seq::empty(), f1);
    }
}

/// So it does over an act.
#[verifier::spinoff_prover]
proof fn lemma_error_act(h: Seq<Ev>, a: Seq<Act>, id: u64)
    requires
        reads_well(h, a),
        a.len() > 0,
        stream_error(h, a.drop_last(), id),
    ensures
        stream_error(h, a, id),
{
    hide(rfc_request_stream);
    let b = a.drop_last();
    lemma_well_cut(h, a, a.len() - 1);
    assert(a.take(a.len() - 1) =~= b);
    lemma_read_got(h, b, id);
    assert(read_well(h, a, a.len() - 1)) by { reveal(reads_well) }
    lemma_frames_push(h, a);
    lemma_more_bytes(frames_in(h, b), frames_in(h, a).skip(frames_in(h, b).len() as int), id, h3_read(b, id).0);
    reveal(stream_error);
    let (x, y) = (read_bytes(h, b, id), read_bytes(h, a, id));
    if h3_read(a, id) != h3_read(b, id) {
        assert(a.last() is Read && a.last()->Read_id == id);
        assert(frames_in(h, a) =~= frames_in(h, b));
        assert(y.take(x.len() as int) =~= x);
        assert(x.is_prefix_of(y));
        lemma_error_more(x, y, false, h3_read(a, id).1);
    } else {
        assert(x == y);
    }
}

/// And over a life's.
#[verifier::spinoff_prover]
proof fn lemma_error_stays(h: Seq<Ev>, a: Seq<Act>, n: int, id: u64)
    requires
        reads_well(h, a),
        0 <= n <= a.len(),
        stream_error(h, a.take(n), id),
    ensures
        stream_error(h, a, id),
    decreases a.len() - n,
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        let b = a.take(n + 1);
        lemma_well_cut(h, a, n + 1);
        assert(b.drop_last() =~= a.take(n));
        lemma_error_act(h, b, id);
        lemma_error_stays(h, a, n + 1, id);
    }
}

/// Acts that read nothing find no error that was not there.
#[verifier::spinoff_prover]
proof fn lemma_error_before(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        reads_well(h, a),
        unsaid(a, b),
        stream_error(h, b, id),
    ensures
        stream_error(h, a, id),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(unsaid(a, c)) by {
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
                assert(b[i] == a[i]);
            }
            assert forall|i: int| a.len() <= i < c.len() implies !is_said(#[trigger] c[i]) by {
                assert(b[i] == c[i]);
            }
        }
        lemma_unsaid_got(h, a, c, id);
        lemma_unsaid_read(a, b, id);
        lemma_unsaid_read(a, c, id);
        lemma_frames_push(h, b);
        lemma_more_bytes(frames_in(h, c), frames_in(h, b).skip(frames_in(h, c).len() as int), id, h3_read(c, id).0);
        assert(stream_error(h, c, id)) by { reveal(stream_error) }
        lemma_error_before(h, a, c, id);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unsaid_got(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        reads_well(h, a),
        unsaid(a, b),
    ensures
        h3_read(b, id).0 <= bytes_in(frames_in(h, b), id).len(),
{
    assert(reads_well(h, b)) by {
        reveal(reads_well);
        assert forall|i: int| 0 <= i < b.len() implies #[trigger] read_well(h, b, i) by {
            if i < a.len() {
                assert(b[i] == a[i]);
                assert(read_well(h, a, i));
                assert(b.take(i) =~= a.take(i)) by {
                    assert forall|k: int| 0 <= k < i implies b[k] == a[k] by {}
                }
            } else {
                assert(!is_said(b[i]));
            }
        }
    }
    lemma_read_got(h, b, id);
}

/// The history does not matter.
proof fn lemma_error_any(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, id: u64)
    ensures
        stream_error(h2, a, id) == stream_error(h, a, id),
{
    lemma_same_bytes(h, h2, a, id);
    reveal(stream_error);
}

/// Nothing read is no error.
proof fn lemma_none_read(h: Seq<Ev>, id: u64)
    ensures
        !stream_error(h, Seq::empty(), id),
{
    reveal(stream_error);
    let b = read_bytes(h, Seq::empty(), id);
    assert(b.len() == 0);
    assert(h3::frame::rfc_frame_header(b) is None);
}

// =====================================================================================================================
// One step of a connection
// =====================================================================================================================

/// HTTP/3 of the open connection `p` has read an error on request stream `id`, with nothing written there: nothing ever is.
#[verifier::spinoff_prover]
proof fn lemma_error_silent(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecQuicServer, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, p),
        held(q),
        went_on(p, q),
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        stream_error(h, l.acts, id),
        !was_replied(l.acts, id),
    ensures
        !out_of(q).contains_key(id),
{
    hide(rfc_request_stream);
    assert(p.h3s.conn.v_phase_spec() is Open) by {
        reveal(went_on);
        lemma_open_before(p, q);
    }
    assert(p.h3s.v_heard(id) == read_bytes(h, l.acts, id) && says_of(l.acts, p, id) && held(p)) by {
        reveal(known);
        lemma_open_heard(h, cfg, l, p, id);
        reveal(h3_at);
    }
    lemma_out_of(p);
    lemma_out_of(q);
    assert(rfc_request_stream(p.h3s.v_heard(id), h3s_read(p.h3s, id).1).1 is Some) by { reveal(stream_error) }
    lemma_none_written(p, q, id);
}

/// ... of the connections alone.
#[verifier::spinoff_prover]
proof fn lemma_none_written(p: SpecQuicServer, q: SpecQuicServer, id: u64)
    requires
        held(p),
        held(q),
        went_on(p, q),
        p.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        p.h3s.v_emitted(id).len() == 0,
        rfc_request_stream(p.h3s.v_heard(id), h3s_read(p.h3s, id).1).1 is Some,
    ensures
        q.h3s.v_emitted(id).len() == 0,
{
    hide(rfc_request_stream);
    hide(own_answer);
    assert(quictls::talked::began_one(p.h3s, q.h3s, id) && crate::reads::read_kept(p, q, id)) by { reveal(went_on) }
    if p.h3s.h3.v_req_answerable(id) {
        lemma_answerable_fine(p, id);
    } else if q.h3s.v_emitted(id).len() > 0 {
        lemma_heard_len(p, id);
        lemma_heard_len(q, id);
        lemma_own_new(p.h3s.v_heard(id), q.h3s.v_heard(id), h3s_read(p.h3s, id).1, q.h3s.v_emitted(id));
    }
}

/// The request h3 lets the application answer holds no error.
#[verifier::spinoff_prover]
proof fn lemma_answerable_fine(p: SpecQuicServer, id: u64)
    requires
        held(p),
        p.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        p.h3s.h3.v_req_answerable(id),
    ensures
        rfc_request_stream(p.h3s.v_heard(id), h3s_read(p.h3s, id).1).1 is None,
{
    hide(rfc_request_stream);
    let v = p.h3s;
    reveal(held);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(v.conn);
    assert(quic::h3s_heard::heard_read(v, id)) by { reveal(quic::h3s_heard::h3s_heard_ok) }
    lemma_heard_len(p, id);
    if let Some(s) = v.conn.streams.streams {
        assert(quic::h3s_rxall::h3s_read_on(v, s, id)) by { reveal(quic::h3s_rxall::h3s_rx_ok) }
        assert(quic::h3s_rxall::open_fits(v.h3, fed_of(v, id), id));
    } else {
        assert(v.v_heard(id) =~= Seq::<u8>::empty());
        reveal(rfc_request_stream);
        assert(h3::frame::rfc_frame_header(v.v_heard(id)) is None);
    }
}

proof fn lemma_heard_len(p: SpecQuicServer, id: u64)
    requires
        held(p),
        p.h3s.conn.v_phase_spec() is Open,
    ensures
        p.h3s.v_heard(id).len() == h3s_read(p.h3s, id).0,
{
    reveal(held);
    assert(quic::h3s_heard::heard_read(p.h3s, id)) by { reveal(quic::h3s_heard::h3s_heard_ok) }
}

/// Bytes that end in an error ask h3 for no answer that they did not ask for before.
#[verifier::spinoff_prover]
proof fn lemma_own_new(b: Seq<u8>, c: Seq<u8>, fin: bool, w: Seq<u8>)
    requires
        rfc_request_stream(b, fin).1 is Some,
        b.is_prefix_of(c),
        fin ==> c.len() == b.len(),
        rfc_own_status(b) is None,
    ensures
        !own_answer(c, w),
{
    hide(rfc_request_stream);
    reveal(rfc_own_status);
    if fin {
        assert(c.take(b.len() as int) =~= c);
    } else {
        lemma_error_more(b, c, false, false);
    }
}

// =====================================================================================================================
// The lives
// =====================================================================================================================

/// Each answer of the life comes for a request in whose bytes no clock read had found an error.
#[verifier::opaque]
pub open spec fn replies_timely(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] reply_timely(h, l, i)
}

pub open spec fn reply_timely(h: Seq<Ev>, l: Life, i: int) -> bool {
    l.acts[i] matches Act::Reply { id } ==> !error_known(h, l.acts.take(i), id)
}

#[verifier::opaque]
pub open spec fn all_timely(s: SpecServer, w: World) -> bool {
    forall|j: int| 0 <= j < w.ls.len() ==> replies_timely(s.hist, #[trigger] w.ls[j])
}

/// The acts there were.
#[verifier::spinoff_prover]
proof fn lemma_timely_keeps(h: Seq<Ev>, h2: Seq<Ev>, l: Life, m: Life, i: int)
    requires
        replies_timely(h, l),
        l.acts.is_prefix_of(m.acts),
        0 <= i < l.acts.len(),
    ensures
        reply_timely(h2, m, i),
{
    reveal(replies_timely);
    assert(reply_timely(h, l, i));
    assert(m.acts.take(l.acts.len() as int)[i] == m.acts[i]);
    assert(m.acts.take(i) =~= l.acts.take(i)) by {
        assert forall|k: int| 0 <= k < i implies m.acts[k] == l.acts[k] by {
            assert(m.acts.take(l.acts.len() as int)[k] == m.acts[k]);
        }
    }
    if let Act::Reply { id } = m.acts[i] {
        reveal(error_known);
        if error_known(h2, m.acts.take(i), id) {
            let a = l.acts.take(i);
            let n = choose|n: int| 0 <= n < a.len() && #[trigger] a[n] is Tick && stream_error(h2, a.take(n), id);
            lemma_error_any(h, h2, a.take(n), id);
            assert(a[n] is Tick);
        }
    }
}

/// An error known after a unit's first acts `b`, and before act `n`, was there before the unit.
#[verifier::spinoff_prover]
proof fn lemma_known_before(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: Seq<Act>, n: int, id: u64)
    requires
        reads_well(h, a),
        unsaid(a, b),
        b.is_prefix_of(c),
        forall|i: int| b.len() <= i < c.len() ==> !(#[trigger] c[i] is Tick),
        0 <= n <= c.len(),
        error_known(h, c.take(n), id),
    ensures
        stream_error(h, a, id),
{
    reveal(error_known);
    let d = c.take(n);
    let m = choose|m: int| 0 <= m < d.len() && #[trigger] d[m] is Tick && stream_error(h, d.take(m), id);
    assert(c[m] is Tick);
    assert(m < b.len());
    let e = d.take(m);
    assert(e =~= b.take(m)) by {
        assert forall|k: int| 0 <= k < m implies e[k] == b.take(m)[k] by {
            assert(c.take(b.len() as int)[k] == c[k]);
        }
    }
    if m <= a.len() {
        assert(e =~= a.take(m)) by {
            assert forall|k: int| 0 <= k < m implies b[k] == a[k] by {}
        }
        lemma_error_stays(h, a, m, id);
    } else {
        assert(unsaid(a, e)) by {
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] e[i] == a[i] by {
                assert(b[i] == a[i]);
            }
            assert forall|i: int| a.len() <= i < e.len() implies !is_said(#[trigger] e[i]) by {
                assert(b[i] == e[i]);
            }
        }
        lemma_error_before(h, a, e, id);
    }
}

/// An answer that a unit added to life `j`.
#[verifier::spinoff_prover]
proof fn lemma_new_timely(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, j: int, n: int)
    requires
        step_known(old, u, new, w, g),
        0 <= j < g.ls.len(),
        acts_before(w, j).len() <= n < g.ls[j].acts.len(),
        g.ls[j].acts[n] is Reply,
        reads_well(new.hist, g.ls[j].acts),
    ensures
        reply_timely(new.hist, g.ls[j], n),
{
    reveal(step_known);
    let w2 = acts_next(old, u, new, w);
    let (id, a, z) = (g.ls[j].acts[n]->Reply_id, acts_before(w, j), g.ls[j].acts);
    lemma_world_facts(old, u, new, w, w2);
    lemma_before_well(old, w, j);
    reveal(filled_from);
    let b = lemma_life_moved(old, u, new, w, w2, j);
    lemma_life_said(old, u, new, w, w2, j);
    if n < b.len() {
        assert(!is_said(b[n]));
        assert(z[n] == b[n]);
    }
    let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
    lemma_who_in(new, w2, c);
    lemma_who_in(old, w, c);
    lemma_who_on(w, w2, c);
    lemma_known_at(new, g, c);
    let q = new.slots[c].q;
    assert(z == b + said_acts(conn_in(old, c), q, b, taken_up(old, u, new)));
    lemma_open_answers(conn_in(old, c), q, b, taken_up(old, u, new), n - b.len());
    if error_known(new.hist, z.take(n), id) {
        lemma_said_kind(conn_in(old, c), q, b, taken_up(old, u, new));
        assert forall|i: int| b.len() <= i < z.len() implies !(#[trigger] z[i] is Tick) by {
            assert(is_said(said_acts(conn_in(old, c), q, b, taken_up(old, u, new))[i - b.len()]));
        }
        assert(z.take(b.len() as int) =~= b);
        lemma_well_any(old.hist, new.hist, a);
        lemma_known_before(new.hist, a, b, z, n, id);
        lemma_error_any(old.hist, new.hist, a, id);
        if j < w.ls.len() {
            lemma_known_at(old, w, c);
            lemma_conns_at(old, u, new, c);
            lemma_first_answer(new.hist, a, b, z, n);
            lemma_answer_out(new.hist, new.cfg, g.ls[j], q, n);
            lemma_error_silent(old.hist, old.cfg, w.ls[j], old.slots[c].q, q, id);
        } else {
            lemma_none_read(old.hist, id);
        }
    }
}

/// Only an open connection answers.
proof fn lemma_open_answers(p0: Option<SpecQuicServer>, q: SpecQuicServer, b: Seq<Act>, at: Option<(int, Seq<u8>)>, i: int)
    requires
        0 <= i < said_acts(p0, q, b, at).len(),
        said_acts(p0, q, b, at)[i] is Reply,
    ensures
        q.h3s.conn.v_phase_spec() is Open,
{
    if !(q.h3s.conn.v_phase_spec() is Open) {
        lemma_reads_kind(read_last(p0, q), b, all_ids());
    }
}

proof fn lemma_well_any(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>)
    requires
        reads_well(h, a),
    ensures
        reads_well(h2, a),
{
    assert(unsaid(a, a));
    lemma_well_more(h, h2, a, a);
}

/// Each request is answered once, so not before.
proof fn lemma_first_answer(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, z: Seq<Act>, n: int)
    requires
        reads_well(h, z),
        unsaid(a, b),
        b.is_prefix_of(z),
        b.len() <= n < z.len(),
        z[n] is Reply,
    ensures
        !was_replied(a, z[n]->Reply_id),
        z[n]->Reply_id % 4 == 0,
{
    let id = z[n]->Reply_id;
    assert(read_well(h, z, n)) by { reveal(reads_well) }
    if was_replied(a, id) {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Reply { id });
        assert(b[i] == a[i]);
        assert(z.take(b.len() as int)[i] == z[i]);
        assert(z.take(n)[i] == (Act::Reply { id }));
    }
}

/// What was answered on an open connection was written.
proof fn lemma_answer_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: int)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        0 <= n < l.acts.len(),
        l.acts[n] is Reply,
        l.acts[n]->Reply_id % 4 == 0,
    ensures
        out_of(q).contains_key(l.acts[n]->Reply_id),
{
    let id = l.acts[n]->Reply_id;
    reveal(known);
    assert(says_of(l.acts, q, id)) by { reveal(h3_at) }
    assert(l.acts[n] == (Act::Reply { id }));
}

/// One step of a run.
#[verifier::spinoff_prover]
proof fn lemma_timely_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        all_timely(run[i], led_of(run, units, i).0),
    ensures
        all_timely(run[i + 1], led_of(run, units, i + 1).0),
{
    let (w, g) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_step_known(h, cfg, run, units, i);
    lemma_h3_upto(h, cfg, run, units, i + 1);
    assert forall|j: int| 0 <= j < g.ls.len() implies replies_timely(run[i + 1].hist, #[trigger] g.ls[j]) by {
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], g.ls[j]));
            assert(replies_timely(run[i].hist, w.ls[j])) by { reveal(all_timely) }
        }
        assert(reads_well(run[i + 1].hist, g.ls[j].acts)) by { reveal(h3_told) }
        assert forall|n: int| 0 <= n < g.ls[j].acts.len() implies #[trigger] reply_timely(run[i + 1].hist, g.ls[j], n) by {
            if n < acts_before(w, j).len() {
                lemma_timely_keeps(run[i].hist, run[i + 1].hist, w.ls[j], g.ls[j], n);
            } else if g.ls[j].acts[n] is Reply {
                lemma_new_timely(run[i], units[i], run[i + 1], w, g, j, n);
            }
        }
        reveal(replies_timely);
    }
    reveal(all_timely);
}

/// At every view of a run.
#[verifier::spinoff_prover]
proof fn lemma_timely_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_timely(run[k], led_of(run, units, k).0),
    decreases k,
{
    if k == 0 {
        reveal(all_timely);
    } else {
        lemma_timely_upto(h, cfg, run, units, k - 1);
        lemma_timely_step(h, cfg, run, units, k - 1);
    }
}

/// Of every life of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_replies_timely(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        replies_timely(h, ls[j]),
{
    let n = units.len() as int;
    let (s, w) = (run[n], led_of(run, units, n).0);
    assert(ls == w.ls) by { reveal(lives_are) }
    lemma_timely_upto(h, cfg, run, units, n);
    let l = ls[j];
    assert(replies_timely(s.hist, l)) by { reveal(all_timely) }
    assert(l.acts.is_prefix_of(l.acts)) by { assert(l.acts.take(l.acts.len() as int) =~= l.acts) }
    assert forall|i: int| 0 <= i < l.acts.len() implies #[trigger] reply_timely(h, l, i) by {
        lemma_timely_keeps(s.hist, h, l, l, i);
    }
    reveal(replies_timely);
}

// =====================================================================================================================
// With recovery's acts among them
// =====================================================================================================================

#[verifier::spinoff_prover]
pub proof fn lemma_timely_whole(h: Seq<Ev>, l: Life, m: Life)
    requires
        crate::strip::same_life(l, m),
        replies_timely(h, l),
    ensures
        replies_timely(h, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies #[trigger] reply_timely(h, m, i) by {
        if m.acts[i] is Reply {
            lemma_timely_one(h, l, m, i);
        }
    }
    reveal(replies_timely);
}

#[verifier::spinoff_prover]
proof fn lemma_timely_one(h: Seq<Ev>, l: Life, m: Life, i: int)
    requires
        crate::strip::same_life(l, m),
        replies_timely(h, l),
        0 <= i < m.acts.len(),
        m.acts[i] is Reply,
    ensures
        reply_timely(h, m, i),
{
    let id = m.acts[i]->Reply_id;
    let n = lemma_reply_place(l, m, i);
    assert(reply_timely(h, l, n)) by { reveal(replies_timely) }
    if error_known(h, m.acts.take(i), id) {
        lemma_known_blind(h, m.acts.take(i), l.acts.take(n), id);
    }
}

proof fn lemma_reply_place(l: Life, m: Life, i: int) -> (n: int)
    requires
        crate::strip::same_life(l, m),
        0 <= i < m.acts.len(),
        m.acts[i] is Reply,
    ensures
        0 <= n < l.acts.len(),
        l.acts[n] == m.acts[i],
        crate::strip::strip(l.acts.take(n)) == crate::strip::strip(m.acts.take(i)),
        crate::strip::starts(l.acts.take(n)),
        crate::strip::starts(m.acts.take(i)),
{
    reveal(crate::strip::same_life);
    crate::strip::lemma_place(l.acts, m.acts, i)
}

#[verifier::spinoff_prover]
proof fn lemma_known_blind(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        crate::strip::strip(a) == crate::strip::strip(b),
        crate::strip::starts(a),
        crate::strip::starts(b),
        error_known(h, a, id),
    ensures
        error_known(h, b, id),
{
    reveal(error_known);
    let n = choose|n: int| 0 <= n < a.len() && #[trigger] a[n] is Tick && stream_error(h, a.take(n), id);
    let y = crate::strip::lemma_place(b, a, n);
    assert(b[y] is Tick);
    crate::home_replies::lemma_same_read(h, a.take(n), b.take(y), id);
}

} // verus!
