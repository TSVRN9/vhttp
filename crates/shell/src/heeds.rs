//! D2 for the client's request streams (RFC 9114 §4.1, §7), over the server's own lives: of each request, the bytes that the server read
//! while it needed them (`heeded`) hold no connection error while the connection is open (`heeds`). What h3 read of a request holds none,
//! or h3 rejects the stream (quic `h3s_fine::lemma_req_fine`). The bytes heeded are the first of those, and an error in the first bytes of a
//! stream is one in all of them (`h3_req_ends::lemma_bad_on`); of a stream rejected none was needed (`first_read.rs`),
//! for a GOAWAY that the life wrote turns it away (`parted::lemma_kept_out`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closed_h3::*;
use crate::credit::sends_from;
use crate::early::*;
use crate::exact::*;
use crate::first_read::*;
use crate::h3_run::bare;
use crate::h3_run::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::parted::{lemma_kept_out, lemma_slot_wrote, lemma_view, lemma_wrote_outs, wrote_on, wrote_these};
use crate::quiet_h3::{quiet, quiet_on};
use crate::theorem::*;
use crate::wrote::*;
use h3::api_spec::h3_req_ends::{lemma_bad_on, lemma_empty_fine, req_bad};
use quic::h3s_cut::{read_of, read_upto};
use quic::h3s_rxall::h3s_read;
use quic::route::ConnId;
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::qsg::got::*;

verus! {

/// What the server heeded of request stream `x` by the acts `a` is no connection error, by the GOAWAYs of any life that `l` grows to.
#[verifier::opaque]
pub open spec fn heeds(h: Seq<Ev>, l: Life, a: Seq<Act>) -> bool {
    forall|m: Life, x: u64| x % 4 == 0 && wrote_on(l, m) ==> !#[trigger] request_ends(h, m, a, x)
}

/// What `l` wrote is the start of what `m` did, and that of what `n` did.
pub proof fn lemma_wrote_trans(l: Life, m: Life, n: Life)
    requires
        wrote_on(m, n),
        l.out.contains_key(3) ==> m.out.contains_key(3) && l.out[3].is_prefix_of(m.out[3]),
    ensures
        wrote_on(l, n),
{
    if l.out.contains_key(3) {
        let k = l.out[3].len() as int;
        assert(n.out[3].take(k) =~= m.out[3].take(k)) by {
            assert(m.out[3] =~= n.out[3].take(m.out[3].len() as int));
        }
        assert(l.out[3] =~= n.out[3].take(k));
    }
}

/// It holds of a life that `l` grew to.
pub proof fn lemma_heeds_grows(h: Seq<Ev>, l: Life, m: Life, a: Seq<Act>)
    requires
        heeds(h, l, a),
        l.out.contains_key(3) ==> m.out.contains_key(3) && l.out[3].is_prefix_of(m.out[3]),
    ensures
        heeds(h, m, a),
{
    reveal(heeds);
    assert forall|n: Life, x: u64| x % 4 == 0 && wrote_on(m, n) implies !#[trigger] request_ends(h, n, a, x) by {
        lemma_wrote_trans(l, m, n);
    }
}

/// What was heeded is the first of what was read, and its end is that of all of it.
proof fn lemma_heeded_within(h: Seq<Ev>, h1: Seq<Ev>, l: Life, a: Seq<Act>, x: u64)
    requires
        reads_well(h1, a),
    ensures
        heeded(h, l, a, x).0 <= h3_read(a, x).0,
        heeded(h, l, a, x).1 ==> heeded(h, l, a, x) == h3_read(a, x),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert(reads_well(h1, b)) by {
            reveal(reads_well);
            assert forall|i: int| 0 <= i < b.len() implies #[trigger] read_well(h1, b, i) by {
                assert(b.take(i) =~= a.take(i));
                assert(read_well(h1, a, i));
            }
        }
        lemma_heeded_within(h, h1, l, b, x);
        assert(read_well(h1, a, a.len() - 1)) by { reveal(reads_well) }
        assert(a.take(a.len() - 1) =~= b);
    }
}

/// The server was asked to stop before anything of stream `x` was read.
pub open spec fn late_first(h: Seq<Ev>, a: Seq<Act>, x: u64) -> bool {
    exists|n: int| 0 <= n <= a.len() && (last_tick(#[trigger] a.take(n)) matches Some(t) && stopped(h, t)) && h3_read(a.take(n), x).0 == 0
}

proof fn lemma_late_on(h: Seq<Ev>, a: Seq<Act>, x: u64)
    requires
        a.len() > 0,
        late_first(h, a.drop_last(), x),
    ensures
        late_first(h, a, x),
{
    let b = a.drop_last();
    let n = choose|n: int| 0 <= n <= b.len() && (last_tick(#[trigger] b.take(n)) matches Some(t) && stopped(h, t)) && h3_read(b.take(n), x).0 == 0;
    assert(a.take(n) =~= b.take(n));
}

/// Nothing is heeded of a stream first read after the stop.
#[verifier::spinoff_prover]
proof fn lemma_late_unheeded(h: Seq<Ev>, l: Life, a: Seq<Act>, x: u64)
    requires
        late_only(h, a, x),
        kept_out_by(l, x),
    ensures
        heeded(h, l, a, x).0 == 0,
        h3_read(a, x).0 > 0 ==> late_first(h, a, x),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert(late_only(h, b, x)) by {
            reveal(late_only);
            assert forall|n: int| 0 <= n <= b.len() && h3_read(#[trigger] b.take(n), x).0 > 0 implies (last_tick(b.take(n)) matches Some(t) && stopped(h, t)) by {
                assert(a.take(n) =~= b.take(n));
            }
        }
        lemma_late_unheeded(h, l, b, x);
        if h3_read(a, x).0 > 0 {
            if h3_read(b, x).0 == 0 {
                assert(a.take(a.len() as int) =~= a);
                assert(last_tick(a) matches Some(t) && stopped(h, t)) by {
                    reveal(late_only);
                    assert(h3_read(a.take(a.len() as int), x).0 > 0);
                }
                assert(a.last() is Read);
                assert(b.take(b.len() as int) =~= b);
                assert(last_tick(b.take(b.len() as int)) == last_tick(a));
                assert(late_first(h, b, x));
            }
            lemma_late_on(h, a, x);
            assert(unneeded(h, l, b, x));
        }
    }
}

/// From what was read of the stream to what was heeded of it.
#[verifier::spinoff_prover]
proof fn lemma_heeded_fine(h: Seq<Ev>, h1: Seq<Ev>, l: Life, a: Seq<Act>, x: u64)
    requires
        reads_well(h1, a),
        h3_read(a, x).0 <= bytes_in(frames_in(h, a), x).len(),
        late_only(h, a, x) && kept_out_by(l, x) || !req_bad(read_bytes(h, a, x), h3_read(a, x).1),
    ensures
        !request_ends(h, l, a, x),
{
    let r = heeded(h, l, a, x);
    let b = bytes_in(frames_in(h, a), x);
    let n = h3_read(a, x).0;
    assert(!req_bad(b.take(r.0 as int), r.1)) by {
        if late_only(h, a, x) && kept_out_by(l, x) {
            lemma_late_unheeded(h, l, a, x);
            assert(b.take(0) =~= Seq::<u8>::empty());
            lemma_empty_fine(r.1);
        } else {
            lemma_heeded_within(h, h1, l, a, x);
            if !r.1 {
                let d = b.subrange(r.0 as int, n as int);
                assert(b.take(r.0 as int) + d =~= b.take(n as int));
                lemma_bad_on(b.take(r.0 as int), d, h3_read(a, x).1);
            }
        }
    }
    reveal(req_bad);
}

/// Of the life that an open connection leads.
#[verifier::spinoff_prover]
proof fn lemma_open_heeds(h: Seq<Ev>, h1: Seq<Ev>, l: Life, q: SpecQuicServer)
    requires
        q.h3s.conn.v_phase_spec() is Open,
        quic::h3_server_api::h3s_held_ok(q.h3s),
        h3_at(l.acts, q),
        streams_took_log(q.h3s.conn, q.log),
        quiet(q.log, l.acts),
        norm(raw(h, l.acts)) == norm(q.log),
        reads_well(h1, l.acts),
        taken_early(h, l, q),
        taken_first(l.acts, q),
        q.h3s.h3.v_goaways().len() > 0 ==> wrote_these(l, q.h3s.h3.v_goaways()),
    ensures
        heeds(h, l, l.acts),
{
    let a = l.acts;
    let fs = got_frames(q.log, 0);
    lemma_bare_frames(h, a);
    lemma_norm_frames(raw(h, a));
    lemma_norm_frames(q.log);
    assert(fs == bare(frames_in(h, a)));
    assert forall|m: Life, x: u64| x % 4 == 0 && wrote_on(l, m) implies !#[trigger] request_ends(h, m, a, x) by {
        assert(says_of(a, q, x)) by { reveal(h3_at) }
        lemma_log_read(q, x);
        assert(quiet_on(q.log, a, x)) by { reveal(quiet) }
        lemma_read_same(h, a, fs, x);
        assert(read_of(fs, read_by(a))(x) == q.h3s.v_heard(x));
        lemma_bare_chunks(frames_in(h, a), x);
        quic::h3s_fine::lemma_req_fine(q.h3s, x);
        if req_bad(read_bytes(h, a, x), h3_read(a, x).1) {
            assert(!took(q.h3s, x));
            lemma_rejected_late(h, l, q, x);
            lemma_kept_out(l, m, q.h3s.h3.v_goaways(), x);
        }
        lemma_heeded_fine(h, h1, m, a, x);
    }
    reveal(heeds);
}

/// It stays as the life only sends.
#[verifier::spinoff_prover]
pub proof fn lemma_heeds_sends(h: Seq<Ev>, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        sends_from(b, a.len() as int),
    ensures
        heeds(h, l, a) == heeds(h, l, b),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(b[b.len() - 1] is Sent);
        assert(a =~= c.take(a.len() as int));
        assert forall|i: int| a.len() <= i < c.len() implies (#[trigger] c[i]) is Sent by {
            assert(b[i] is Sent);
        }
        lemma_heeds_sends(h, l, a, c);
        lemma_heeds_sent(h, l, c, b);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_heeds_sent(h: Seq<Ev>, l: Life, c: Seq<Act>, b: Seq<Act>)
    requires
        b.len() > 0 && c == b.drop_last() && b.last() is Sent,
    ensures
        heeds(h, l, c) == heeds(h, l, b),
{
    assert(frames_in(h, b) =~= frames_in(h, c));
    assert forall|m: Life, x: u64| #[trigger] request_ends(h, m, b, x) == request_ends(h, m, c, x) by {
        assert(heeded(h, m, b, x) == heeded(h, m, c, x));
    }
    reveal(heeds);
    assert(heeds(h, l, c) ==> heeds(h, l, b));
    assert forall|m: Life, x: u64| x % 4 == 0 && wrote_on(l, m) && heeds(h, l, b) implies !#[trigger] request_ends(h, m, c, x) by {
        assert(request_ends(h, m, b, x) == request_ends(h, m, c, x));
    }
}

/// Then no request stream must end the life.
pub proof fn lemma_heeds_judged(h: Seq<Ev>, l: Life, a: Seq<Act>)
    requires
        heeds(h, l, a),
        wrote_on(l, l),
    ensures
        !req_ends(h, l, a),
{
    reveal(heeds);
}

/// `heeds` of the life that each open connection of a view leads.
#[verifier::opaque]
pub open spec fn opens_heed(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.v_conn_spec().v_phase_spec() is Open ==> heeds(h, w.ls[w.who[c]], w.ls[w.who[c]].acts)
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_opens_heed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        crate::grounds::opens_quiet(run[k], led_of(run, units, k).0),
    ensures
        opens_heed(h, run[k], led_of(run, units, k).0),
{
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_h3_upto(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_early_upto(h, cfg, run, units, k);
    lemma_first_upto(h, cfg, run, units, k);
    lemma_wrote_outs(h, cfg, run, units, k);
    lemma_view(h, cfg, run, units, k);
    assert(slots_held(s)) by { reveal(requests_ok) }
    assert(s.hist.is_prefix_of(h)) by {
        if k < units.len() {
            crate::taken::lemma_prefix(h, cfg, run, units, k);
        } else {
            lemma_hist_end(h, cfg, run, units);
        }
    }
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.v_conn_spec().v_phase_spec() is Open implies heeds(
        h, w.ls[w.who[c]], w.ls[w.who[c]].acts) by {
        lemma_who_in(s, w, c);
        lemma_slot_heeds(h, s, w, c);
    }
    reveal(opens_heed);
}

proof fn lemma_hist_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        run[units.len() as int].hist == h,
{
}

#[verifier::spinoff_prover]
proof fn lemma_slot_heeds(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        h3_told(s, w),
        heard_ok(s, w),
        slots_held(s),
        all_early(h, s, w),
        all_first(s, w),
        crate::grounds::opens_quiet(s, w),
        s.hist.is_prefix_of(h),
        s.slots.contains_key(c) && w.who.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        w.ls[w.who[c]].out == out_of(s.slots[c].q),
        slots_answered(s),
    ensures
        heeds(h, w.ls[w.who[c]], w.ls[w.who[c]].acts),
{
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    assert(h3_at(l.acts, q) && streams_took_log(q.h3s.conn, q.log) && reads_well(s.hist, l.acts)) by {
        reveal(h3_told);
        reveal(slots_logged);
    }
    assert(quic::h3_server_api::h3s_held_ok(q.h3s));
    assert(taken_early(h, l, q)) by { reveal(all_early) }
    assert(taken_first(l.acts, q)) by { reveal(all_first) }
    assert(quiet(q.log, l.acts)) by { reveal(crate::grounds::opens_quiet) }
    assert(slot_told(s.hist, s.cfg, l, q)) by { reveal(heard_ok) }
    lemma_told_idle(s.hist, h, s.cfg.chains, l, l, q.log);
    assert(norm(raw(h, l.acts)) == norm(q.log)) by { reveal(told_by) }
    if q.h3s.h3.v_goaways().len() > 0 {
        lemma_slot_wrote(s, c, l);
    }
    lemma_open_heeds(h, s.hist, l, q);
}

} // verus!
