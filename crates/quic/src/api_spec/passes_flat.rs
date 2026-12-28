//! All the passes over a datagram (`api_spec::passes`) read as one list judged in turn from the connection as the datagram found it: each packet
//! or header in error (`all_from`) was processed, or dropped for a reason of the RFCs by the connection the datagram found and the log the ones
//! before it left (`refusals::dropped_for`), or was in error and ended the connection (RFC 9000 §12.2).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_step::*;
use super::conn_view::SpecConn;
use super::conn_vocab::*;
use super::opened::*;
use super::p4d::*;
#[cfg(verus_keep_ghost)]
use super::p4d_pipe::rx_over;
use super::passes::*;
use super::refusals::*;
use crate::aead::MAX_UDP_PAYLOAD;
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
use crate::datagram::*;
use crate::header::*;
use crate::payload::PacketKind;
use crate::cid::LOCAL_CID_LEN;
use crate::protect::*;
#[cfg(verus_keep_ghost)]
use crate::walk_own::first_id;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{marked_pkts, rx_time};

verus! {

/// What the passes from `off` on are handed, whatever the connection does: each packet or header, and whether it is in error.
pub open spec fn all_from(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat) -> Seq<(SpecPlain, bool)>
    decreases w.d.len() - off,
{
    let r = open_next_kp(w, off, kp, f);
    if off >= w.d.len() || rx_over(kp, f) || !(off < r.4 <= w.d.len()) {
        Seq::empty()
    } else if r.0.len() > 0 {
        seq![(r.0[0], false)] + all_from(w, r.4, r.2, r.3)
    } else if r.1 is Some {
        seq![((r.1->0).1, true)] + all_from(w, r.4, r.2, r.3)
    } else {
        all_from(w, r.4, r.2, r.3)
    }
}

/// The passes from `off` on would run past the integrity limit with something left to open (RFC 9001 §6.6).
pub open spec fn all_over(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat) -> bool
    decreases w.d.len() - off,
{
    let r = open_next_kp(w, off, kp, f);
    off < w.d.len() && (rx_over(kp, f) || off < r.4 <= w.d.len() && all_over(w, r.4, r.2, r.3))
}

/// The packets of `a`, without the marks.
pub open spec fn heads(a: Seq<(SpecPlain, bool)>) -> Seq<SpecPlain> {
    a.map_values(|x: (SpecPlain, bool)| x.0)
}

/// What one datagram's passes did with `ps`, judged in turn: the log `n` is left with, and each packet not processed behind the first `from`
/// was dropped for a reason, unless it was in error and the connection is ended.
pub open spec fn flat_told(c0: SpecConn, n: SpecConn, path: PathId, len: usize, t: u64, ps: Seq<SpecPlain>, took: Seq<bool>, from: int, bad: Seq<(SpecPlain, bool)>) -> bool {
    &&& took.len() == ps.len()
    &&& n.rx_log == c0.rx_log + marked_pkts(path, t, c0.out_log.len(), ps, took)
    &&& n.out_log == c0.out_log
    &&& forall|i: int| from <= i < ps.len() && (n.v_phase_spec() is Open || !bad[i - from].1) && !#[trigger] took[i] ==> dropped_for(c0, n, path, len, t, ps, took, i)
    &&& forall|i: int| from <= i < ps.len() && bad[i - from].1 ==> !#[trigger] took[i]
}

/// Where the listed packets lie: each at its place in order, opened there or, in error, refused there, to the first packet's connection ID; and
/// short of the integrity limit none that opens there is left out.
pub open spec fn placed_all(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, all: Seq<(SpecPlain, bool)>, offs: Seq<nat>) -> bool {
    &&& offs.len() == all.len()
    &&& forall|i: int| 0 <= i < all.len() ==> off <= #[trigger] offs[i] < w.d.len()
    &&& forall|i: int, j: int| 0 <= i < j < offs.len() ==> #[trigger] offs[i] < #[trigger] offs[j]
    &&& forall|i: int| 0 <= i < all.len() ==> first_id(w.d, (#[trigger] all[i]).0.dcid) && if all[i].1 {
        exists|c: u64| #[trigger] refused_at(w.d, offs[i], w.keys, kp, w.largest, c, all[i].0)
    } else {
        opened_at(w.d, offs[i], w.keys, kp, w.largest, all[i].0)
    }
}

pub open spec fn none_left(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, offs: Seq<nat>) -> bool {
    forall|x: nat, k: PacketKind| off <= x && #[trigger] opens_at(w.d, x, w.keys, kp, w.largest, k) && !passed_by(w.d, x) ==> offs.contains(x)
}

/// `placed_all` and `none_left` of `all_from`.
#[verifier::spinoff_prover]
pub proof fn lemma_all_placed(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat) -> (offs: Seq<nat>)
    requires
        off < w.d.len() ==> packet_at(w.d, off),
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        placed_all(w, off, kp, all_from(w, off, kp, f), offs),
        !all_over(w, off, kp, f) ==> none_left(w, off, kp, offs),
    decreases w.d.len() - off,
{
    hide(open_next_kp);
    hide(opens_at);
    hide(opened_at);
    hide(refused_at);
    if off >= w.d.len() || rx_over(kp, f) {
        let e = Seq::<nat>::empty();
        assert(all_from(w, off, kp, f).len() == 0);
        if !all_over(w, off, kp, f) {
            assert forall|x: nat, k: PacketKind| off <= x && #[trigger] opens_at(w.d, x, w.keys, kp, w.largest, k) && !passed_by(w.d, x) implies e.contains(x) by {
                lemma_opens_inside(w, x, kp, k);
            }
        }
        return e;
    }
    let r = open_next_kp(w, off, kp, f);
    lemma_open_next(w, off, kp, f);
    let rest = all_from(w, r.4, r.2, r.3);
    let o2 = lemma_all_placed(w, r.4, r.2, r.3);
    if r.4 >= w.d.len() {
        assert(rest.len() == 0);
    }
    assert(r.4 < w.d.len() ==> r.2 == kp);
    assert(placed_all(w, r.4, kp, rest, o2));
    lemma_next_opened(w, off, kp, f);
    let all = all_from(w, off, kp, f);
    let here = r.0.len() > 0 || r.1 is Some;
    let offs = if here { seq![off] + o2 } else { o2 };
    let x0 = if r.0.len() > 0 { (r.0[0], false) } else { ((r.1->0).1, true) };
    assert(all == if here { seq![x0] + rest } else { rest });
    if here {
        lemma_placed_cons(w, off, r.4, kp, x0, rest, o2);
    } else {
        lemma_placed_from(w, off, r.4, kp, rest, o2);
    }
    if !all_over(w, off, kp, f) {
        assert(!all_over(w, r.4, r.2, r.3));
        assert forall|x: nat, k: PacketKind| off <= x && #[trigger] opens_at(w.d, x, w.keys, kp, w.largest, k) && !passed_by(w.d, x) implies offs.contains(x) by {
            lemma_opens_inside(w, x, kp, k);
            if x == off {
                lemma_here_listed(w, off, kp, f, k);
                assert(offs[0] == off);
            } else {
                lemma_beyond(w, off, kp, f, x);
                assert(r.2 == kp);
                assert(o2.contains(x));
                let j = choose|j: int| 0 <= j < o2.len() && o2[j] == x;
                if here {
                    assert(offs[j + 1] == x);
                }
            }
        }
    }
    offs
}

proof fn lemma_opens_inside(w: PassCx, x: nat, kp: Option<SpecKeyPhase>, k: PacketKind)
    requires
        opens_at(w.d, x, w.keys, kp, w.largest, k),
    ensures
        packet_at(w.d, x),
        x < w.d.len(),
{
}

proof fn lemma_here_listed(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat, k: PacketKind)
    requires
        opens_at(w.d, off, w.keys, kp, w.largest, k),
        !passed_by(w.d, off),
        !rx_over(kp, f),
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        ({
            let r = open_next_kp(w, off, kp, f);
            r.0.len() > 0 || r.1 is Some
        }),
{
    hide(opens_at);
    lemma_opens_inside(w, off, kp, k);
    super::walk_order::lemma_here(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
}

/// A packet behind the one at `off` begins where the next does, or behind it.
proof fn lemma_beyond(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat, x: nat)
    requires
        packet_at(w.d, off),
        packet_at(w.d, x),
        off < x,
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        open_next_kp(w, off, kp, f).4 <= x,
        open_next_kp(w, off, kp, f).4 < w.d.len(),
        open_next_kp(w, off, kp, f).2 == kp,
{
    lemma_open_next(w, off, kp, f);
    lemma_unprotect_is(w.d, off, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    lemma_next_at(w.d, off, x);
    lemma_after_bounds(w.d, off);
}

proof fn lemma_placed_cons(w: PassCx, off: nat, next: nat, kp: Option<SpecKeyPhase>, x: (SpecPlain, bool), rest: Seq<(SpecPlain, bool)>, o2: Seq<nat>)
    requires
        placed_all(w, next, kp, rest, o2),
        off < next,
        off < w.d.len(),
        first_id(w.d, x.0.dcid),
        if x.1 {
            exists|c: u64| #[trigger] refused_at(w.d, off, w.keys, kp, w.largest, c, x.0)
        } else {
            opened_at(w.d, off, w.keys, kp, w.largest, x.0)
        },
    ensures
        placed_all(w, off, kp, seq![x] + rest, seq![off] + o2),
{
    let (all, offs) = (seq![x] + rest, seq![off] + o2);
    assert forall|i: int| 0 <= i < all.len() implies off <= #[trigger] offs[i] < w.d.len() by {
        if i > 0 {
            assert(offs[i] == o2[i - 1]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < offs.len() implies #[trigger] offs[i] < #[trigger] offs[j] by {
        assert(offs[j] == o2[j - 1]);
        if i > 0 {
            assert(offs[i] == o2[i - 1]);
        }
    }
    assert forall|i: int| 0 <= i < all.len() implies first_id(w.d, (#[trigger] all[i]).0.dcid) && if all[i].1 {
        exists|c: u64| #[trigger] refused_at(w.d, offs[i], w.keys, kp, w.largest, c, all[i].0)
    } else {
        opened_at(w.d, offs[i], w.keys, kp, w.largest, all[i].0)
    } by {
        if i > 0 {
            assert(all[i] == rest[i - 1] && offs[i] == o2[i - 1]);
        } else {
            assert(all[0] == x && offs[0] == off);
        }
    }
}

proof fn lemma_placed_from(w: PassCx, off: nat, next: nat, kp: Option<SpecKeyPhase>, rest: Seq<(SpecPlain, bool)>, o2: Seq<nat>)
    requires
        placed_all(w, next, kp, rest, o2),
        off <= next,
    ensures
        placed_all(w, off, kp, rest, o2),
{
    assert forall|i: int| 0 <= i < rest.len() implies off <= #[trigger] o2[i] < w.d.len() by {}
}

/// The passes from `off` on, the connection open and `ps` judged so far: all that follows, up to where they stop.
#[verifier::spinoff_prover]
pub proof fn lemma_flat(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>) -> (r: (Seq<SpecPlain>, Seq<bool>))
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        m.v_phase_spec() is Open,
        conn_inv(m),
        so_far(c0, w.path, rx_time(c0, w.now), ps, took, m),
        rx_time(m, w.now) == rx_time(c0, w.now),
        ps.len() > 0,
        first_id(w.d, ps[0].dcid),
        off > 0,
        off < w.d.len() ==> packet_at(w.d, off) && w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        ({
            let t = rx_time(c0, w.now);
            let all = all_from(w, off, kp, f);
            let k = r.0.len() - ps.len();
            &&& 0 <= k <= all.len()
            &&& r.0 == ps + heads(all.take(k))
            &&& r.1.take(ps.len() as int) == took
            &&& flat_told(c0, n, w.path, w.d.len() as usize, t, r.0, r.1, ps.len() as int, all.take(k))
            &&& n.v_phase_spec() is Open && !all_over(w, off, kp, f) ==> k == all.len()
        }),
    decreases w.d.len() - off,
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(open_next_kp);
    hide(passes);
    hide(all_from);
    hide(flat_told);
    let t = rx_time(c0, w.now);
    let len = w.d.len() as usize;
    lemma_so_far_logs(c0, w.path, t, ps, took, m);
    assert(took.take(ps.len() as int) =~= took);
    if !(off < w.d.len() && !rx_over(kp, f)) {
        assert(off < w.d.len() ==> all_over(w, off, kp, f));
        lemma_flat_stop(c0, w, m, off, kp, f, n, kp1, f1, ps, took);
        return (ps, took);
    }
    let o = open_next_kp(w, off, kp, f);
    let b = lemma_flat_unroll(w, m, off, kp, f, n, kp1, f1);
    let rest = all_from(w, o.4, o.2, o.3);
    if o.0.len() == 0 && o.1 is None {
        return lemma_flat(c0, w, m, o.4, o.2, o.3, n, kp1, f1, ps, took);
    }
    let all = all_from(w, off, kp, f);
    let (qs, tk, x) = lemma_flat_one(c0, w, m, b, off, kp, f, ps, took);
    assert(all =~= seq![x] + rest);
    if !(b.v_phase_spec() is Open) {
        lemma_flat_ended(w, b, o.4, o.2, o.3, n, kp1, f1);
        lemma_flat_last(c0, n, w.path, len, t, ps, took, qs, tk, x, all);
        return (qs, tk);
    }
    assert(rx_time(b, w.now) == t) by {
        lemma_pass_clock(m, b, w.path, len, o.0, o.1, w.now, w.rand);
    }
    assert(qs[0] == ps[0]);
    let r = lemma_flat(c0, w, b, o.4, o.2, o.3, n, kp1, f1, qs, tk);
    lemma_flat_join(c0, n, w.path, len, t, ps, took, qs, tk, x, r.0, r.1, rest, all);
    r
}

/// The pass at `off`, judged.
proof fn lemma_flat_one(c0: SpecConn, w: PassCx, m: SpecConn, b: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    -> (r: (Seq<SpecPlain>, Seq<bool>, (SpecPlain, bool)))
    requires
        ({
            let o = open_next_kp(w, off, kp, f);
            &&& o.0.len() > 0 || o.1 is Some
            &&& o.0.len() <= 1
            &&& o.1 is Some ==> o.0.len() == 0
            &&& conn_step_pass(m, b, w.path, w.d.len() as usize, o.0, o.1, w.now, w.rand, false)
        }),
        conn_inv(m),
        conn_inv(b),
        m.v_phase_spec() is Open,
        so_far(c0, w.path, rx_time(c0, w.now), ps, took, m),
        rx_time(m, w.now) == rx_time(c0, w.now),
        ps.len() > 0,
        first_id(w.d, ps[0].dcid),
        off > 0,
        packet_at(w.d, off),
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        ({
            let o = open_next_kp(w, off, kp, f);
            let t = rx_time(c0, w.now);
            &&& r.2 == (if o.0.len() > 0 { (o.0[0], false) } else { ((o.1->0).1, true) })
            &&& r.0 == ps.push(r.2.0)
            &&& r.1.len() == r.0.len()
            &&& r.1.take(ps.len() as int) == took
            &&& r.2.1 ==> !r.1.last()
            &&& b.rx_log == c0.rx_log + marked_pkts(w.path, t, c0.out_log.len(), r.0, r.1)
            &&& b.out_log == c0.out_log
            &&& !r.1.last() && (b.v_phase_spec() is Open || !r.2.1) ==> dropped_open(c0, w.path, w.d.len() as usize, t, r.0, r.1, ps.len() as int)
            &&& b.v_phase_spec() is Open ==> so_far(c0, w.path, t, r.0, r.1, b)
        }),
{
    hide(open_next_kp);
    hide(conn_step_pass);
    hide(conn_inv);
    let o = open_next_kp(w, off, kp, f);
    lemma_next_opened(w, off, kp, f);
    lemma_walk_wf(w.d, w.keys, kp, w.largest, o.0, o.1);
    lemma_head_there(w.d, off);
    lemma_next_ids(w, off, kp, f, ps[0].dcid);
    assert forall|i: int| 0 <= i < o.0.len() implies plain_wf(#[trigger] o.0[i]) && o.0[i].dcid == ps[0].dcid by {
        assert(i == 0);
    }
    lemma_flat_step(c0, w, m, b, w.d.len() as usize, rx_time(c0, w.now), o.0, o.1, ps, took)
}

/// No pass is left.
proof fn lemma_flat_stop(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        !(off < w.d.len() && !rx_over(kp, f)),
        so_far(c0, w.path, rx_time(c0, w.now), ps, took, m),
    ensures
        ({
            let all = all_from(w, off, kp, f);
            &&& all.len() == 0
            &&& ps + heads(all.take(0)) == ps
            &&& flat_told(c0, n, w.path, w.d.len() as usize, rx_time(c0, w.now), ps, took, ps.len() as int, all.take(0))
        }),
{
    hide(open_next_kp);
    hide(conn_step_pass);
    hide(conn_inv);
    assert(n == m);
    lemma_so_far_logs(c0, w.path, rx_time(c0, w.now), ps, took, m);
    assert(ps + heads(all_from(w, off, kp, f).take(0)) =~= ps);
}

proof fn lemma_flat_ended(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        !(m.v_phase_spec() is Open),
    ensures
        n == m,
{
    hide(open_next_kp);
    hide(conn_step_pass);
    hide(conn_inv);
    lemma_passes_ended(w, m, off, kp, f, n, kp1, f1);
}

/// The next of the passes, and of the packets.
#[verifier::spinoff_prover]
proof fn lemma_flat_unroll(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat) -> (b: SpecConn)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        m.v_phase_spec() is Open,
        conn_inv(m),
        off < w.d.len() && !rx_over(kp, f),
        off < w.d.len() <= MAX_UDP_PAYLOAD,
        packet_at(w.d, off),
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        ({
            let o = open_next_kp(w, off, kp, f);
            let rest = all_from(w, o.4, o.2, o.3);
            &&& off < o.4 <= w.d.len()
            &&& o.4 < w.d.len() ==> packet_at(w.d, o.4)
            &&& o.0.len() <= 1
            &&& o.1 is Some ==> o.0.len() == 0
            &&& if o.0.len() == 0 && o.1 is None {
                &&& passes(w, m, o.4, o.2, o.3, n, kp1, f1)
                &&& all_from(w, off, kp, f) == rest
            } else {
                &&& conn_step_pass(m, b, w.path, w.d.len() as usize, o.0, o.1, w.now, w.rand, false)
                &&& conn_inv(b)
                &&& passes(w, b, o.4, o.2, o.3, n, kp1, f1)
                &&& all_from(w, off, kp, f) == seq![if o.0.len() > 0 { (o.0[0], false) } else { ((o.1->0).1, true) }] + rest
            }
        }),
{
    hide(open_next_kp);
    hide(conn_step_pass);
    hide(conn_inv);
    lemma_open_next(w, off, kp, f);
    let o = open_next_kp(w, off, kp, f);
    assert(pass_due(w, m, off, kp, f));
    if o.0.len() == 0 && o.1 is None {
        m
    } else {
        let b = choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, o.4, o.2, o.3, n, kp1, f1);
        b
    }
}

proof fn lemma_pass_clock(m: SpecConn, b: SpecConn, path: PathId, len: usize, qs: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires
        conn_step_pass(m, b, path, len, qs, e, now, rand, false),
    ensures
        rx_time(b, now) == rx_time(m, now),
{
}

/// A packet that begins behind another says there is one at the front.
proof fn lemma_head_there(d: Seq<u8>, off: nat)
    requires
        packet_at(d, off),
        off > 0,
    ensures
        rfc_header(d, LOCAL_CID_LEN as nat) is Some,
{
    if rfc_header(d, LOCAL_CID_LEN as nat) is None {
        let n = choose|n: nat| #[trigger] nth_off(d, n) == off;
        lemma_no_head(d, n);
    }
}

proof fn lemma_no_head(d: Seq<u8>, n: nat)
    requires
        rfc_header(d, LOCAL_CID_LEN as nat) is None,
        d.len() > 0,
    ensures
        nth_off(d, n) == 0 || nth_off(d, n) == d.len(),
    decreases n,
{
    assert(d.skip(0) =~= d);
    reveal_with_fuel(nth_off, 2);
    if n > 0 {
        lemma_no_head(d, (n - 1) as nat);
        if nth_off(d, (n - 1) as nat) == d.len() {
            assert(d.skip(d.len() as int) =~= Seq::<u8>::empty());
        }
    }
}

/// What the packet at `off` carries is to the first packet's connection ID.
proof fn lemma_next_ids(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat, c: Seq<u8>)
    requires
        first_id(w.d, c),
        rfc_header(w.d, LOCAL_CID_LEN as nat) is Some,
        ({
            let o = open_next_kp(w, off, kp, f);
            &&& o.0.len() > 0 ==> first_id(w.d, o.0[0].dcid)
            &&& o.1 matches Some((_, h)) ==> first_id(w.d, h.dcid)
        }),
    ensures
        ({
            let o = open_next_kp(w, off, kp, f);
            &&& o.0.len() > 0 ==> o.0[0].dcid == c
            &&& o.1 matches Some((_, h)) ==> h.dcid == c
        }),
{
    reveal(first_id);
}

/// The connection ended with the pass of `x`.
proof fn lemma_flat_last(c0: SpecConn, n: SpecConn, path: PathId, len: usize, t: u64, ps: Seq<SpecPlain>, took: Seq<bool>, qs: Seq<SpecPlain>, tk: Seq<bool>,
    x: (SpecPlain, bool), all: Seq<(SpecPlain, bool)>)
    requires
        ps.len() == took.len(),
        qs == ps.push(x.0),
        tk.len() == qs.len(),
        tk.take(ps.len() as int) == took,
        x.1 ==> !tk.last(),
        all.len() > 0 && all[0] == x,
        n.rx_log == c0.rx_log + marked_pkts(path, t, c0.out_log.len(), qs, tk),
        n.out_log == c0.out_log,
        !tk.last() && (n.v_phase_spec() is Open || !x.1) ==> dropped_open(c0, path, len, t, qs, tk, ps.len() as int),
    ensures
        qs == ps + heads(all.take(1)),
        flat_told(c0, n, path, len, t, qs, tk, ps.len() as int, all.take(1)),
{
    assert(qs =~= ps + heads(all.take(1)));
    let i0 = ps.len() as int;
    assert forall|i: int| i0 <= i < qs.len() && (n.v_phase_spec() is Open || !all.take(1)[i - i0].1) && !#[trigger] tk[i] implies dropped_for(c0, n, path, len, t, qs,
        tk, i) by {
        assert(all.take(1)[0] == x);
        lemma_dropped_of_open(c0, n, path, len, t, qs, tk, i);
    }
}

/// The pass of `x`, and those behind it.
proof fn lemma_flat_join(c0: SpecConn, n: SpecConn, path: PathId, len: usize, t: u64, ps: Seq<SpecPlain>, took: Seq<bool>, qs: Seq<SpecPlain>, tk: Seq<bool>,
    x: (SpecPlain, bool), r0: Seq<SpecPlain>, r1: Seq<bool>, rest: Seq<(SpecPlain, bool)>, all: Seq<(SpecPlain, bool)>)
    requires
        ps.len() > 0,
        ps.len() == took.len(),
        qs == ps.push(x.0),
        tk.len() == qs.len(),
        tk.take(ps.len() as int) == took,
        x.1 ==> !tk.last(),
        !tk.last() && !x.1 ==> dropped_open(c0, path, len, t, qs, tk, ps.len() as int),
        !tk.last() && n.v_phase_spec() is Open ==> dropped_open(c0, path, len, t, qs, tk, ps.len() as int),
        all == seq![x] + rest,
        0 <= r0.len() - qs.len() <= rest.len(),
        r0 == qs + heads(rest.take(r0.len() - qs.len())),
        r1.take(qs.len() as int) == tk,
        flat_told(c0, n, path, len, t, r0, r1, qs.len() as int, rest.take(r0.len() - qs.len())),
    ensures
        ({
            let k = r0.len() - ps.len();
            &&& 0 <= k <= all.len()
            &&& r0 == ps + heads(all.take(k))
            &&& r1.take(ps.len() as int) == took
            &&& flat_told(c0, n, path, len, t, r0, r1, ps.len() as int, all.take(k))
            &&& k == r0.len() - qs.len() + 1
        }),
{
    let k2 = r0.len() - qs.len();
    let k = k2 + 1;
    let i0 = ps.len() as int;
    assert(all.take(k) =~= seq![x] + rest.take(k2));
    assert(r0 =~= ps + heads(all.take(k)));
    assert(r1.take(i0) =~= r1.take(qs.len() as int).take(i0));
    assert(r1[i0] == tk[i0]) by {
        assert(r1.take(qs.len() as int)[i0] == r1[i0]);
    }
    assert forall|i: int| i0 <= i < r0.len() && (n.v_phase_spec() is Open || !all.take(k)[i - i0].1) && !#[trigger] r1[i] implies dropped_for(c0, n, path, len, t, r0,
        r1, i) by {
        if i == i0 {
            assert(all.take(k)[0] == x);
            assert(r1.take(i0) =~= tk.take(i0));
            assert forall|j: int| 0 <= j <= i0 implies #[trigger] r0[j] == qs[j] by {
                assert(heads(rest.take(k2)).len() == k2);
            }
            lemma_dropped_open_keeps(c0, path, len, t, qs, tk, r0, r1, i0);
            lemma_dropped_of_open(c0, n, path, len, t, r0, r1, i0);
        } else {
            assert(all.take(k)[i - i0] == rest.take(k2)[i - qs.len()]);
        }
    }
    assert forall|i: int| i0 <= i < r0.len() && all.take(k)[i - i0].1 implies !#[trigger] r1[i] by {
        if i > i0 {
            assert(all.take(k)[i - i0] == rest.take(k2)[i - qs.len()]);
        } else {
            assert(all.take(k)[0] == x);
        }
    }
}

/// One further pass: its packet or error `x`, judged.
#[verifier::spinoff_prover]
proof fn lemma_flat_step(c0: SpecConn, w: PassCx, m: SpecConn, b: SpecConn, len: usize, t: u64, qs: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, ps: Seq<SpecPlain>,
    took: Seq<bool>) -> (r: (Seq<SpecPlain>, Seq<bool>, (SpecPlain, bool)))
    requires
        conn_step_pass(m, b, w.path, len, qs, e, w.now, w.rand, false),
        conn_inv(m),
        conn_inv(b),
        m.v_phase_spec() is Open,
        so_far(c0, w.path, t, ps, took, m),
        rx_time(m, w.now) == t,
        ps.len() > 0,
        qs.len() > 0 || e is Some,
        qs.len() <= 1,
        e is Some ==> qs.len() == 0,
        forall|i: int| 0 <= i < qs.len() ==> plain_wf(#[trigger] qs[i]) && qs[i].dcid == ps[0].dcid,
        e matches Some((_, h)) ==> h.dcid == ps[0].dcid,
    ensures
        r.2 == (if qs.len() > 0 { (qs[0], false) } else { ((e->0).1, true) }),
        r.0 == ps.push(r.2.0),
        r.1.len() == r.0.len(),
        r.1.take(ps.len() as int) == took,
        r.2.1 ==> !r.1.last(),
        b.rx_log == c0.rx_log + marked_pkts(w.path, t, c0.out_log.len(), r.0, r.1),
        b.out_log == c0.out_log,
        !r.1.last() && (b.v_phase_spec() is Open || !r.2.1) ==> dropped_open(c0, w.path, len, t, r.0, r.1, ps.len() as int),
        b.v_phase_spec() is Open ==> so_far(c0, w.path, t, r.0, r.1, b),
{
    lemma_so_far_logs(c0, w.path, t, ps, took, m);
    assert(rec_tied(m));
    assert forall|i: int| 0 <= i < qs.len() implies crate::payload::frames_received((#[trigger] qs[i]).frames, qs[i].kind) by {
        assert(plain_wf(qs[i]));
    }
    let tt = lemma_took_of(m, b, w.path, len, qs, e, w.now, w.rand);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(m);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(b);
    if qs.len() > 0 {
        let p = qs[0];
        assert(qs =~= seq![p] && e is None);
        lemma_so_far_packet(c0, m, b, w.path, len, t, ps, took, p, tt);
        assert(took.push(tt[0]).take(ps.len() as int) =~= took);
        (ps.push(p), took.push(tt[0]), (p, false))
    } else {
        let (c, h) = e->0;
        assert(qs =~= Seq::<SpecPlain>::empty());
        lemma_so_far_error(c0, m, b, w.path, len, t, ps, took, c, h, tt);
        assert(took.push(false).take(ps.len() as int) =~= took);
        (ps.push(h), took.push(false), (h, true))
    }
}

/// The marks of one pass, with what they say.
proof fn lemma_took_of(m: SpecConn, b: SpecConn, path: PathId, len: usize, qs: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>) -> (took: Seq<bool>)
    requires
        conn_step_pass(m, b, path, len, qs, e, now, rand, false),
    ensures
        took.len() == qs.len(),
        crate::conn::conn_marked(m, b, path, len, qs, e, took),
        b.v_phase_spec() is Open ==> b.v_dgram_took(m, path, qs, took),
        b.rx_log == m.rx_log + marked_pkts(path, rx_time(m, now), m.out_log.len(), qs, took),
{
    reveal(crate::rfc_conn::conn_took_logged);
    choose|took: Seq<bool>| took.len() == qs.len() && #[trigger] b.v_dgram_in(m, qs, took, e) && (b.v_phase_spec() is Open ==> b.v_dgram_took(m, path, qs, took))
        && crate::rfc_conn::conn_took_logged(m, b, path, len, now, qs, e, took)
}

} // verus!
