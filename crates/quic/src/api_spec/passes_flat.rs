//! All the passes over a datagram (`api_spec::passes`) read as one list judged in turn from the connection as the datagram found it: each packet
//! or header in error (`all_from`) was processed, or dropped for a reason of the RFCs by the connection the datagram found and the log the ones
//! before it left (`refusals::dropped_for`), or was in error and ended the connection (RFC 9000 §12.2).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::walk_order::{lemma_walk_placed, none_missed, placed, stops_at, walk_placed};
use super::conn_step::*;
use super::conn_view::SpecConn;
use super::conn_vocab::*;
use super::opened::*;
use super::p4d::*;
#[cfg(verus_keep_ghost)]
use super::p4d_pipe::{rfc_open_datagram_kp, rfc_unprotect_kp, rx_over};
use super::passes::*;
use super::refusals::*;
use crate::aead::MAX_UDP_PAYLOAD;
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
use crate::datagram::*;
use crate::header::*;
use crate::protect::SpecRx;
use crate::aead::SpecKeyPair;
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

/// Where the passes from `off` on take what `all_from` lists: each at the offset its pass starts at.
pub open spec fn offs_from(w: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat) -> Seq<nat>
    decreases w.d.len() - off,
{
    let r = open_next_kp(w, off, kp, f);
    if off >= w.d.len() || rx_over(kp, f) || !(off < r.4 <= w.d.len()) {
        Seq::empty()
    } else if r.0.len() > 0 || r.1 is Some {
        seq![off] + offs_from(w, r.4, r.2, r.3)
    } else {
        offs_from(w, r.4, r.2, r.3)
    }
}

/// The places `p` are those of the first pass over `rx`: its packets', and where it stops.
pub open spec fn first_at(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, rx: SpecRx, over: bool,
    p: (Seq<nat>, nat)) -> bool {
    &&& walk_placed(d, keys, kp, largest, rx.packets, rx.error, over, p.0, p.1)
    &&& rx.end == if rx.error is Some { packet_after(d, p.1) } else { d.len() }
}

/// Where the first pass takes its packets `rx`, and where it stops.
pub open spec fn places_at(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, rx: SpecRx, over: bool) -> (Seq<nat>, nat) {
    choose|p: (Seq<nat>, nat)| #[trigger] first_at(d, keys, kp, largest, rx, over, p)
}

pub open spec fn first_places(w: PassCx, kp: Option<SpecKeyPhase>, rx: SpecRx, over: bool) -> (Seq<nat>, nat) {
    places_at(w.d, w.keys, kp, w.largest, rx, over)
}

/// There are such places.
pub proof fn lemma_first_places(w: PassCx, kp: Option<SpecKeyPhase>, f: nat)
    requires
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        ({
            let r = rfc_open_datagram_kp(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
            &&& first_at(w.d, w.keys, kp, w.largest, r.0, rx_over(r.1, r.2), first_places(w, kp, r.0, rx_over(r.1, r.2)))
            &&& r.0.end < w.d.len() ==> packet_at(w.d, r.0.end) && r.1 == kp
        }),
{
    hide(rfc_open_datagram_kp);
    let r = rfc_open_datagram_kp(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    let q = lemma_walk_placed(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    assert(first_at(w.d, w.keys, kp, w.largest, r.0, rx_over(r.1, r.2), q));
}

/// The offsets of all that a datagram lists (`in_turns`): the first pass's, a header's in error, then those of the passes behind.
pub open spec fn listed_offs(w: PassCx, kp: Option<SpecKeyPhase>, f: nat) -> Seq<nat> {
    let r = rfc_open_datagram_kp(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    let p = first_places(w, kp, r.0, rx_over(r.1, r.2));
    (if r.0.error is Some { p.0.push(p.1) } else { p.0 }) + (if r.0.end < w.d.len() { offs_from(w, r.0.end, r.1, r.2) } else { Seq::empty() })
}

/// The places read the datagram, the keys, the largest numbers, the phase keys and the times alone, as the list does (`lemma_all_same`).
pub proof fn lemma_offs_same(w: PassCx, w2: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    requires
        w2 == (PassCx { path: w2.path, rand: w2.rand, ..w }),
    ensures
        offs_from(w2, off, kp, f) == offs_from(w, off, kp, f),
    decreases w.d.len() - off,
{
    let r = open_next_kp(w, off, kp, f);
    assert(open_next_kp(w2, off, kp, f) == r);
    if off < w.d.len() && off < r.4 <= w.d.len() {
        lemma_offs_same(w, w2, r.4, r.2, r.3);
    }
}

/// ... and so do all the places a datagram lists.
pub proof fn lemma_listed_same(w: PassCx, w2: PassCx, kp: Option<SpecKeyPhase>, f: nat)
    requires
        w2 == (PassCx { path: w2.path, rand: w2.rand, ..w }),
    ensures
        listed_offs(w2, kp, f) == listed_offs(w, kp, f),
{
    hide(rfc_open_datagram_kp);
    hide(offs_from);
    hide(places_at);
    let r = rfc_open_datagram_kp(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    lemma_offs_same(w, w2, r.0.end, r.1, r.2);
}

/// `listed_offs`, of the first pass that gave `rx`, the key phase `kp1` and the failure count `failed`.
pub proof fn lemma_listed_is(w: PassCx, kp: Option<SpecKeyPhase>, f: nat, rx: SpecRx, kp1: Option<SpecKeyPhase>, failed: nat)
    requires
        ({
            let r = rfc_open_datagram_kp(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
            r.0 == rx && r.1 == kp1 && r.2 == failed
        }),
    ensures
        ({
            let p = first_places(w, kp, rx, rx_over(kp1, failed));
            listed_offs(w, kp, f) == (if rx.error is Some { p.0.push(p.1) } else { p.0 }) + (if rx.end < w.d.len() {
                offs_from(w, rx.end, kp1, failed)
            } else {
                Seq::empty()
            })
        }),
{
    hide(rfc_open_datagram_kp);
    hide(offs_from);
}

/// No packet of `all` opened whole: each is a header in error.
pub open spec fn all_bad(all: Seq<(SpecPlain, bool)>) -> bool {
    forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).1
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

/// All that a datagram lists: the first pass's packets and, in error, a header, then what the passes behind are handed.
pub open spec fn in_turns(w: PassCx, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat) -> Seq<(SpecPlain, bool)> {
    rx.packets.map_values(|p: SpecPlain| (p, false)) + match rx.error {
        Some((_, h)) => seq![(h, true)],
        None => Seq::empty(),
    } + all_from(w, rx.end, kp, f)
}

/// The list reads the datagram, the keys, the largest numbers, the phase keys and the times alone.
pub proof fn lemma_all_same(w: PassCx, w2: PassCx, off: nat, kp: Option<SpecKeyPhase>, f: nat)
    requires
        w2 == (PassCx { path: w2.path, rand: w2.rand, ..w }),
    ensures
        all_from(w2, off, kp, f) == all_from(w, off, kp, f),
        all_over(w2, off, kp, f) == all_over(w, off, kp, f),
    decreases w.d.len() - off,
{
    let r = open_next_kp(w, off, kp, f);
    assert(open_next_kp(w2, off, kp, f) == r);
    if off < w.d.len() && off < r.4 <= w.d.len() {
        lemma_all_same(w, w2, r.4, r.2, r.3);
    }
}

// ---- The marks, by name: what says which listed packets were processed, so that a layer above that follows the same passes says the same.

/// `took` marks the packets of `ps` that the pass from `a` to `b` processed.
pub open spec fn marks_ok(a: SpecConn, b: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, took: Seq<bool>) -> bool {
    &&& took.len() == ps.len()
    &&& b.v_dgram_in(a, ps, took, e)
    &&& b.v_phase_spec() is Open ==> b.v_dgram_took(a, path, ps, took)
    &&& crate::rfc_conn::conn_took_logged(a, b, path, len, now, ps, e, took)
}

pub open spec fn marks_of(a: SpecConn, b: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>) -> Seq<bool> {
    choose|took: Seq<bool>| #[trigger] marks_ok(a, b, path, len, now, ps, e, took)
}

/// The connection after the pass at `off`, of those from `m` to `n`.
pub open spec fn next_state(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat) -> SpecConn {
    let r = open_next_kp(w, off, kp, f);
    choose|b: SpecConn| #[trigger] pass_at(w, m, off, kp, f, b) && passes(w, b, r.4, r.2, r.3, n, kp1, f1)
}

/// The marks of the listed packets that the passes from `off` on handed to the connection, as long as it was open.
pub open spec fn flat_marks(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat) -> Seq<bool>
    decreases w.d.len() - off,
{
    let r = open_next_kp(w, off, kp, f);
    if !(m.v_phase_spec() is Open && off < w.d.len() && !rx_over(kp, f) && off < r.4 <= w.d.len()) {
        Seq::empty()
    } else if r.0.len() == 0 && r.1 is None {
        flat_marks(w, m, r.4, r.2, r.3, n, kp1, f1)
    } else {
        let b = next_state(w, m, off, kp, f, n, kp1, f1);
        seq![r.0.len() > 0 && marks_of(m, b, w.path, w.d.len() as usize, w.now, r.0, r.1)[0]] + flat_marks(w, b, r.4, r.2, r.3, n, kp1, f1)
    }
}

/// The marks of the whole datagram: those of the first pass, to `m`, then those of the passes behind, to `c1`.
pub open spec fn pipe_marks(w: PassCx, c0: SpecConn, m: SpecConn, c1: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, kp1: Option<SpecKeyPhase>,
    f1: nat) -> Seq<bool> {
    marks_of(c0, m, w.path, w.d.len() as usize, w.now, rx.packets, rx.error) + (if rx.error is Some { seq![false] } else { Seq::empty() }) + (if rx.end
        < w.d.len() {
        flat_marks(w, m, rx.end, kp, f, c1, kp1, f1)
    } else {
        Seq::empty()
    })
}

/// The marks of the first pass, then those of the passes behind it.
proof fn lemma_marks_join(w: PassCx, c0: SpecConn, m: SpecConn, c1: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, kp1: Option<SpecKeyPhase>,
    f1: nat, took1: Seq<bool>, took: Seq<bool>)
    requires
        rx.end < w.d.len(),
        took1 == marks_of(c0, m, w.path, w.d.len() as usize, w.now, rx.packets, rx.error) + (if rx.error is Some { seq![false] } else { Seq::empty() }),
        took == took1 + flat_marks(w, m, rx.end, kp, f, c1, kp1, f1),
    ensures
        took == pipe_marks(w, c0, m, c1, rx, kp, f, kp1, f1),
{
}

/// The first pass was all.
proof fn lemma_marks_alone(w: PassCx, c0: SpecConn, m: SpecConn, c1: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, kp1: Option<SpecKeyPhase>,
    f1: nat, took1: Seq<bool>)
    requires
        !(m.v_phase_spec() is Open) || rx.end >= w.d.len(),
        took1 == marks_of(c0, m, w.path, w.d.len() as usize, w.now, rx.packets, rx.error) + (if rx.error is Some { seq![false] } else { Seq::empty() }),
    ensures
        took1 == pipe_marks(w, c0, m, c1, rx, kp, f, kp1, f1),
{
    if rx.end < w.d.len() {
        assert(flat_marks(w, m, rx.end, kp, f, c1, kp1, f1).len() == 0);
    }
    assert(took1 =~= pipe_marks(w, c0, m, c1, rx, kp, f, kp1, f1));
}

/// What the pipeline did with the whole datagram: the first pass `rx`, then the passes. `took` marks the listed packets processed, as far as
/// the connection was given them; each other was dropped for a reason read off the connection the datagram found, or was in error and the
/// connection ended.
pub open spec fn pipe_told(c0: SpecConn, c1: SpecConn, path: PathId, len: usize, t: u64, all: Seq<(SpecPlain, bool)>, took: Seq<bool>) -> bool {
    let ps = heads(all).take(took.len() as int);
    &&& took.len() <= all.len()
    &&& c1.rx_log == c0.rx_log + marked_pkts(path, t, c0.out_log.len(), ps, took)
    &&& c1.out_log == c0.out_log
    &&& forall|i: int| 0 <= i < took.len() && (c1.v_phase_spec() is Open || !all[i].1) && !#[trigger] took[i] ==> dropped_for(c0, c1, path, len, t, ps, took, i)
    &&& forall|i: int| 0 <= i < took.len() && all[i].1 ==> !#[trigger] took[i]
}

#[verifier::spinoff_prover]
pub proof fn lemma_pipe_told(w: PassCx, c0: SpecConn, m: SpecConn, c1: SpecConn, rx: SpecRx, kp0: Option<SpecKeyPhase>, kp: Option<SpecKeyPhase>, f: nat,
    kp1: Option<SpecKeyPhase>, f1: nat) -> (took: Seq<bool>)
    requires
        conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand),
        conn_inv(m),
        passes(w, m, rx.end, kp, f, c1, kp1, f1),
        c0.v_phase_spec() is Open,
        rec_tied(c0),
        recs_plain(c0),
        walk_ok(w.d, w.keys, kp0, w.largest, rx.packets, rx.error),
        first_ok(w.d, rx),
        rx.end < w.d.len() ==> rx.end > 0,
        w.keys.len() == 3,
        w.largest.len() == 3,
    ensures
        pipe_told(c0, c1, w.path, w.d.len() as usize, rx_time(c0, w.now), in_turns(w, rx, kp, f), took),
        c1.v_phase_spec() is Open && !all_over(w, rx.end, kp, f) ==> took.len() == in_turns(w, rx, kp, f).len(),
        took == pipe_marks(w, c0, m, c1, rx, kp, f, kp1, f1),
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(passes);
    hide(all_from);
    hide(all_over);
    hide(marks_of);
    hide(flat_marks);
    hide(pipe_marks);
    let t = rx_time(c0, w.now);
    let len = w.d.len() as usize;
    lemma_walk_wf(w.d, w.keys, kp0, w.largest, rx.packets, rx.error);
    let (ps1, took1) = lemma_pipe_first(w, c0, m, rx);
    let head = rx.packets.map_values(|p: SpecPlain| (p, false)) + match rx.error {
        Some((_, h)) => seq![(h, true)],
        None => Seq::empty(),
    };
    let rest = all_from(w, rx.end, kp, f);
    let all = in_turns(w, rx, kp, f);
    assert(all == head + rest);
    assert(ps1 =~= heads(head));
    if m.v_phase_spec() is Open && rx.end < w.d.len() {
        lemma_walk_head(w.d, w.keys, kp0, w.largest, rx);
        let r = lemma_flat(c0, w, m, rx.end, kp, f, c1, kp1, f1, ps1, took1);
        lemma_pipe_join(c0, c1, w.path, len, t, head, rest, ps1, took1, r.0, r.1, m);
        lemma_marks_join(w, c0, m, c1, rx, kp, f, kp1, f1, took1, r.1);
        r.1
    } else {
        lemma_pipe_stop(w, m, rx.end, kp, f, c1, kp1, f1);
        lemma_pipe_alone(c0, m, w.path, len, t, head, rest, ps1, took1);
        lemma_marks_alone(w, c0, m, c1, rx, kp, f, kp1, f1, took1);
        took1
    }
}

proof fn lemma_walk_head(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, largest: Seq<Option<u64>>, rx: SpecRx)
    requires
        walk_ok(d, keys, kp, largest, rx.packets, rx.error),
        rx.error is Some,
    ensures
        rx.packets.len() > 0 ==> first_id(d, rx.packets[0].dcid),
        rx.packets.len() == 0 ==> first_id(d, (rx.error->0).1.dcid),
{
    reveal(walk_ok);
}

proof fn lemma_pipe_stop(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
        !(m.v_phase_spec() is Open) || off >= w.d.len(),
    ensures
        n == m,
        off >= w.d.len() ==> all_from(w, off, kp, f).len() == 0,
{
    lemma_passes_ended(w, m, off, kp, f, n, kp1, f1);
}

/// The first pass: its packets, then its header in error.
#[verifier::spinoff_prover]
proof fn lemma_pipe_first(w: PassCx, c0: SpecConn, m: SpecConn, rx: SpecRx) -> (r: (Seq<SpecPlain>, Seq<bool>))
    requires
        conn_step_on_datagram(c0, m, w.path, w.d.len() as usize, rx.packets, rx.error, w.now, w.rand),
        c0.v_phase_spec() is Open,
        rec_tied(c0),
        recs_plain(c0),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets[i]),
    ensures
        r.0 == match rx.error {
            Some((_, h)) => rx.packets.push(h),
            None => rx.packets,
        },
        r.1.len() == r.0.len(),
        r.1 == marks_of(c0, m, w.path, w.d.len() as usize, w.now, rx.packets, rx.error) + (if rx.error is Some { seq![false] } else { Seq::empty() }),
        rx.error is Some ==> !r.1.last(),
        m.rx_log == c0.rx_log + marked_pkts(w.path, rx_time(c0, w.now), c0.out_log.len(), r.0, r.1),
        m.out_log == c0.out_log,
        forall|i: int| 0 <= i < r.0.len() && (m.v_phase_spec() is Open || i < rx.packets.len()) && !#[trigger] r.1[i] ==> dropped_for(c0, m, w.path,
            w.d.len() as usize, rx_time(c0, w.now), r.0, r.1, i),
        m.v_phase_spec() is Open ==> so_far(c0, w.path, rx_time(c0, w.now), r.0, r.1, m) && rx_time(m, w.now) == rx_time(c0, w.now),
{
    let (path, len, ps, e) = (w.path, w.d.len() as usize, rx.packets, rx.error);
    let t = rx_time(c0, w.now);
    assert forall|i: int| 0 <= i < ps.len() implies crate::payload::frames_received((#[trigger] ps[i]).frames, ps[i].kind) by {
        assert(plain_wf(ps[i]));
    }
    assert(conn_step_pass(c0, m, path, len, ps, e, w.now, w.rand, true));
    let took = lemma_first_marks(c0, m, path, len, ps, e, w.now, w.rand);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c0);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(m);
    assert forall|i: int| 0 <= i < ps.len() && !#[trigger] took[i] implies dropped_for(c0, m, path, len, t, ps, took, i) by {
        lemma_dropped_why(c0, m, path, len, t, ps, e, took, i);
    }
    if m.v_phase_spec() is Open {
        lemma_first_so_far(c0, m, path, len, t, ps, e, w.now, w.rand, took);
    }
    match e {
        None => {
            assert(took =~= took + Seq::<bool>::empty());
            (ps, took)
        },
        Some((c, h)) => {
            assert(took.push(false) =~= took + seq![false]);
            let (qs, tk) = (ps.push(h), took.push(false));
            assert(marked_pkts(path, t, c0.out_log.len(), qs, tk) == marked_pkts(path, t, c0.out_log.len(), ps, took)) by {
                lemma_marked_more(path, t, c0.out_log.len(), ps, took, h);
            }
            assert forall|i: int| 0 <= i < qs.len() && (m.v_phase_spec() is Open || i < ps.len()) && !#[trigger] tk[i] implies dropped_for(c0, m, path, len, t,
                qs, tk, i) by {
                if i < ps.len() {
                    assert(!took[i]);
                    lemma_dropped_more(c0, m, path, len, t, ps, took, h, i);
                } else {
                    lemma_first_error(c0, m, path, len, t, ps, c, h, w.now, w.rand, took);
                }
            }
            if m.v_phase_spec() is Open {
                lemma_so_far_skip(c0, path, t, ps, took, m, h);
            }
            (qs, tk)
        }
    }
}

proof fn lemma_marked_more(path: PathId, t: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, h: SpecPlain)
    requires
        took.len() == ps.len(),
    ensures
        marked_pkts(path, t, sent, ps.push(h), took.push(false)) == marked_pkts(path, t, sent, ps, took),
{
    assert(took.push(false).drop_last() =~= took);
    lemma_marked_agree(path, t, sent, ps.push(h), ps, took);
}

proof fn lemma_marked_agree(path: PathId, t: u64, sent: nat, ps: Seq<SpecPlain>, qs: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
        took.len() <= qs.len(),
        forall|i: int| 0 <= i < took.len() ==> #[trigger] ps[i] == qs[i],
    ensures
        marked_pkts(path, t, sent, ps, took) == marked_pkts(path, t, sent, qs, took),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_marked_agree(path, t, sent, ps, qs, took.drop_last());
        assert(ps[took.len() - 1] == qs[took.len() - 1]);
    }
}

/// The marks of the first pass, with what they say.
proof fn lemma_first_marks(c0: SpecConn, m: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    -> (took: Seq<bool>)
    requires
        conn_step_pass(c0, m, path, len, ps, e, now, rand, true),
    ensures
        took == marks_of(c0, m, path, len, now, ps, e),
        took.len() == ps.len(),
        crate::conn::conn_marked(c0, m, path, len, ps, e, took),
        m.v_phase_spec() is Open ==> m.v_dgram_took(c0, path, ps, took),
        m.rx_log == c0.rx_log + marked_pkts(path, rx_time(c0, now), c0.out_log.len(), ps, took),
{
    reveal(crate::rfc_conn::conn_took_logged);
    let t0 = choose|took: Seq<bool>| took.len() == ps.len() && #[trigger] m.v_dgram_in(c0, ps, took, e) && (m.v_phase_spec() is Open ==> m.v_dgram_took(c0, path,
        ps, took)) && crate::rfc_conn::conn_took_logged(c0, m, path, len, now, ps, e, took);
    assert(marks_ok(c0, m, path, len, now, ps, e, t0));
    marks_of(c0, m, path, len, now, ps, e)
}

proof fn lemma_first_so_far(c0: SpecConn, m: SpecConn, path: PathId, len: usize, t: u64, ps: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>,
    took: Seq<bool>)
    requires
        conn_step_pass(c0, m, path, len, ps, e, now, rand, true),
        rec_tied(c0),
        recs_plain(c0),
        c0.v_phase_spec() is Open,
        m.v_phase_spec() is Open,
        t == rx_time(c0, now),
        crate::conn::conn_marked(c0, m, path, len, ps, e, took),
        m.v_dgram_took(c0, path, ps, took),
        m.rx_log == c0.rx_log + marked_pkts(path, t, c0.out_log.len(), ps, took),
        forall|i: int| 0 <= i < ps.len() ==> crate::payload::frames_received((#[trigger] ps[i]).frames, ps[i].kind),
    ensures
        so_far(c0, path, t, ps, took, m),
        rx_time(m, now) == t,
{
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c0);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(m);
    lemma_so_far_first(c0, m, path, len, t, ps, e, took);
    lemma_pass_clock(c0, m, path, len, ps, e, now, rand, true);
}

proof fn lemma_first_error(c0: SpecConn, m: SpecConn, path: PathId, len: usize, t: u64, ps: Seq<SpecPlain>, c: u64, h: SpecPlain, now: u64, rand: Seq<u8>,
    took: Seq<bool>)
    requires
        conn_step_pass(c0, m, path, len, ps, Some((c, h)), now, rand, true),
        rec_tied(c0),
        recs_plain(c0),
        c0.v_phase_spec() is Open,
        m.v_phase_spec() is Open,
        crate::conn::conn_marked(c0, m, path, len, ps, Some((c, h)), took),
        forall|i: int| 0 <= i < ps.len() ==> crate::payload::frames_received((#[trigger] ps[i]).frames, ps[i].kind),
    ensures
        dropped_for(c0, m, path, len, t, ps.push(h), took.push(false), ps.len() as int),
{
    lemma_error_why(c0, m, path, len, t, ps, c, h, took);
}

/// The first pass was all.
proof fn lemma_pipe_alone(c0: SpecConn, m: SpecConn, path: PathId, len: usize, t: u64, head: Seq<(SpecPlain, bool)>, rest: Seq<(SpecPlain, bool)>, ps1: Seq<SpecPlain>,
    took1: Seq<bool>)
    requires
        ps1 == heads(head),
        took1.len() == ps1.len(),
        head.len() > 0 && head.last().1 ==> !took1.last(),
        forall|i: int| 0 <= i < head.len() - 1 ==> !(#[trigger] head[i]).1,
        m.rx_log == c0.rx_log + marked_pkts(path, t, c0.out_log.len(), ps1, took1),
        m.out_log == c0.out_log,
        forall|i: int| 0 <= i < ps1.len() && (m.v_phase_spec() is Open || !head[i].1) && !#[trigger] took1[i] ==> dropped_for(c0, m, path, len, t, ps1, took1, i),
    ensures
        pipe_told(c0, m, path, len, t, head + rest, took1),
{
    let all = head + rest;
    assert(heads(all).take(took1.len() as int) =~= ps1);
    assert forall|i: int| 0 <= i < took1.len() && (m.v_phase_spec() is Open || !all[i].1) && !#[trigger] took1[i] implies dropped_for(c0, m, path, len, t, ps1, took1,
        i) by {
        assert(all[i] == head[i]);
    }
    assert forall|i: int| 0 <= i < took1.len() && all[i].1 implies !#[trigger] took1[i] by {
        assert(all[i] == head[i]);
    }
}

/// The first pass, and the passes behind it.
proof fn lemma_pipe_join(c0: SpecConn, n: SpecConn, path: PathId, len: usize, t: u64, head: Seq<(SpecPlain, bool)>, rest: Seq<(SpecPlain, bool)>, ps1: Seq<SpecPlain>,
    took1: Seq<bool>, qs: Seq<SpecPlain>, tk: Seq<bool>, m: SpecConn)
    requires
        ps1 == heads(head),
        took1.len() == ps1.len(),
        head.len() > 0 && head.last().1 ==> !took1.last(),
        forall|i: int| 0 <= i < head.len() - 1 ==> !(#[trigger] head[i]).1,
        m.v_phase_spec() is Open,
        forall|i: int| 0 <= i < ps1.len() && !#[trigger] took1[i] ==> dropped_for(c0, m, path, len, t, ps1, took1, i),
        0 <= qs.len() - ps1.len() <= rest.len(),
        qs == ps1 + heads(rest.take(qs.len() - ps1.len())),
        tk.take(ps1.len() as int) == took1,
        flat_told(c0, n, path, len, t, qs, tk, ps1.len() as int, rest.take(qs.len() - ps1.len())),
    ensures
        pipe_told(c0, n, path, len, t, head + rest, tk),
        tk.len() == ps1.len() + (qs.len() - ps1.len()),
{
    let all = head + rest;
    let i0 = ps1.len() as int;
    let k = qs.len() - i0;
    assert(heads(all).take(tk.len() as int) =~= qs);
    assert forall|i: int| 0 <= i < tk.len() && (n.v_phase_spec() is Open || !all[i].1) && !#[trigger] tk[i] implies dropped_for(c0, n, path, len, t, qs, tk, i) by {
        if i < i0 {
            assert(tk.take(i0)[i] == tk[i]);
            assert(!took1[i]);
            lemma_open_of_dropped(c0, m, path, len, t, ps1, took1, i);
            assert forall|j: int| 0 <= j <= i implies #[trigger] qs[j] == ps1[j] by {}
            assert(tk.take(i) =~= took1.take(i)) by {
                assert(tk.take(i) =~= tk.take(i0).take(i));
            }
            lemma_dropped_open_keeps(c0, path, len, t, ps1, took1, qs, tk, i);
            lemma_dropped_of_open(c0, n, path, len, t, qs, tk, i);
        } else {
            assert(all[i] == rest.take(k)[i - i0]);
        }
    }
    assert forall|i: int| 0 <= i < tk.len() && all[i].1 implies !#[trigger] tk[i] by {
        if i < i0 {
            assert(all[i] == head[i]);
            assert(i == i0 - 1);
            assert(tk.take(i0)[i] == tk[i]);
        } else {
            assert(all[i] == rest.take(k)[i - i0]);
        }
    }
}

/// Something of the datagram that the walk `rx` began was left unopened by the integrity limit (RFC 9001 §6.6).
pub open spec fn listed_over(w: PassCx, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat) -> bool {
    rx_over(kp, f) || all_over(w, rx.end, kp, f)
}

/// Each listed packet and header lies at an offset of its own, in the datagram's order; and, short of the integrity limit, every packet of the datagram
/// that opens (and is to the first packet's connection ID) is at one of them.
#[verifier::spinoff_prover]
pub proof fn lemma_listed_placed(w: PassCx, kp0: Option<SpecKeyPhase>, f0: nat) -> (offs: Seq<nat>)
    requires
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
        walk_ok(w.d, w.keys, kp0, w.largest, rfc_open_datagram_kp(w.d, w.keys, kp0, f0, w.largest, w.nn, w.now, w.pto).0.packets,
            rfc_open_datagram_kp(w.d, w.keys, kp0, f0, w.largest, w.nn, w.now, w.pto).0.error),
    ensures
        ({
            let r = rfc_open_datagram_kp(w.d, w.keys, kp0, f0, w.largest, w.nn, w.now, w.pto);
            &&& placed_all(w, 0, kp0, in_turns(w, r.0, r.1, r.2), offs)
            &&& !listed_over(w, r.0, r.1, r.2) ==> none_left(w, 0, kp0, offs)
            &&& offs == listed_offs(w, kp0, f0)
        }),
{
    hide(rfc_open_datagram_kp);
    hide(opens_at);
    hide(opened_at);
    hide(refused_at);
    let r = rfc_open_datagram_kp(w.d, w.keys, kp0, f0, w.largest, w.nn, w.now, w.pto);
    let (rx, kp, f) = (r.0, r.1, r.2);
    lemma_first_places(w, kp0, f0);
    let p = first_places(w, kp0, rx, rx_over(kp, f));
    let (o1, stop) = (p.0, p.1);
    let head = rx.packets.map_values(|p: SpecPlain| (p, false)) + match rx.error {
        Some((_, h)) => seq![(h, true)],
        None => Seq::empty(),
    };
    let h_offs = if rx.error is Some { o1.push(stop) } else { o1 };
    lemma_head_placed(w, kp0, rx, o1, stop, rx_over(kp, f));
    let rest = all_from(w, rx.end, kp, f);
    let all = in_turns(w, rx, kp, f);
    assert(all == head + rest);
    if rx.end < w.d.len() {
        assert(kp == kp0);
        let o2 = lemma_all_placed(w, rx.end, kp, f);
        lemma_placed_join(w, kp0, head, rest, h_offs, o2, rx.end);
        if !listed_over(w, rx, kp, f) {
            assert(none_missed(w.d, 0, w.keys, kp0, w.largest, o1, rx.error is Some, stop)) by {
                reveal(walk_placed);
            }
            assert(rx.error is Some ==> packet_at(w.d, stop)) by {
                reveal(walk_placed);
                reveal(stops_at);
                reveal(refused_at);
            }
            lemma_none_join(w, kp0, o1, stop, h_offs, o2, rx.end);
        }
        assert(h_offs + o2 =~= listed_offs(w, kp0, f0));
        h_offs + o2
    } else {
        assert(h_offs + Seq::<nat>::empty() =~= h_offs);
        assert(rest.len() == 0);
        assert(all =~= head);
        if !listed_over(w, rx, kp, f) {
            lemma_none_head(w, kp0, rx, o1, stop, h_offs);
        }
        h_offs
    }
}

pub open spec fn all_below(offs: Seq<nat>, at: nat) -> bool {
    forall|i: int| 0 <= i < offs.len() ==> #[trigger] offs[i] < at
}

/// The first pass's part.
#[verifier::spinoff_prover]
proof fn lemma_head_placed(w: PassCx, kp: Option<SpecKeyPhase>, rx: SpecRx, o1: Seq<nat>, stop: nat, over: bool)
    requires
        walk_placed(w.d, w.keys, kp, w.largest, rx.packets, rx.error, over, o1, stop),
        walk_ok(w.d, w.keys, kp, w.largest, rx.packets, rx.error),
        rx.end == if rx.error is Some { packet_after(w.d, stop) } else { w.d.len() },
    ensures
        ({
            let head = rx.packets.map_values(|p: SpecPlain| (p, false)) + match rx.error {
                Some((_, h)) => seq![(h, true)],
                None => Seq::empty(),
            };
            let h_offs = if rx.error is Some { o1.push(stop) } else { o1 };
            &&& placed_all(w, 0, kp, head, h_offs)
            &&& rx.end < w.d.len() ==> all_below(h_offs, rx.end)
        }),
{
    hide(opened_at);
    hide(refused_at);
    reveal(walk_placed);
    reveal(placed);
    reveal(stops_at);
    reveal(walk_ok);
    let head = rx.packets.map_values(|p: SpecPlain| (p, false)) + match rx.error {
        Some((_, h)) => seq![(h, true)],
        None => Seq::empty(),
    };
    let h_offs = if rx.error is Some { o1.push(stop) } else { o1 };
    if let Some((c, h)) = rx.error {
        assert(stop < w.d.len() && stop < packet_after(w.d, stop)) by {
            reveal(refused_at);
        }
    }
    assert forall|i: int| 0 <= i < head.len() implies first_id(w.d, (#[trigger] head[i]).0.dcid) && if head[i].1 {
        exists|c: u64| #[trigger] refused_at(w.d, h_offs[i], w.keys, kp, w.largest, c, head[i].0)
    } else {
        opened_at(w.d, h_offs[i], w.keys, kp, w.largest, head[i].0)
    } by {
        if i < rx.packets.len() {
            assert(head[i] == (rx.packets[i], false));
            assert(h_offs[i] == o1[i]);
        } else {
            let (c, h) = rx.error->0;
            assert(head[i] == (h, true));
            assert(h_offs[i] == stop);
            assert(refused_at(w.d, h_offs[i], w.keys, kp, w.largest, c, head[i].0));
        }
    }
}

proof fn lemma_placed_join(w: PassCx, kp: Option<SpecKeyPhase>, a: Seq<(SpecPlain, bool)>, b: Seq<(SpecPlain, bool)>, o1: Seq<nat>, o2: Seq<nat>, at: nat)
    requires
        placed_all(w, 0, kp, a, o1),
        placed_all(w, at, kp, b, o2),
        all_below(o1, at),
    ensures
        placed_all(w, 0, kp, a + b, o1 + o2),
{
    let (all, offs) = (a + b, o1 + o2);
    assert forall|i: int| 0 <= i < all.len() implies 0 <= #[trigger] offs[i] < w.d.len() by {
        if i >= a.len() {
            assert(offs[i] == o2[i - a.len()]);
        } else {
            assert(offs[i] == o1[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < offs.len() implies #[trigger] offs[i] < #[trigger] offs[j] by {
        if j < o1.len() {
            assert(offs[i] == o1[i] && offs[j] == o1[j]);
        } else if i < o1.len() {
            assert(offs[i] == o1[i] && offs[j] == o2[j - o1.len()]);
            assert(at <= o2[j - o1.len()]);
        } else {
            assert(offs[i] == o2[i - o1.len()] && offs[j] == o2[j - o1.len()]);
        }
    }
    assert forall|i: int| 0 <= i < all.len() implies first_id(w.d, (#[trigger] all[i]).0.dcid) && if all[i].1 {
        exists|c: u64| #[trigger] refused_at(w.d, offs[i], w.keys, kp, w.largest, c, all[i].0)
    } else {
        opened_at(w.d, offs[i], w.keys, kp, w.largest, all[i].0)
    } by {
        if i < a.len() {
            assert(all[i] == a[i] && offs[i] == o1[i]);
        } else {
            assert(all[i] == b[i - a.len()] && offs[i] == o2[i - a.len()]);
        }
    }
}

/// What the first walk did not miss lies at its offsets, or behind the packet in error.
#[verifier::spinoff_prover]
proof fn lemma_none_join(w: PassCx, kp: Option<SpecKeyPhase>, o1: Seq<nat>, stop: nat, h_offs: Seq<nat>, o2: Seq<nat>, end: nat)
    requires
        none_missed(w.d, 0, w.keys, kp, w.largest, o1, h_offs.len() > o1.len(), stop),
        h_offs.len() > o1.len() ==> h_offs == o1.push(stop) && end == packet_after(w.d, stop) && packet_at(w.d, stop) && end < w.d.len(),
        h_offs.len() <= o1.len() ==> h_offs == o1 && end >= w.d.len(),
        none_left(w, end, kp, o2),
    ensures
        none_left(w, 0, kp, h_offs + o2),
{
    hide(opens_at);
    reveal(none_missed);
    let offs = h_offs + o2;
    assert forall|x: nat, k: PacketKind| 0 <= x && #[trigger] opens_at(w.d, x, w.keys, kp, w.largest, k) && !passed_by(w.d, x) implies offs.contains(x) by {
        lemma_opens_inside(w, x, kp, k);
        if o1.contains(x) {
            let i = choose|i: int| 0 <= i < o1.len() && o1[i] == x;
            assert(offs[i] == x);
        } else {
            assert(h_offs.len() > o1.len() && stop <= x);
            if x == stop {
                assert(offs[o1.len() as int] == x);
            } else {
                lemma_next_at(w.d, stop, x);
                assert(end <= x);
                assert(o2.contains(x));
                let j = choose|j: int| 0 <= j < o2.len() && o2[j] == x;
                assert(offs[h_offs.len() + j] == x);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_none_head(w: PassCx, kp: Option<SpecKeyPhase>, rx: SpecRx, o1: Seq<nat>, stop: nat, h_offs: Seq<nat>)
    requires
        walk_placed(w.d, w.keys, kp, w.largest, rx.packets, rx.error, false, o1, stop),
        h_offs == if rx.error is Some { o1.push(stop) } else { o1 },
        rx.end >= w.d.len(),
        rx.end == if rx.error is Some { packet_after(w.d, stop) } else { w.d.len() },
    ensures
        none_left(w, 0, kp, h_offs),
{
    hide(opens_at);
    reveal(walk_placed);
    reveal(none_missed);
    reveal(stops_at);
    assert forall|x: nat, k: PacketKind| 0 <= x && #[trigger] opens_at(w.d, x, w.keys, kp, w.largest, k) && !passed_by(w.d, x) implies h_offs.contains(x) by {
        lemma_opens_inside(w, x, kp, k);
        if o1.contains(x) {
            let i = choose|i: int| 0 <= i < o1.len() && o1[i] == x;
            assert(h_offs[i] == x);
        } else {
            if x != stop {
                assert(packet_at(w.d, stop)) by {
                    reveal(refused_at);
                }
                lemma_next_at(w.d, stop, x);
            }
            assert(h_offs[o1.len() as int] == stop);
        }
    }
}

/// With no key phase, a datagram too short to pass the integrity limit leaves nothing unopened (RFC 9001 §6.6).
pub proof fn lemma_none_within(w: PassCx, off: nat, f: nat)
    requires
        w.d.len() <= MAX_UDP_PAYLOAD,
        w.keys.len() == 3,
        w.largest.len() == 3,
        off <= w.d.len(),
        f + (w.d.len() - off) <= integ_limit(),
    ensures
        !all_over(w, off, None, f),
    decreases w.d.len() - off,
{
    hide(rfc_unprotect_kp);
    if off < w.d.len() {
        lemma_open_next(w, off, None, f);
        let r = open_next_kp(w, off, None, f);
        super::p4d_pipe::lemma_unprotect_kp_none(w.d.skip(off as int), w.keys, f, w.largest, w.nn, w.now, w.pto, w.nn, w.now, w.pto);
        lemma_none_within(w, r.4, r.3);
    }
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
        offs == offs_from(w, off, kp, f),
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
    hide(refused_at);
    hide(opened_at);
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

/// What `lemma_flat` says of the packets and the marks `r`.
#[verifier::opaque]
spec fn flat_so(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>, r: (Seq<SpecPlain>, Seq<bool>)) -> bool {
    let t = rx_time(c0, w.now);
    let all = all_from(w, off, kp, f);
    let k = r.0.len() - ps.len();
    &&& 0 <= k <= all.len()
    &&& r.0 == ps + heads(all.take(k))
    &&& r.1.take(ps.len() as int) == took
    &&& flat_told(c0, n, w.path, w.d.len() as usize, t, r.0, r.1, ps.len() as int, all.take(k))
    &&& n.v_phase_spec() is Open && !all_over(w, off, kp, f) ==> k == all.len()
    &&& r.1 == took + flat_marks(w, m, off, kp, f, n, kp1, f1)
}

/// What it asks.
#[verifier::opaque]
spec fn flat_from(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>) -> bool {
    &&& passes(w, m, off, kp, f, n, kp1, f1)
    &&& m.v_phase_spec() is Open
    &&& conn_inv(m)
    &&& so_far(c0, w.path, rx_time(c0, w.now), ps, took, m)
    &&& rx_time(m, w.now) == rx_time(c0, w.now)
    &&& ps.len() > 0
    &&& first_id(w.d, ps[0].dcid)
    &&& off > 0
    &&& (off < w.d.len() ==> packet_at(w.d, off) && w.d.len() <= MAX_UDP_PAYLOAD)
    &&& w.keys.len() == 3
    &&& w.largest.len() == 3
}

/// The pass at `off` lists `x`, which `qs` and `tk` have behind `ps` and `took`, and leaves the connection `b`.
#[verifier::opaque]
spec fn flat_step(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>, b: SpecConn, qs: Seq<SpecPlain>, tk: Seq<bool>, x: (SpecPlain, bool)) -> bool {
    let o = open_next_kp(w, off, kp, f);
    let (t, len) = (rx_time(c0, w.now), w.d.len() as usize);
    &&& m.v_phase_spec() is Open && off < w.d.len() && !rx_over(kp, f) && off < o.4 <= w.d.len()
    &&& ps.len() > 0 && ps.len() == took.len()
    &&& o.0.len() > 0 || o.1 is Some
    &&& b == next_state(w, m, off, kp, f, n, kp1, f1)
    &&& all_from(w, off, kp, f) == seq![x] + all_from(w, o.4, o.2, o.3)
    &&& qs == ps.push(x.0) && tk.len() == qs.len() && tk.take(ps.len() as int) == took
    &&& tk == took.push(o.0.len() > 0 && marks_of(m, b, w.path, len, w.now, o.0, o.1)[0])
    &&& x.1 ==> !tk.last()
    &&& b.rx_log == c0.rx_log + marked_pkts(w.path, t, c0.out_log.len(), qs, tk)
    &&& b.out_log == c0.out_log
    &&& !tk.last() && (b.v_phase_spec() is Open || !x.1) ==> dropped_open(c0, w.path, len, t, qs, tk, ps.len() as int)
}

/// No pass follows.
#[verifier::spinoff_prover]
proof fn lemma_so_stop(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        flat_from(c0, w, m, off, kp, f, n, kp1, f1, ps, took),
        !(off < w.d.len() && !rx_over(kp, f)),
    ensures
        flat_so(c0, w, m, off, kp, f, n, kp1, f1, ps, took, (ps, took)),
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(open_next_kp);
    hide(passes);
    hide(all_from);
    reveal(flat_from);
    reveal(flat_so);
    lemma_so_far_logs(c0, w.path, rx_time(c0, w.now), ps, took, m);
    assert(took.take(ps.len() as int) =~= took);
    assert(off < w.d.len() ==> all_over(w, off, kp, f));
    lemma_flat_stop(c0, w, m, off, kp, f, n, kp1, f1, ps, took);
    assert(took =~= took + flat_marks(w, m, off, kp, f, n, kp1, f1));
}

/// The pass at `off` listed nothing.
#[verifier::spinoff_prover]
proof fn lemma_so_skip(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>, r: (Seq<SpecPlain>, Seq<bool>))
    requires
        m.v_phase_spec() is Open && off < w.d.len() && !rx_over(kp, f),
        ({
            let o = open_next_kp(w, off, kp, f);
            &&& off < o.4 <= w.d.len() && o.0.len() == 0 && o.1 is None
            &&& all_from(w, off, kp, f) == all_from(w, o.4, o.2, o.3)
            &&& flat_so(c0, w, m, o.4, o.2, o.3, n, kp1, f1, ps, took, r)
        }),
    ensures
        flat_so(c0, w, m, off, kp, f, n, kp1, f1, ps, took, r),
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(open_next_kp);
    hide(passes);
    hide(all_from);
    reveal(flat_so);
}

/// The connection ended with the pass.
#[verifier::spinoff_prover]
proof fn lemma_so_last(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>, b: SpecConn, qs: Seq<SpecPlain>, tk: Seq<bool>, x: (SpecPlain, bool))
    requires
        flat_step(c0, w, m, off, kp, f, n, kp1, f1, ps, took, b, qs, tk, x),
        !(b.v_phase_spec() is Open),
        n == b,
    ensures
        flat_so(c0, w, m, off, kp, f, n, kp1, f1, ps, took, (qs, tk)),
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(open_next_kp);
    hide(passes);
    hide(all_from);
    reveal(flat_step);
    reveal(flat_so);
    let o = open_next_kp(w, off, kp, f);
    lemma_flat_last(c0, n, w.path, w.d.len() as usize, rx_time(c0, w.now), ps, took, qs, tk, x, all_from(w, off, kp, f));
    assert(flat_marks(w, b, o.4, o.2, o.3, n, kp1, f1).len() == 0);
    assert(tk =~= took + flat_marks(w, m, off, kp, f, n, kp1, f1));
}

/// The pass, and those behind it.
#[verifier::spinoff_prover]
proof fn lemma_so_join(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>, b: SpecConn, qs: Seq<SpecPlain>, tk: Seq<bool>, x: (SpecPlain, bool), r: (Seq<SpecPlain>, Seq<bool>))
    requires
        flat_step(c0, w, m, off, kp, f, n, kp1, f1, ps, took, b, qs, tk, x),
        b.v_phase_spec() is Open,
        ({
            let o = open_next_kp(w, off, kp, f);
            flat_so(c0, w, b, o.4, o.2, o.3, n, kp1, f1, qs, tk, r)
        }),
    ensures
        flat_so(c0, w, m, off, kp, f, n, kp1, f1, ps, took, r),
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(open_next_kp);
    hide(passes);
    hide(all_from);
    reveal(flat_step);
    reveal(flat_so);
    let o = open_next_kp(w, off, kp, f);
    lemma_flat_join(c0, n, w.path, w.d.len() as usize, rx_time(c0, w.now), ps, took, qs, tk, x, r.0, r.1, all_from(w, o.4, o.2, o.3), all_from(w, off, kp, f));
    assert(r.1 =~= took + flat_marks(w, m, off, kp, f, n, kp1, f1));
}

/// The pass at `off`, one of a list: what it leaves, and that the rest can go on from there.
#[verifier::spinoff_prover]
proof fn lemma_so_step(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>, b: SpecConn) -> (r: (Seq<SpecPlain>, Seq<bool>, (SpecPlain, bool)))
    requires
        flat_from(c0, w, m, off, kp, f, n, kp1, f1, ps, took),
        off < w.d.len() && !rx_over(kp, f),
        ({
            let o = open_next_kp(w, off, kp, f);
            &&& off < o.4 <= w.d.len()
            &&& o.4 < w.d.len() ==> packet_at(w.d, o.4)
            &&& o.0.len() <= 1 && (o.0.len() > 0 || o.1 is Some) && (o.1 is Some ==> o.0.len() == 0)
            &&& b == next_state(w, m, off, kp, f, n, kp1, f1)
            &&& conn_step_pass(m, b, w.path, w.d.len() as usize, o.0, o.1, w.now, w.rand, false)
            &&& conn_inv(b)
            &&& passes(w, b, o.4, o.2, o.3, n, kp1, f1)
            &&& all_from(w, off, kp, f) == seq![if o.0.len() > 0 { (o.0[0], false) } else { ((o.1->0).1, true) }] + all_from(w, o.4, o.2, o.3)
        }),
    ensures
        flat_step(c0, w, m, off, kp, f, n, kp1, f1, ps, took, b, r.0, r.1, r.2),
        ({
            let o = open_next_kp(w, off, kp, f);
            &&& b.v_phase_spec() is Open ==> flat_from(c0, w, b, o.4, o.2, o.3, n, kp1, f1, r.0, r.1)
            &&& !(b.v_phase_spec() is Open) ==> n == b
        }),
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(open_next_kp);
    hide(passes);
    hide(all_from);
    reveal(flat_from);
    reveal(flat_step);
    let o = open_next_kp(w, off, kp, f);
    lemma_so_far_logs(c0, w.path, rx_time(c0, w.now), ps, took, m);
    let r = lemma_flat_one(c0, w, m, b, off, kp, f, ps, took);
    if b.v_phase_spec() is Open {
        lemma_pass_clock(m, b, w.path, w.d.len() as usize, o.0, o.1, w.now, w.rand, false);
        assert(r.0[0] == ps[0]);
    } else {
        lemma_flat_ended(w, b, o.4, o.2, o.3, n, kp1, f1);
    }
    r
}

/// `lemma_flat`, pass by pass, on what it asks and says as one each: matched part by part at each call they are costly (rlimit).
#[verifier::spinoff_prover]
proof fn lemma_flat_on(c0: SpecConn, w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn, kp1: Option<SpecKeyPhase>, f1: nat,
    ps: Seq<SpecPlain>, took: Seq<bool>) -> (r: (Seq<SpecPlain>, Seq<bool>))
    requires
        flat_from(c0, w, m, off, kp, f, n, kp1, f1, ps, took),
    ensures
        flat_so(c0, w, m, off, kp, f, n, kp1, f1, ps, took, r),
    decreases w.d.len() - off,
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(open_next_kp);
    hide(passes);
    hide(all_from);
    if !(off < w.d.len() && !rx_over(kp, f)) {
        lemma_so_stop(c0, w, m, off, kp, f, n, kp1, f1, ps, took);
        return (ps, took);
    }
    let o = open_next_kp(w, off, kp, f);
    assert(m.v_phase_spec() is Open && conn_inv(m) && passes(w, m, off, kp, f, n, kp1, f1) && packet_at(w.d, off) && w.d.len() <= MAX_UDP_PAYLOAD
        && w.keys.len() == 3 && w.largest.len() == 3) by {
        reveal(flat_from);
    }
    let b = lemma_flat_unroll(w, m, off, kp, f, n, kp1, f1);
    if o.0.len() == 0 && o.1 is None {
        assert(flat_from(c0, w, m, o.4, o.2, o.3, n, kp1, f1, ps, took)) by {
            reveal(flat_from);
        }
        let r = lemma_flat_on(c0, w, m, o.4, o.2, o.3, n, kp1, f1, ps, took);
        lemma_so_skip(c0, w, m, off, kp, f, n, kp1, f1, ps, took, r);
        return r;
    }
    let (qs, tk, x) = lemma_so_step(c0, w, m, off, kp, f, n, kp1, f1, ps, took, b);
    if !(b.v_phase_spec() is Open) {
        lemma_so_last(c0, w, m, off, kp, f, n, kp1, f1, ps, took, b, qs, tk, x);
        return (qs, tk);
    }
    let r = lemma_flat_on(c0, w, b, o.4, o.2, o.3, n, kp1, f1, qs, tk);
    lemma_so_join(c0, w, m, off, kp, f, n, kp1, f1, ps, took, b, qs, tk, x, r);
    r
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
            &&& r.1 == took + flat_marks(w, m, off, kp, f, n, kp1, f1)
        }),
{
    hide(conn_step_pass);
    hide(conn_inv);
    hide(open_next_kp);
    hide(passes);
    hide(all_from);
    assert(flat_from(c0, w, m, off, kp, f, n, kp1, f1, ps, took)) by {
        reveal(flat_from);
    }
    let r = lemma_flat_on(c0, w, m, off, kp, f, n, kp1, f1, ps, took);
    reveal(flat_so);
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
            &&& r.1 == took.push(o.0.len() > 0 && marks_of(m, b, w.path, w.d.len() as usize, w.now, o.0, o.1)[0])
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
                &&& b == next_state(w, m, off, kp, f, n, kp1, f1)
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

proof fn lemma_pass_clock(m: SpecConn, b: SpecConn, path: PathId, len: usize, qs: Seq<SpecPlain>, e: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>, first: bool)
    requires
        conn_step_pass(m, b, path, len, qs, e, now, rand, first),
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
        r.1 == took.push(qs.len() > 0 && marks_of(m, b, w.path, len, w.now, qs, e)[0]),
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
        took == marks_of(m, b, path, len, now, qs, e),
        took.len() == qs.len(),
        crate::conn::conn_marked(m, b, path, len, qs, e, took),
        b.v_phase_spec() is Open ==> b.v_dgram_took(m, path, qs, took),
        b.rx_log == m.rx_log + marked_pkts(path, rx_time(m, now), m.out_log.len(), qs, took),
{
    reveal(crate::rfc_conn::conn_took_logged);
    let t0 = choose|took: Seq<bool>| took.len() == qs.len() && #[trigger] b.v_dgram_in(m, qs, took, e) && (b.v_phase_spec() is Open ==> b.v_dgram_took(m, path,
        qs, took)) && crate::rfc_conn::conn_took_logged(m, b, path, len, now, qs, e, took);
    assert(marks_ok(m, b, path, len, now, qs, e, t0));
    marks_of(m, b, path, len, now, qs, e)
}

} // verus!
