//! What of `received_ok`'s clauses on the packets of a datagram (`all_opened`, `errors_seen`) is not proved for the life that the datagram began: `first_out::all_first_heard`
//! says of each Initial of it that it is an act or why not, and here that is brought to the life with loss recovery's acts and to the master's own words, but for the packets of
//! `first_corner`. `assembly::unproved` asks for the two clauses of those alone (carryover cl-recv). `packets_left.rs` has the lives that were there before.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_rest::*;
use crate::first_out::*;
use crate::heard::*;
use crate::heard_fold::lemma_nth_off;
use crate::lives::ticks_ok;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::progress::*;
use crate::master::*;
use crate::met_run::act_since;
use crate::packets_left::*;
use crate::strip::*;
use crate::theorem::*;
use quic::api_spec::opened::unprotected_at;
use quic::conn::space_idx;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
use quictls::api_spec::qs_first::*;
use quictls::keys::rfc_initial_keys;
use quictls::api_spec::qs_where::judged_after;
use quictls::cids::initial_od;

verus! {

// =====================================================================================================================
// The corners
// =====================================================================================================================

/// An act of `b` from the `e`th on opened a packet in front of `off` of `h[at]`, or of an earlier datagram.
pub open spec fn opened_later(b: Seq<Act>, e: int, at: int, off: nat) -> bool {
    exists|i: int| e <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at: m, off: o, .. } && (m < at || m == at && o < off))
}

/// The number of the packet `p` at `off` of `h[at]` was refused at its turn, `x` acts into the life, for a full record, and by the offsets in the acts it was not
/// its turn, which the master asks for. For a packet not in error the datagram's own `e` acts are in order: only an act after them can be out of it.
pub open spec fn full_oddly(h: Seq<Ev>, l: Life, at: int, off: nat, p: SpecPlain, bad: bool, x: int, e: int) -> bool {
    &&& first_turn(l, ev_data(h[at]), judged_after(ev_data(h[at]), off, bad), x)
    &&& full_record(h, l.acts.take(x), PacketKind::Initial, p.pn)
    &&& !in_order_at(in_turn(h, l, at), x, at, off)
    &&& bad || opened_later(in_turn(h, l, at), e, at, off)
}

/// Where nothing is proved of the packet at `off` of `h[at]`, that opens as `p` or is in error (`bad`), for life `l`, which `h[at]` began and which did its first `e` acts with it:
/// - it is in error, and a later one of the datagram is (row gate-walk-errors);
/// - its number was refused out of order (`full_oddly`): it is in error, or an act after the datagram's opened a packet in front of it.
pub open spec fn first_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, off: nat, p: SpecPlain, bad: bool, e: int) -> bool {
    ||| bad && first_behind(ev_data(h[at]), off)
    ||| exists|x: int| 0 <= x <= e && #[trigger] full_oddly(h, l, at, off, p, bad, x, e)
}

/// The corners of a packet of generation `g` for the life `l` that `h[at]` began, by its acts without loss recovery's.
#[verifier::opaque]
pub open spec fn first_corner(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool) -> bool {
    exists|e: int| #[trigger] birth_acts(l, at, e) && first_left(h, cfg, l, at, off, p, bad, e)
}

// =====================================================================================================================
// What the master asks for
// =====================================================================================================================

/// After its first act alone a life has the Initial keys and no others.
#[verifier::spinoff_prover]
proof fn lemma_initial_alone(h: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, k: PacketKind, g: nat)
    requires
        a.len() == 1,
        a[0] is Opened || a[0] is Refused,
        !(k is Initial),
    ensures
        keys_of(h, cfg, z, a, k, g) is None,
{
    reveal_with_fuel(tls, 2);
    assert(a.last() == a[0]);
    assert(tls(h, cfg, z, a).1.len() == 0);
}

/// An Initial that the master asks for is one that the server saw: both read its number with none known (`progress::read_against`).
#[verifier::spinoff_prover]
proof fn lemma_asked_shows(h: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        asked_for(h, cfg, z, a, at, off, g, p, bad),
        born(z) == at,
        p.kind is Initial,
        initial_od(ev_data(h[at])) == Some(z.odcid),
    ensures
        first_shows(ev_data(h[at]), off, p, bad),
{
    let d = ev_data(h[at]);
    let k = p.kind;
    if g != 0 {
        lemma_no_key(h, cfg, z, a, d, off, k, g, None);
    }
    crate::heard_fold::lemma_unprotect_same(h, cfg, z, a, d, off, k, g, None, rfc_initial_keys(z.odcid));
    lemma_packet_there(d, off);
    reveal(first_shows);
}

/// So of the first datagram it asks for Initials.
#[verifier::spinoff_prover]
proof fn lemma_asks_initial(h: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        asked_for(h, cfg, z, a, at, off, g, p, bad),
        a.len() == 1,
        a[0] is Opened || a[0] is Refused,
    ensures
        p.kind is Initial,
        p.scid == first_scid(a),
{
    if !(p.kind is Initial) {
        lemma_initial_alone(h, cfg, z, a, p.kind, g);
        lemma_no_key(h, cfg, z, a, ev_data(h[at]), off, p.kind, g, read_against(z, a, at, p.kind));
    }
}

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// The acts of the datagram are of its turn.
#[verifier::spinoff_prover]
proof fn lemma_birth_in(h: Seq<Ev>, l: Life, at: int, e: int)
    requires
        birth_acts(l, at, e),
    ensures
        e <= in_turn(h, l, at).len() <= l.acts.len(),
        in_turn(h, l, at) == l.acts.take(in_turn(h, l, at).len() as int),
{
    let t = next_clock(h, at);
    if until_tick(l, t) is Some {
        let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
        assert(l.acts[i] is Tick);
    } else {
        assert(l.acts.take(l.acts.len() as int) =~= l.acts);
    }
}

proof fn lemma_packet_there(d: Seq<u8>, off: nat)
    requires
        packet_at(d, off),
    ensures
        quic::api_spec::opened::packet_at(d, off),
{
    let m = choose|m: nat| #[trigger] nth_off(d, m) == off;
    lemma_nth_off(d, m);
    assert(quic::api_spec::opened::nth_off(d, m) == off);
}

/// The first act is the same on both sides.
#[verifier::spinoff_prover]
proof fn lemma_front(l: Life, z: Life)
    requires
        same_life(l, z),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
    ensures
        z.acts.len() > 0,
        z.acts[0] is Opened || z.acts[0] is Refused,
        first_scid(z.acts) == first_scid(l.acts),
        strip(l.acts.take(1)) == strip(z.acts.take(1)),
{
    reveal(same_life);
    lemma_strip_len(l.acts);
    lemma_strip_len(z.acts);
    assert(blank(l.acts[0]) == blank(z.acts[0])) by {
        assert(strip(l.acts)[0] == strip(z.acts)[0]);
    }
    reveal_with_fuel(strip, 2);
    assert(l.acts.take(1).drop_last() =~= Seq::<Act>::empty());
    assert(z.acts.take(1).drop_last() =~= Seq::<Act>::empty());
}

/// An empty record is not full.
#[verifier::spinoff_prover]
proof fn lemma_not_full(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        a.len() == 0,
    ensures
        !full_record(h, a, k, pn),
{
    if forgotten(a, k, pn) {
        let m = choose|m: int| 0 <= m <= a.len() && #[trigger] below_runs(a.take(m), k, pn);
        let s = choose|s: Seq<u64>| #[trigger] s.len() == quic::ack_track::MAX_ACK_RANGES && (forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]) && (forall|
            i: int,
        |
            0 <= i < s.len() ==> pn < #[trigger] s[i] && was_opened(a.take(m), k, s[i]) && !was_opened(a.take(m), k, (s[i] - 1) as u64));
        assert(was_opened(a.take(m), k, s[0]));
    }
}

/// A number refused at its turn, `x` acts into the life: the master has the reason.
#[verifier::spinoff_prover]
proof fn lemma_number_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, c: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, bad: bool, x: int)
    requires
        strip(c) == strip(b),
        starts(c) && starts(b),
        c.len() > 0 && b.len() > 0,
        strip(c.take(1)) == strip(b.take(1)),
        !is_rec(b[0]),
        0 <= x <= c.len(),
        c.take(x) == l.acts.take(x),
        p.kind is Initial,
        was_opened(l.acts.take(x), PacketKind::Initial, p.pn) || full_record(h, l.acts.take(x), PacketKind::Initial, p.pn) && in_order_at(c, x, at, off),
    ensures
        seen_to(h, cfg, z, b.take(1), b, at, off, p, bad),
{
    let k = p.kind;
    if was_opened(l.acts.take(x), k, p.pn) {
        let y = c.take(x);
        let i = choose|i: int| 0 <= i < y.len() && ((#[trigger] y[i]) matches Act::Opened { p: q, .. } && q.kind == k && q.pn == p.pn);
        assert(c[i] == y[i]);
        assert(was_opened(c, k, p.pn));
        lemma_blind_opened(c, b, k, p.pn);
    } else {
        if x == 0 {
            lemma_not_full(h, c.take(x), k, p.pn);
        }
        let n = lemma_cut_past(c, b, 1, 1, x);
        assert(starts(c.take(x)) && starts(b.take(n)));
        lemma_full_too(h, c.take(x), b.take(n), k, p.pn);
        lemma_order_too(c, b, x, n, at, off);
        assert(full_record(h, b.take(n), k, p.pn) && in_order_at(b, n, at, off));
        assert(passed_over(h, cfg, z, b.take(1), b, at, off, p));
    }
}

/// An act of the datagram, with loss recovery's too.
#[verifier::spinoff_prover]
proof fn lemma_was_act(l: Life, c: Seq<Act>, b: Seq<Act>, at: int, e: int, p: SpecPlain)
    requires
        strip(c) == strip(b),
        0 <= e <= c.len(),
        c.len() <= l.acts.len() && c == l.acts.take(c.len() as int),
        act_since(l, 0, e as nat, at, p),
    ensures
        was_opened(b, p.kind, p.pn),
{
    let i = choose|i: int| 0 <= i < e && e <= l.acts.len() && ((#[trigger] l.acts[i]) matches Act::Opened { at: n, p: q, .. } && n == at && q == p);
    assert(c[i] == l.acts[i]);
    assert(was_opened(c, p.kind, p.pn));
    lemma_blind_opened(c, b, p.kind, p.pn);
}

// =====================================================================================================================
// One packet
// =====================================================================================================================

/// The datagram's acts are in order at a packet of it that its turn divides them by, so the turn's are if none after them opened a packet in front.
#[verifier::spinoff_prover]
proof fn lemma_in_order(h: Seq<Ev>, l: Life, at: int, off: nat, x: int, e: int)
    requires
        birth_acts(l, at, e),
        0 <= x <= e,
        cut_places(l, x, e, off),
        !opened_later(in_turn(h, l, at), e, at, off),
    ensures
        in_order_at(in_turn(h, l, at), x, at, off),
{
    lemma_birth_in(h, l, at, e);
    let b = in_turn(h, l, at);
    assert forall|i: int| 0 <= i < x implies ((#[trigger] b[i]) matches Act::Opened { at: m, off: o, .. } ==> m < at || m == at && o < off) by {
        assert(b[i] == l.acts[i]);
    }
    assert forall|i: int| x <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { at: m, off: o, .. } ==> m > at || m == at && o >= off) by {
        assert(b[i] == l.acts[i]);
        if i >= e && b[i] is Opened && (b[i]->Opened_at < at || b[i]->Opened_at == at && b[i]->Opened_off < off) {
            assert(opened_later(b, e, at, off));
        }
    }
}

/// Outside the corners the answer is an act, or a number refused in order.
#[verifier::spinoff_prover]
proof fn lemma_first_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool) -> (r: (int, int))
    requires
        first_heard(h, cfg, l, at),
        same_life(l, z),
        life_timed(h, l),
        life_timed(h, z),
        !over_then(h, cfg, z, in_turn(h, z, at), at),
        !first_corner(h, cfg, l, at, off, g, p, bad),
        p.kind is Initial,
        first_shows(ev_data(h[at]), off, p, bad),
        dcid_of(ev_data(h[at])) == Some(p.dcid),
        p.scid == first_scid(l.acts),
    ensures
        birth_acts(l, at, r.0),
        !bad && act_since(l, 0, r.0 as nat, at, p) || 0 <= r.1 <= r.0 && (was_opened(l.acts.take(r.1), PacketKind::Initial, p.pn) || full_record(
            h, l.acts.take(r.1), PacketKind::Initial, p.pn) && in_order_at(in_turn(h, l, at), r.1, at, off)),
{
    reveal(first_heard);
    let d = ev_data(h[at]);
    let e = choose|e: int| #[trigger] birth_acts(l, at, e) && (was_over(h, cfg, l, e, at + 1) && had_by(l, at + 1, e) || forall|off: nat, p: SpecPlain, bad: bool| #[trigger]
        first_shows(d, off, p, bad) ==> !bad && act_since(l, 0, e as nat, at, p) || first_reason(h, l, d, e, off, p, bad));
    if was_over(h, cfg, l, e, at + 1) && had_by(l, at + 1, e) {
        crate::packets_left::lemma_over_carried(h, cfg, l, z, at, at + 1, e);
    }
    assert(!first_left(h, cfg, l, at, off, p, bad, e)) by {
        reveal(first_corner);
    }
    assert(p.dcid == l.odcid);
    if !bad && act_since(l, 0, e as nat, at, p) {
        (e, 0)
    } else {
        let y = judged_after(d, off, bad);
        let x = choose|x: int| 0 <= x <= e && #[trigger] first_turn(l, d, y, x) && (was_opened(l.acts.take(x), PacketKind::Initial, p.pn) || full_record(
            h, l.acts.take(x), PacketKind::Initial, p.pn)) && cut_places(l, x, e, y);
        assert(!full_oddly(h, l, at, off, p, bad, x, e));
        if !bad && full_record(h, l.acts.take(x), PacketKind::Initial, p.pn) {
            lemma_in_order(h, l, at, off, x, e);
        }
        (e, x)
    }
}

/// **One packet of the datagram that began life `ys[j]`**, which is `z` with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_first_met(h: Seq<Ev>, cfg: SpecConfig, ys: Seq<Life>, j: int, z: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        all_first_heard(h, cfg, ys),
        0 <= j < ys.len(),
        same_life(ys[j], z),
        life_timed(h, ys[j]),
        life_timed(h, z),
        z.acts.len() > 0,
        born(z) == at,
        0 <= at < h.len() && h[at] is Recv,
        !first_corner(h, cfg, ys[j], at, off, g, p, bad),
    ensures
        packet_met(h, cfg, z, z.acts.take(1), in_turn(h, z, at), at, off, g, p, bad),
{
    let l = ys[j];
    let a = z.acts.take(1);
    lemma_blind_ends(h, l, z);
    assert(1 <= at && first_heard(h, cfg, l, at)) by {
        reveal(all_first_heard);
        assert(ys[j] == ys[j] && h[at] == h[at]);
    }
    lemma_front(l, z);
    assert(a[0] == z.acts[0]);
    if asked_for(h, cfg, z, a, at, off, g, p, bad) {
        lemma_asks_initial(h, cfg, z, a, at, off, g, p, bad);
        assert(initial_od(ev_data(h[at])) == Some(z.odcid)) by {
            reveal(first_heard);
            reveal(same_life);
        }
        lemma_asked_shows(h, cfg, z, a, at, off, g, p, bad);
        if over_then(h, cfg, z, in_turn(h, z, at), at) {
            return;
        }
        let (e, x) = lemma_first_said(h, cfg, l, z, at, off, g, p, bad);
        lemma_first_seen(h, cfg, l, z, at, off, p, bad, e, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_first_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, off: nat, p: SpecPlain, bad: bool, e: int, x: int)
    requires
        same_life(l, z),
        life_timed(h, l),
        life_timed(h, z),
        birth_acts(l, at, e),
        z.acts.len() > 0,
        strip(l.acts.take(1)) == strip(z.acts.take(1)),
        p.kind is Initial,
        !bad && act_since(l, 0, e as nat, at, p) || 0 <= x <= e && (was_opened(l.acts.take(x), PacketKind::Initial, p.pn) || full_record(
            h, l.acts.take(x), PacketKind::Initial, p.pn) && in_order_at(in_turn(h, l, at), x, at, off)),
    ensures
        seen_to(h, cfg, z, z.acts.take(1), in_turn(h, z, at), at, off, p, bad),
{
    let (c, b) = (in_turn(h, l, at), in_turn(h, z, at));
    lemma_birth_in(h, l, at, e);
    lemma_turn_alike(h, l, z, at);
    lemma_turn_front(h, l, z, at, c, b);
    if !bad && act_since(l, 0, e as nat, at, p) {
        lemma_was_act(l, c, b, at, e, p);
    } else {
        assert(c.take(x) =~= l.acts.take(x));
        assert(c.take(1) =~= l.acts.take(1));
        lemma_number_refused(h, cfg, l, z, c, b, at, off, p, bad, x);
    }
}

/// The turn of the datagram has the life's first act.
#[verifier::spinoff_prover]
proof fn lemma_turn_front(h: Seq<Ev>, l: Life, z: Life, at: int, c: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, z, c, b),
        c.len() > 0,
        z.acts.len() > 0,
        starts(z.acts),
        b == in_turn(h, z, at),
    ensures
        b.len() > 0,
        b[0] == z.acts[0],
        b.take(1) == z.acts.take(1),
        !is_rec(b[0]),
{
    lemma_strip_len(c);
    lemma_strip_len(b);
    assert(strip(c).len() > 0);
    assert(b.len() > 0);
    assert(b[0] == z.acts[0]);
    assert(b.take(1) =~= z.acts.take(1));
}

} // verus!
