//! For `master::gone_ok`, a close of ours never sent that the limit of §8.1 could not hold back: the connection had taken a Handshake packet,
//! the last one too, so its path was validated, or the last packet is an Initial of a datagram of 1200 bytes or more, which leaves
//! room for one whatever had gone before (RFC 9000 §8.1, §14.1), for all of that had gone before it came (`dgram_order`). So no
//! view finds the slot held back after that packet, and the period that the server does not keep for a send it has not made is the wait
//! it kept (`gone_held::lemma_held_timed`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{lemma_amps_upto, lemma_recv_more, lives_lawful, recv_by, sent_lawful};
use crate::amps_low::{counting, lemma_lows_upto, lows_told, slot_low};
use crate::exact::*;
use crate::gone::*;
use crate::gone_held::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_told::*;
use crate::home_rtt::{stayed, tps_as};
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::amp::{lacks_room, recv_sum, sent_sum};
use quic::api_spec::path_heard::tr;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::conn::CLOSE_DATAGRAM_MAX;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// A Handshake packet was opened before act `n`: the client's address was proved (RFC 9000 §8.1).
pub open spec fn shaken_before(a: Seq<Act>, n: int) -> bool {
    exists|i: int| 0 <= i < n && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake)
}

/// Act `s` opened an Initial packet of a datagram of 1200 bytes or more, to an address that has been sent no more than a counter holds.
pub open spec fn initial_room(h: Seq<Ev>, l: Life, a: Seq<Act>, s: int) -> bool {
    &&& a[s] matches Act::Opened { at: o, p, .. } && p.kind is Initial && 0 <= o < h.len() && h[o] is Recv && ev_data(h[o]).len()
        >= MIN_INITIAL_DATAGRAM
    &&& forall|x: Addr| #[trigger] one_address(h, l, x) ==> bytes_to(h, a, x) + CLOSE_DATAGRAM_MAX <= u64::MAX
}

/// A packet that may close, with nothing of ours sent after it, and a close for it that had room.
pub open spec fn fits_close_at(h: Seq<Ev>, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& crate::gone_first::took_far(h, a, s)
    &&& forall|i: int| s < i < a.len() ==> !((#[trigger] a[i]) is Sent)
    &&& !end_told_late(h, a, at) && !asked_ever(h, a)
    &&& time_of(h, a) < u64::MAX
    &&& shaken_before(a, s + 1) || initial_room(h, l, a, s)
}

/// Every datagram of ours of the acts went before the datagram of the packet that act `s` opened, if that is an Initial
/// (`dgram_order`: of every life).
pub open spec fn went_before(a: Seq<Act>, s: int) -> bool {
    crate::dgram_order::opened_initial(a[s]) ==> forall|k: int| 0 <= k < a.len() ==> ((#[trigger] a[k]) matches Act::Sent { at, .. } ==> at
        < a[s]->Opened_at)
}

pub open spec fn closed_fits(h: Seq<Ev>, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] fits_close_at(h, l, a, at, s)
}

/// No Handshake packet of the peer's was opened.
#[verifier::opaque]
pub open spec fn unshaken(b: Seq<Act>) -> bool {
    forall|q: int| 0 <= q < b.len() ==> !((#[trigger] b[q]) matches Act::Opened { p, .. } && p.kind is Handshake)
}

/// Every datagram of ours went before the event `o`.
#[verifier::opaque]
pub open spec fn sent_below(b: Seq<Act>, o: int) -> bool {
    forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]) matches Act::Sent { at, .. } ==> at < o)
}

// =====================================================================================================================
// No challenge went
// =====================================================================================================================

proof fn lemma_asks_none(fs: Seq<Fr>, full: bool)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is PathChallenge),
    ensures
        asks_in(fs, full) == Seq::<(Seq<u8>, bool)>::empty(),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let d = fs.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !((#[trigger] d[i]).f is PathChallenge) by {
            assert(d[i] == fs[i]);
        }
        lemma_asks_none(d, full);
        assert(!(fs[fs.len() - 1].f is PathChallenge));
        assert(asks_in(fs, full) =~= Seq::<(Seq<u8>, bool)>::empty());
    }
}

/// Acts that sent no PATH_CHALLENGE, those that went on after them aside, sent no challenge to `x`.
proof fn lemma_no_asks(h: Seq<Ev>, b: Seq<Act>, x: Addr)
    requires
        !asked_ever(h, b),
    ensures
        asks_sent_to(h, b, x) == Seq::<(Seq<u8>, bool)>::empty(),
    decreases b.len(),
{
    if b.len() > 0 {
        let d = b.drop_last();
        let tail = match b.last() {
            Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
            _ => Seq::empty(),
        };
        assert(frames_out(h, b) == frames_out(h, d) + tail);
        assert(!asked_ever(h, d)) by {
            if asked_ever(h, d) {
                let i = choose|i: int| 0 <= i < frames_out(h, d).len() && (#[trigger] frames_out(h, d)[i]).f is PathChallenge;
                assert(frames_out(h, b)[i] == frames_out(h, d)[i]);
            }
        }
        lemma_no_asks(h, d, x);
        if let Act::Sent { at, ps, .. } = b.last() {
            if ev_peer(h[at]) == x {
                let fs = frames_of(ev_now(h[at]), x, ps);
                assert(fs == tail);
                assert forall|i: int| 0 <= i < fs.len() implies !((#[trigger] fs[i]).f is PathChallenge) by {
                    assert(frames_out(h, b)[frames_out(h, d).len() + i] == fs[i]);
                }
                lemma_asks_none(fs, ev_data(h[at]).len() >= 1200);
            }
        }
        assert(asks_sent_to(h, b, x) =~= Seq::<(Seq<u8>, bool)>::empty());
    }
}

/// Where no Handshake packet was opened and no challenge went, the address is not validated.
proof fn lemma_not_valid(h: Seq<Ev>, b: Seq<Act>, x: Addr)
    requires
        !asked_ever(h, b),
        forall|i: int| 0 <= i < b.len() ==> !((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind is Handshake),
    ensures
        !validated(h, b, x),
{
    reveal(answered_in);
    let c = since_drop(h, b, x);
    assert(!answered_in(h, c, x, false)) by {
        assert forall|i: int, d: Seq<u8>| !(0 <= i < c.len() && #[trigger] answered_by(c[i], d) && answer_counts(h, c.take(i), x, d, false)) by {
            if 0 <= i < c.len() {
                lemma_since_asks(h, b, x, i);
            }
        }
    }
}

/// ... nor to `x` by any act since the path there was last forgotten.
proof fn lemma_since_asks(h: Seq<Ev>, b: Seq<Act>, x: Addr, i: int)
    requires
        !asked_ever(h, b),
        0 <= i < since_drop(h, b, x).len(),
    ensures
        asks_sent_to(h, since_drop(h, b, x).take(i), x) == Seq::<(Seq<u8>, bool)>::empty(),
    decreases b.len(),
{
    let c = since_drop(h, b, x);
    assert(!asked_ever(h, c.take(i))) by {
        if asked_ever(h, c.take(i)) {
            lemma_since_part(h, b, x, i);
        }
    }
    lemma_no_asks(h, c.take(i), x);
}

/// A challenge among the acts since the path to `x` was forgotten is one of those sent.
proof fn lemma_since_part(h: Seq<Ev>, b: Seq<Act>, x: Addr, i: int)
    requires
        0 <= i <= since_drop(h, b, x).len(),
        asked_ever(h, since_drop(h, b, x).take(i)),
    ensures
        asked_ever(h, b),
{
    let c = since_drop(h, b, x);
    assert(c.take(c.len() as int) =~= c);
    lemma_asked_prefix(h, c, i);
    lemma_since_asked(h, b, x);
}

/// A prefix asks nothing that the whole does not.
proof fn lemma_asked_prefix(h: Seq<Ev>, c: Seq<Act>, i: int)
    requires
        0 <= i <= c.len(),
        asked_ever(h, c.take(i)),
    ensures
        asked_ever(h, c),
    decreases c.len() - i,
{
    if i == c.len() {
        assert(c.take(i) =~= c);
    } else {
        assert(c.take(i + 1).drop_last() =~= c.take(i));
        lemma_asked_on(h, c.take(i), c.take(i + 1));
        lemma_asked_prefix(h, c, i + 1);
    }
}

proof fn lemma_since_asked(h: Seq<Ev>, b: Seq<Act>, x: Addr)
    requires
        asked_ever(h, since_drop(h, b, x)),
    ensures
        asked_ever(h, b),
    decreases b.len(),
{
    let c = since_drop(h, b, x);
    if b.len() == 0 {
        assert(c =~= b);
    } else {
        let d = b.drop_last();
        if b.last() == (Act::Dropped { to: x }) {
            lemma_unsent_asked(h, d, x);
            lemma_asked_on(h, d, b);
        } else {
            let cd = since_drop(h, d, x);
            if asked_ever(h, cd) {
                lemma_since_asked(h, d, x);
                lemma_asked_on(h, d, b);
            } else {
                lemma_asked_pushed(h, cd, d, b.last());
                assert(b =~= d.push(b.last()));
            }
        }
    }
}

proof fn lemma_unsent_asked(h: Seq<Ev>, b: Seq<Act>, x: Addr)
    requires
        asked_ever(h, unsent_to(h, b, x)),
    ensures
        asked_ever(h, b),
    decreases b.len(),
{
    reveal(unsent_to);
    if b.len() == 0 {
        assert(unsent_to(h, b, x) =~= b);
    } else {
        let d = b.drop_last();
        let cd = unsent_to(h, d, x);
        if asked_ever(h, cd) {
            lemma_unsent_asked(h, d, x);
            lemma_asked_on(h, d, b);
        } else {
            assert(unsent_to(h, b, x) == cd || unsent_to(h, b, x) == cd.push(b.last()));
            lemma_asked_pushed(h, cd, d, b.last());
            assert(b =~= d.push(b.last()));
        }
    }
}

/// One act put behind other acts brings the same frames.
proof fn lemma_asked_pushed(h: Seq<Ev>, cd: Seq<Act>, d: Seq<Act>, a: Act)
    requires
        !asked_ever(h, cd),
        asked_ever(h, cd.push(a)),
    ensures
        asked_ever(h, d.push(a)),
{
    let (c, b) = (cd.push(a), d.push(a));
    assert(c.drop_last() =~= cd);
    assert(b.drop_last() =~= d);
    let tail = match a {
        Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
        _ => Seq::empty(),
    };
    assert(frames_out(h, c) == frames_out(h, cd) + tail);
    assert(frames_out(h, b) == frames_out(h, d) + tail);
    let n = choose|n: int| 0 <= n < frames_out(h, c).len() && (#[trigger] frames_out(h, c)[n]).f is PathChallenge;
    if n < frames_out(h, cd).len() {
        assert(frames_out(h, c)[n] == frames_out(h, cd)[n]);
        assert(asked_ever(h, cd));
    } else {
        let m = n - frames_out(h, cd).len();
        assert(frames_out(h, c)[n] == tail[m]);
        assert(frames_out(h, b)[frames_out(h, d).len() + m] == tail[m]);
    }
}

proof fn lemma_asked_on(h: Seq<Ev>, d: Seq<Act>, b: Seq<Act>)
    requires
        b.len() > 0,
        d == b.drop_last(),
        asked_ever(h, d),
    ensures
        asked_ever(h, b),
{
    let n = choose|n: int| 0 <= n < frames_out(h, d).len() && (#[trigger] frames_out(h, d)[n]).f is PathChallenge;
    let tail = match b.last() {
        Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
        _ => Seq::empty(),
    };
    assert(frames_out(h, b) == frames_out(h, d) + tail);
    assert(frames_out(h, b)[n] == frames_out(h, d)[n]);
}

// =====================================================================================================================
// The room
// =====================================================================================================================

/// What the first `n` of the acts `b` sent `x` is within three times what had come from there by `o`, where no address was proved
/// among them and every datagram of ours went before `o`.
proof fn lemma_sent_within(h: Seq<Ev>, m: Map<int, int>, j: int, b: Seq<Act>, n: int, x: Addr, o: int)
    requires
        0 <= n <= b.len(),
        0 <= o <= h.len(),
        !asked_ever(h, b),
        forall|i: int| 0 <= i < b.len() ==> !((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind is Handshake),
        forall|k: int| 0 <= k < b.len() ==> sent_lawful(h, m, j, b.take(k), #[trigger] b[k]),
        forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]) matches Act::Sent { at, .. } ==> 0 <= at < o),
    ensures
        bytes_to(h, b.take(n), x) <= 3 * recv_by(h, m, j, o, x),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_sent_within(h, m, j, b, k, x, o);
        let a = b.take(n);
        assert(a.drop_last() =~= b.take(k));
        assert(a.last() == b[k]);
        if let Act::Sent { at, .. } = b[k] {
            if ev_peer(h[at]) == x {
                assert(sent_lawful(h, m, j, b.take(k), b[k]));
                assert(!validated(h, b.take(k), x)) by {
                    assert(!asked_ever(h, b.take(k))) by {
                        if asked_ever(h, b.take(k)) {
                            lemma_asked_part(h, b, k);
                        }
                    }
                    assert forall|i: int| 0 <= i < b.take(k).len() implies !((#[trigger] b.take(k)[i]) matches Act::Opened { p, .. } && p.kind is Handshake) by {
                        assert(b.take(k)[i] == b[i]);
                    }
                    lemma_not_valid(h, b.take(k), x);
                }
                lemma_recv_more(h, m, m, j, at, o, x);
            }
        }
    } else {
        assert(b.take(0) =~= Seq::<Act>::empty());
    }
}

proof fn lemma_asked_part(h: Seq<Ev>, b: Seq<Act>, k: int)
    requires
        0 <= k <= b.len(),
        asked_ever(h, b.take(k)),
    ensures
        asked_ever(h, b),
    decreases b.len() - k,
{
    if k == b.len() {
        assert(b.take(k) =~= b);
    } else {
        assert(b.take(k + 1).drop_last() =~= b.take(k));
        lemma_asked_on(h, b.take(k), b.take(k + 1));
        lemma_asked_part(h, b, k + 1);
    }
}

/// Three times what came is not less than what went and a CONNECTION_CLOSE more.
proof fn lemma_has_room(t: Seq<quic::amp::AmpEv>, sent: nat, before: nat, len: nat)
    requires
        sent_sum(t) == sent,
        sent <= 3 * before,
        recv_sum(t) >= before + len,
        len >= MIN_INITIAL_DATAGRAM,
        sent + CLOSE_DATAGRAM_MAX <= u64::MAX,
    ensures
        !lacks_room(t, CLOSE_DATAGRAM_MAX as nat),
{
}

// =====================================================================================================================
// No view holds it back
// =====================================================================================================================

/// The acts at the view `p`, of the later `a`.
spec fn view_acts(run: Seq<SpecServer>, units: Seq<Unit>, p: int, j: int) -> Seq<Act> {
    led_of(run, units, p).0.ls[j].acts
}

/// A held view's acts stand in `a` in order, with no datagram of ours after `a`'s and no challenge.
proof fn lemma_view_sub(h: Seq<Ev>, b: Seq<Act>, f: Seq<Act>, a: Seq<Act>)
    requires
        quiet_since(b, f),
        strip(a) == strip(f),
        !asked_ever(h, a),
        starts(a) && starts(f),
    ensures
        !asked_ever(h, b),
        forall|k: int| 0 <= k < b.len() && !is_rec(#[trigger] b[k]) ==> exists|n: int| 0 <= n < a.len() && blank(#[trigger] a[n]) == blank(b[k]),
{
    reveal(quiet_since);
    assert forall|k: int| 0 <= k < b.len() && !is_rec(#[trigger] b[k]) implies exists|n: int| 0 <= n < a.len() && blank(#[trigger] a[n]) == blank(b[k]) by {
        assert(f[k] == b[k]) by {
            assert(b.is_prefix_of(f));
        }
        let n = lemma_place(a, f, k);
        assert(blank(a[n]) == blank(b[k]));
    }
    assert(!asked_ever(h, b)) by {
        if asked_ever(h, b) {
            assert(f.take(b.len() as int) =~= b) by {
                assert(b.is_prefix_of(f));
            }
            lemma_asked_part(h, f, b.len() as int);
            lemma_blind(h, a);
            lemma_blind(h, f);
        }
    }
}

/// The last packet's datagram is in the view that holds the close back.
proof fn lemma_view_has(h: Seq<Ev>, b: Seq<Act>, f: Seq<Act>, a: Seq<Act>, s: int) -> (v: int)
    requires
        quiet_since(b, f),
        strip(a) == strip(f),
        0 <= s < a.len() && a[s] is Opened,
    ensures
        0 <= v < b.len(),
        blank(b[v]) == blank(a[s]),
        strip(f.take(v)) == strip(a.take(s)),
{
    reveal(quiet_since);
    let v = lemma_place(f, a, s);
    assert(blank(f[v]) == blank(a[s]));
    assert(f[v] is Opened);
    assert(live_act(f[v]));
    assert(v < b.len());
    assert(b[v] == f[v]) by {
        assert(b.is_prefix_of(f));
    }
    v
}

/// The close was not held back at view `p`, where a Handshake packet came before the last, or was the last.
proof fn lemma_shaken_unheld(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, p: int, s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        0 <= p < i < units.len(),
        stays(run, c, p, i),
        holds_back(run[p], units[p], c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        quiet_since(view_acts(run, units, p, j), led_of(run, units, i).0.ls[j].acts),
        crate::gone_first::took_far(h, ls[j].acts.drop_last(), s),
        shaken_before(ls[j].acts.drop_last(), s + 1),
    ensures
        false,
{
    reveal(lift_from);
    let a = ls[j].acts.drop_last();
    let b = view_acts(run, units, p, j);
    let f = led_of(run, units, i).0.ls[j].acts;
    crate::gone_told::lemma_held_view(h, cfg, run, units, ts, p, c);
    if moved_about(h, ts[j]) {
        crate::blind_gone::lemma_moved(h, ts[j], ls[j]);
        assert(false);
    }
    assert(unshaken(b));
    assert(a[s] is Opened);
    let v = lemma_view_has(h, b, f, a, s);
    let q = choose|q: int| 0 <= q < s + 1 && ((#[trigger] a[q]) matches Act::Opened { p, .. } && p.kind is Handshake);
    reveal(quiet_since);
    reveal(unshaken);
    if q < s {
        let u = lemma_place(f, a, q);
        assert(blank(f[u]) == blank(a[q]));
        lemma_place_order(f, a, q, s, u, v);
        assert(b[u] == f[u]) by {
            assert(b.is_prefix_of(f));
        }
        assert(b[u] is Opened && b[u]->Opened_p.kind is Handshake);
    } else {
        assert(blank(b[v]) == blank(a[q]));
        assert(b[v] is Opened && b[v]->Opened_p.kind is Handshake);
    }
}

/// What the view's acts have of the later `a`, whose act `s` opened the last packet, an Initial, before which no Handshake packet was.
proof fn lemma_initial_side(h: Seq<Ev>, b: Seq<Act>, f: Seq<Act>, a: Seq<Act>, s: int, x: Addr) -> (v: int)
    requires
        quiet_since(b, f),
        strip(a) == strip(f),
        starts(a) && starts(f),
        crate::gone_first::took_far(h, a, s),
        !asked_ever(h, a),
        !shaken_before(a, s + 1),
        a[s] matches Act::Opened { at: o, p, .. } && p.kind is Initial && (forall|k: int| 0 <= k < a.len() ==> ((#[trigger] a[k]) matches Act::Sent { at, .. }
            ==> at < o)),
    ensures
        0 <= v < b.len() && b[v] is Opened && b[v]->Opened_at == a[s]->Opened_at,
        !asked_ever(h, b),
        unshaken(b),
        sent_below(b, a[s]->Opened_at),
        bytes_to(h, b, x) <= bytes_to(h, a, x),
{
    reveal(unshaken);
    reveal(sent_below);
    let o = a[s]->Opened_at;
    assert forall|q: int| 0 <= q < a.len() implies !((#[trigger] a[q]) matches Act::Opened { p, .. } && p.kind is Handshake) by {
        if q > s {
            assert(!heard_act(a[q]));
        }
    }
    lemma_view_sub(h, b, f, a);
    assert forall|q: int| 0 <= q < b.len() implies !((#[trigger] b[q]) matches Act::Opened { p, .. } && p.kind is Handshake) by {
        if b[q] is Opened {
            let n = choose|n: int| 0 <= n < a.len() && blank(#[trigger] a[n]) == blank(b[q]);
            assert(a[n] is Opened && a[n]->Opened_p == b[q]->Opened_p);
        }
    }
    assert forall|k: int| 0 <= k < b.len() implies ((#[trigger] b[k]) matches Act::Sent { at, .. } ==> at < o) by {
        if b[k] is Sent {
            let n = choose|n: int| 0 <= n < a.len() && blank(#[trigger] a[n]) == blank(b[k]);
            assert(a[n] == b[k]);
        }
    }
    let v = lemma_view_has(h, b, f, a, s);
    assert(b[v] is Opened && b[v]->Opened_at == o);
    assert(bytes_to(h, b, x) <= bytes_to(h, a, x)) by {
        lemma_sent_blind(h, a, x);
        lemma_sent_blind(h, f, x);
        assert(b.is_prefix_of(f)) by {
            reveal(quiet_since);
        }
        lemma_sent_prefix(h, b, f, x);
    }
    v
}

/// ... nor where the last packet is an Initial that left room.
#[verifier::spinoff_prover]
proof fn lemma_initial_unheld(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, p: int, s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        0 <= p < i < units.len(),
        stays(run, c, p, i),
        holds_back(run[p], units[p], c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        quiet_since(view_acts(run, units, p, j), led_of(run, units, i).0.ls[j].acts),
        crate::gone_first::took_far(h, ls[j].acts.drop_last(), s),
        !asked_ever(h, ls[j].acts.drop_last()),
        !shaken_before(ls[j].acts.drop_last(), s + 1),
        initial_room(h, ls[j], ls[j].acts.drop_last(), s),
        went_before(ls[j].acts.drop_last(), s),
    ensures
        false,
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(lift_from);
        reveal(run_told);
    }
    let a = ls[j].acts.drop_last();
    let b = view_acts(run, units, p, j);
    let f = led_of(run, units, i).0.ls[j].acts;
    assert(ls[j].acts.len() > 0 && strip(a) == strip(f) && starts(a) && starts(f) && tps_as(led_of(run, units, units.len() as int).0, ls)
        && stayed(h, led_of(run, units, units.len() as int).0, j, x)) by {
        reveal(lift_from);
    }
    lemma_initial_after(h, cfg, run, units, ls, j, x, p, c, b, f, a, s);
}

/// The same, of what the lift gives: `a` the life's later acts, `b` the view's, `f` those of the unit that dropped the state.
#[verifier::spinoff_prover]
proof fn lemma_initial_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr, p: int, c: ConnId,
    b: Seq<Act>, f: Seq<Act>, a: Seq<Act>, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p < units.len(),
        run[p].slots.contains_key(c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        holds_back(run[p], units[p], c),
        b == led_of(run, units, p).0.ls[j].acts,
        quiet_since(b, f),
        strip(a) == strip(f),
        starts(a) && starts(f),
        ls[j].acts.len() > 0,
        a == ls[j].acts.drop_last(),
        one_address(h, ls[j], x),
        crate::gone_first::took_far(h, a, s),
        0 <= s < a.len(),
        !asked_ever(h, a),
        !shaken_before(a, s + 1),
        initial_room(h, ls[j], a, s),
        went_before(a, s),
    ensures
        false,
{
    let o = a[s]->Opened_at;
    let v = lemma_initial_side(h, b, f, a, s, x);
    lemma_view_path(h, cfg, run, units, ls, p, c, j, x, b);
    lemma_initial_peer(h, ls[j], a, s, x);
    assert(counting(run[p].slots[c].q)) by {
        reveal(holds_back);
        assert(run[p].slots[c].q.h3s.conn.v_phase_spec() is Closing);
    }
    lemma_view_no_room(h, cfg, run, units, p, c, j, b, x, o, v);
}

/// The view's path had room for a close, so it did not lack it.
#[verifier::spinoff_prover]
proof fn lemma_view_no_room(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId, j: int, b: Seq<Act>, x: Addr, o: int,
    v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p < units.len(),
        run[p].slots.contains_key(c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        b == led_of(run, units, p).0.ls[j].acts,
        counting(run[p].slots[c].q),
        0 <= v < b.len() && b[v] is Opened && b[v]->Opened_at == o,
        0 <= o < h.len(),
        h[o] is Recv && ev_peer(h[o]) == x && ev_data(h[o]).len() >= MIN_INITIAL_DATAGRAM,
        !asked_ever(h, b),
        unshaken(b),
        sent_below(b, o),
        sent_sum(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0)) == bytes_to(h, b, x),
        run[p].slots[c].addrs[0] == x,
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0), CLOSE_DATAGRAM_MAX as nat),
        bytes_to(h, b, x) + CLOSE_DATAGRAM_MAX <= u64::MAX,
    ensures
        false,
{
    lemma_view_owned(h, cfg, run, units, p, c, j, b, o, v);
    lemma_view_lawful(h, cfg, run, units, p, c, j, b);
    lemma_view_low(h, cfg, run, units, p, c, j);
    lemma_view_room(h, led_of(run, units, p).0.owner, j, b, x, o, run[p].hist.len() as int, tr(run[p].slots[c].q.h3s.conn.paths.paths, 0));
}

/// The Initial packet came from the client's one address, to which no more has gone than a counter holds.
proof fn lemma_initial_peer(h: Seq<Ev>, l: Life, a: Seq<Act>, s: int, x: Addr)
    requires
        l.acts.len() > 0,
        a == l.acts.drop_last(),
        0 <= s < a.len(),
        one_address(h, l, x),
        initial_room(h, l, a, s),
    ensures
        ev_peer(h[a[s]->Opened_at]) == x && bytes_to(h, a, x) + CLOSE_DATAGRAM_MAX <= u64::MAX,
{
    assert(l.acts[s] == a[s]);
}

/// The path of the view holds back, has sent what the acts sent, and goes to `x`.
#[verifier::spinoff_prover]
proof fn lemma_view_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, p: int, c: ConnId, j: int, x: Addr, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p < units.len(),
        run[p].slots.contains_key(c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        holds_back(run[p], units[p], c),
        b == led_of(run, units, p).0.ls[j].acts,
    ensures
        sent_sum(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0)) == bytes_to(h, b, x),
        run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == x,
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0), CLOSE_DATAGRAM_MAX as nat),
{
    hide(server_ok_run);
    lemma_one_path(h, cfg, run, units, ls, p, c, j, x);
    lemma_apart(h, cfg, run, units, p, c);
}

proof fn lemma_sent_prefix(h: Seq<Ev>, b: Seq<Act>, f: Seq<Act>, x: Addr)
    requires
        b.is_prefix_of(f),
    ensures
        bytes_to(h, b, x) <= bytes_to(h, f, x),
    decreases f.len(),
{
    if f.len() > b.len() {
        assert(b.is_prefix_of(f.drop_last()));
        lemma_sent_prefix(h, b, f.drop_last(), x);
    } else {
        assert(b =~= f);
    }
}

proof fn lemma_takes_owned(h: Seq<Ev>, m: Map<int, int>, l: Life, j: int, v: int, o: int)
    requires
        owns(h, m, l, j),
        0 <= v < l.acts.len(),
        l.acts[v] is Opened && l.acts[v]->Opened_at == o,
    ensures
        0 <= o < h.len(),
        m.contains_key(o) && m[o] == j,
{
    assert(takes(l.acts[v], o));
}

/// Datagrams of ours that went before `o` have their place before it.
proof fn lemma_sent_taken(h: Seq<Ev>, b: Seq<Act>, o: int)
    requires
        crate::recs::acts_in(h, b),
        sent_below(b, o),
    ensures
        forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]) matches Act::Sent { at, .. } ==> 0 <= at < o),
{
    reveal(sent_below);
    assert forall|k: int| 0 <= k < b.len() implies ((#[trigger] b[k]) matches Act::Sent { at, .. } ==> 0 <= at < o) by {
        if let Act::Sent { at, .. } = b[k] {
            assert(takes(b[k], at));
        }
    }
}

proof fn lemma_stays_first(run: Seq<SpecServer>, c: ConnId, p: int, i: int)
    requires
        p <= i,
        stays(run, c, p, i),
    ensures
        run[p].slots.contains_key(c),
{
}

proof fn lemma_view_owns(s: SpecServer, w: World, j: int)
    requires
        world_ok(s, w),
        0 <= j < w.ls.len(),
    ensures
        owns(s.hist, w.owner, w.ls[j], j),
        crate::recs::acts_in(s.hist, w.ls[j].acts),
{
    crate::recs::lemma_owned_in(s, w, j);
    reveal(world_ok);
}

/// The view's life owns the event `o` of the packet it opened, and its datagrams of ours went before.
#[verifier::spinoff_prover]
proof fn lemma_view_owned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId, j: int, b: Seq<Act>, o: int, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p < units.len(),
        run[p].slots.contains_key(c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        b == led_of(run, units, p).0.ls[j].acts,
        0 <= v < b.len() && b[v] is Opened && b[v]->Opened_at == o,
        sent_below(b, o),
    ensures
        ({
            let (m, n) = (led_of(run, units, p).0.owner, run[p].hist.len() as int);
            &&& o < n <= h.len()
            &&& m.contains_key(o) && m[o] == j
            &&& forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]) matches Act::Sent { at, .. } ==> 0 <= at < o)
        }),
{
    hide(server_ok_run);
    hide(led_of);
    lemma_run_len(h, cfg, run, units);
    let (s, w) = (run[p], led_of(run, units, p).0);
    lemma_led_heard(h, cfg, run, units, p);
    lemma_view_owns(s, w, j);
    lemma_takes_owned(s.hist, w.owner, w.ls[j], j, v, o);
    lemma_sent_taken(s.hist, b, o);
    crate::taken::lemma_prefix(h, cfg, run, units, p);
}

/// Every datagram of ours of the view's life was within the limit.
#[verifier::spinoff_prover]
proof fn lemma_view_lawful(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId, j: int, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p < units.len(),
        run[p].slots.contains_key(c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        b == led_of(run, units, p).0.ls[j].acts,
    ensures
        forall|k: int| 0 <= k < b.len() ==> sent_lawful(h, led_of(run, units, p).0.owner, j, b.take(k), #[trigger] b[k]),
{
    hide(server_ok_run);
    hide(led_of);
    hide(sent_lawful);
    lemma_amps_upto(h, cfg, run, units, p);
    let w = led_of(run, units, p).0;
    assert forall|k: int| 0 <= k < b.len() implies sent_lawful(h, w.owner, j, b.take(k), #[trigger] b[k]) by {
        reveal(lives_lawful);
    }
}

/// The path of the view counted all that the life received.
#[verifier::spinoff_prover]
proof fn lemma_view_low(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p <= units.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
    ensures
        slot_low(h, run[p], led_of(run, units, p).0, c),
{
    hide(server_ok_run);
    lemma_lows_upto(h, cfg, run, units, p);
    assert(led_of(run, units, p).0.who.contains_key(c));
    reveal(lows_told);
}

/// The path of the view had room: it counted the packet's datagram and what came before, and three times that covers what went.
#[verifier::spinoff_prover]
proof fn lemma_view_room(h: Seq<Ev>, m: Map<int, int>, j: int, b: Seq<Act>, x: Addr, o: int, n: int, t: Seq<quic::amp::AmpEv>)
    requires
        0 <= o < n <= h.len(),
        h[o] is Recv && ev_peer(h[o]) == x && ev_data(h[o]).len() >= MIN_INITIAL_DATAGRAM,
        m.contains_key(o) && m[o] == j,
        !asked_ever(h, b),
        unshaken(b),
        forall|k: int| 0 <= k < b.len() ==> sent_lawful(h, m, j, b.take(k), #[trigger] b[k]),
        forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]) matches Act::Sent { at, .. } ==> 0 <= at < o),
        sent_sum(t) == bytes_to(h, b, x),
        recv_by(h, m, j, n, x) <= recv_sum(t),
        lacks_room(t, CLOSE_DATAGRAM_MAX as nat),
        bytes_to(h, b, x) + CLOSE_DATAGRAM_MAX <= u64::MAX,
    ensures
        false,
{
    hide(sent_lawful);
    hide(validated);
    hide(asked_ever);
    reveal(unshaken);
    reveal(sent_below);
    lemma_sent_within(h, m, j, b, b.len() as int, x, o);
    assert(b.take(b.len() as int) =~= b);
    assert(recv_by(h, m, j, o + 1, x) == recv_by(h, m, j, o, x) + ev_data(h[o]).len());
    lemma_recv_more(h, m, m, j, o + 1, n, x);
    lemma_has_room(t, bytes_to(h, b, x), recv_by(h, m, j, o, x), ev_data(h[o]).len() as nat);
}

/// Of the whole life of a connection to `x` whose close had room: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_fits(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_fits(h, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] fits_close_at(h, l, a, at, s);
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    lemma_fits_order(h, cfg, run, units, ts, ls, j, s);
    lemma_fits_after(h, cfg, run, units, ts, ls, j, x, i, c, s);
}

/// The order of the acts is the order of the datagrams, where the last packet is an Initial.
#[verifier::spinoff_prover]
proof fn lemma_fits_order(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, s: int)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts.len() > 0,
        0 <= s < ls[j].acts.drop_last().len(),
        forall|i: int| s < i < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[i]) is Sent),
    ensures
        went_before(ls[j].acts.drop_last(), s),
{
    hide(led_of);
    if crate::dgram_order::opened_initial(ls[j].acts.drop_last()[s]) {
        let n = run[units.len() as int].hist.len() as int;
        lemma_fits_ordered(h, cfg, run, units, ts, j);
        lemma_fits_before(ts[j], ls[j], n, s);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_fits_ordered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
    ensures
        crate::dgram_order::ordered(ts[j].acts, run[units.len() as int].hist.len() as int),
{
    hide(server_ok_run);
    hide(led_of);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::dgram_order::lemma_ordered_life(h, cfg, run, units, j);
}

#[verifier::spinoff_prover]
proof fn lemma_fits_before(t: Life, l: Life, n: int, s: int)
    requires
        crate::dgram_order::ordered(t.acts, n),
        same_life(t, l),
        l.acts.len() > 0,
        0 <= s < l.acts.drop_last().len(),
        crate::dgram_order::opened_initial(l.acts.drop_last()[s]),
        forall|i: int| s < i < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[i]) is Sent),
    ensures
        went_before(l.acts.drop_last(), s),
{
    let f = l.acts;
    let a = f.drop_last();
    assert(a[s] == f[s]);
    assert(crate::strip::strip(t.acts) == crate::strip::strip(f)) by {
        reveal(crate::strip::same_life);
    }
    crate::dgram_order::lemma_went_before(t.acts, f, n, s);
    assert forall|k: int| 0 <= k < a.len() implies ((#[trigger] a[k]) matches Act::Sent { at, .. } ==> at < a[s]->Opened_at) by {
        assert(a[k] == f[k]);
    }
}

/// Of such a life and the unit `i` that dropped its state: the connection was never found held back, so its timer closed it.
#[verifier::spinoff_prover]
proof fn lemma_fits_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        fits_close_at(h, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s),
        went_before(ls[j].acts.drop_last(), s),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let a = ls[j].acts.drop_last();
    crate::gone_halt::lemma_halted_why(h, cfg, run, units, ts, ls, j, x, i, c);
    if held_since(run, units, i, c) {
        let p = choose|p: int| 0 <= p < i && stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
        assert(i < units.len()) by {
            reveal(crate::gone_lift::lift_from);
        }
        lemma_unheld(h, cfg, run, units, ts, ls, j, x, i, c, p, s);
    } else {
        let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
        assert(crate::gone_fed::last_taken(a, s));
        lemma_held_timed(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unheld(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, p: int,
    s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        0 <= p < i < units.len(),
        stays(run, c, p, i),
        holds_back(run[p], units[p], c),
        crate::gone_first::took_far(h, ls[j].acts.drop_last(), s),
        !asked_ever(h, ls[j].acts.drop_last()),
        shaken_before(ls[j].acts.drop_last(), s + 1) || initial_room(h, ls[j], ls[j].acts.drop_last(), s),
        went_before(ls[j].acts.drop_last(), s),
    ensures
        false,
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(lift_from);
        reveal(run_told);
    }
    assert(led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j && run[i].slots.contains_key(c)) by {
        reveal(lift_from);
    }
    lemma_who_back(h, cfg, run, units, p, i, c);
    lemma_stays_first(run, c, p, i);
    crate::gone_told::lemma_held_after(h, cfg, run, units, p, i, c);
    if shaken_before(ls[j].acts.drop_last(), s + 1) {
        lemma_shaken_unheld(h, cfg, run, units, ts, ls, j, x, i, c, p, s);
    } else {
        lemma_initial_unheld(h, cfg, run, units, ts, ls, j, x, i, c, p, s);
    }
}

} // verus!
