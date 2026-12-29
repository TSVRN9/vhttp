//! What of `received_ok`'s clauses on the packets of a datagram (`all_opened`, `errors_seen`) is not proved, for the lives that were there when it came:
//! `heard_out::all_heard_out` says of each packet that it is an act or why not, and here that is brought to the lives with loss recovery's acts and to
//! the master's own words (with `early_home::all_early`: a handshake packet comes from where the connection began), but for the packets of `packet_corner`. `assembly::unproved` asks, of those alone, for what a packet in error is due (carryover cl-recv).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_recv::*;
use crate::blind_rest::*;
use crate::early_home::{all_early, early};
use crate::excused::{turned_at, turned_away};
use crate::excused_run::*;
use crate::heard::*;
use crate::later::*;
use crate::heard_out::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::progress::*;
use crate::master::*;
use crate::met_run::*;
use crate::opens_here::opens_under;
use crate::reason_ids::*;
use crate::received::at_read;
use crate::resets_left::{lemma_clock_before, lemma_clock_next};
use crate::strip::*;
use crate::theorem::*;
use crate::whys::*;
use quic::api_spec::conn_vocab::v_count_ch;
use quic::api_spec::walk_gen::*;
use quic::conn::space_idx;
use quic::datagram::SpecPlain;
use quic::api_spec::p4d::kp_bit;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quictls::api_spec::qs_where::judged_after;

verus! {

// =====================================================================================================================
// The statement, a packet at a time
// =====================================================================================================================

/// The packet at `off` of `h[at]` is one that `all_opened` (or, `bad`, `errors_seen`) asks for: it opens as `p` under the keys of generation `g` (or
/// is in error).
pub open spec fn asked_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, bad: bool) -> bool {
    &&& taken_ok(h, cfg, l, a, at, off, g, a.len(), p) && addressed(h, cfg, l, at, p) && tries_gen(h, cfg, l, a, at, p.kind, g, p.pn)
    &&& match unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, g, read_against(l, a, at, p.kind)) {
        Ok((Some(q), _)) => q == p && !bad,
        Ok((None, _)) => false,
        Err((_, q)) => q == p && bad,
    }
}

/// What the two clauses say of it.
pub open spec fn seen_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, bad: bool) -> bool {
    over_then(h, cfg, l, b, at) || was_opened(b, p.kind, p.pn) || forgotten(a, p.kind, p.pn) || ending(h, cfg, l, b) || passed_over(h, cfg, l, a, b, at, off, p)
}

/// A packet asked for is seen to.
pub open spec fn packet_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, bad: bool) -> bool {
    asked_for(h, cfg, l, a, at, off, g, p, bad) ==> seen_to(h, cfg, l, a, b, at, off, p, bad)
}

#[verifier::spinoff_prover]
pub proof fn lemma_all_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        forall|off: nat, g: nat, p: SpecPlain| #[trigger] packet_met(h, cfg, l, a, b, at, off, g, p, false),
    ensures
        all_opened(h, cfg, l, a, b, at),
{
    assert forall|off: nat, k: PacketKind, g: nat, p: SpecPlain|
        #![trigger unprotected(h, cfg, l, a, ev_data(h[at]), off, k, g, read_against(l, a, at, k)), taken_ok(h, cfg, l, a, at, off, g, a.len(), p)]
        taken_ok(h, cfg, l, a, at, off, g, a.len(), p) && addressed(h, cfg, l, at, p) && p.kind == k && tries_gen(h, cfg, l, a, at, k, g, p.pn) && (unprotected(
            h, cfg, l, a, ev_data(h[at]), off, k, g, read_against(l, a, at, k)) matches Ok((Some(q), _)) && q == p) implies over_then(h, cfg, l, b, at) || was_opened(b, k, p.pn) || forgotten(
        a, k, p.pn) || ending(h, cfg, l, b) || passed_over(h, cfg, l, a, b, at, off, p) by {
        assert(packet_met(h, cfg, l, a, b, at, off, g, p, false));
    }
}

/// A packet that `errors_seen` asks for.
#[verifier::spinoff_prover]
proof fn lemma_refused_asked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, c: u64)
    requires
        refused_read(h, cfg, l, a, at, off, g, p, c) && addressed(h, cfg, l, at, p) && tries_gen(h, cfg, l, a, at, p.kind, g, p.pn),
    ensures
        asked_for(h, cfg, l, a, at, off, g, p, true),
{
    assert(a.take(a.len() as int) =~= a);
}

#[verifier::spinoff_prover]
pub proof fn lemma_errors_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        forall|off: nat, g: nat, p: SpecPlain| #[trigger] packet_met(h, cfg, l, a, b, at, off, g, p, true),
    ensures
        errors_seen(h, cfg, l, a, b, at),
{
    assert forall|off: nat, g: nat, p: SpecPlain, c: u64| #[trigger] refused_read(h, cfg, l, a, at, off, g, p, c) && addressed(h, cfg, l, at, p) && tries_gen(h, cfg, l, a, at, p.kind, g, p.pn) implies over_then(h, cfg, l, b, at) || was_opened(b, p.kind, p.pn) || forgotten(a, p.kind, p.pn) || ending(h, cfg, l, b) || passed_over(h, cfg, l, a, b, at, off, p) by {
        lemma_refused_asked(h, cfg, l, a, at, off, g, p, c);
        assert(packet_met(h, cfg, l, a, b, at, off, g, p, true));
    }
}

// =====================================================================================================================
// The corners
// =====================================================================================================================

/// A packet in error (`bad`) was turned away at its turn, `n` acts into the datagram's turn `b`, for an ID or keys out of use or a full record, and by
/// the offsets in the acts it was not its turn, which the master asks for: it is judged after all others, so later ones may be opened.
pub open spec fn turned_oddly(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, n: int, at: int, off: nat, p: SpecPlain, bad: bool) -> bool {
    let c = b.take(n);
    &&& bad
    &&& astray(h, cfg, l, c, p) && !opened_before(c, at, off) || full_record(h, c, p.kind, p.pn) && !in_order_at(b, n, at, off)
}

/// Where nothing is proved of the packet at `off` of `h[at]`, which opens as `p` under generation `g` or is in error (`bad`), for life `l`, whose first
/// `m` acts it had done when the datagram was taken up, and `e` when it was done with it:
/// - it is in error, and a later one of the datagram is (row gate-walk-errors);
/// - it was turned away out of order (`turned_oddly`).
#[verifier::opaque]
pub open spec fn corner_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool, m: int, e: int) -> bool {
    let (a, d, x) = (l.acts.take(m), ev_data(h[at]), ev_peer(h[at]));
    ||| bad && before_error(h, cfg, l, a, d, off)
    ||| exists|n: int| #[trigger] turned_at(h, cfg, l, a, l.acts.take(e), d, x, judged_after(d, off, bad), p, n) && turned_oddly(h, cfg, l, in_turn(h, l, at), n, at, off, p, bad)
}

/// A packet that opens is in no corner.
pub proof fn lemma_no_packet_corner(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, off: nat, g: nat, p: SpecPlain)
    ensures
        !packet_corner(h, cfg, l, at, off, g, p, false),
{
    assert forall|m: int, e: int| !#[trigger] corner_at(h, cfg, l, at, off, g, p, false, m, e) by {
        reveal(corner_at);
    }
}

/// The corners of a packet for life `l`, by its acts without loss recovery's: `corner_at`.
pub open spec fn packet_corner(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool) -> bool {
    exists|m: int, e: int| #[trigger] brought(h, l, at, m, e) && corner_at(h, cfg, l, at, off, g, p, bad, m, e)
}

// =====================================================================================================================
// The acts of the turn, with loss recovery's and without
// =====================================================================================================================

/// Acts that receive nothing do not change what TLS said.
#[verifier::spinoff_prover]
proof fn lemma_quiet_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: int, y: int)
    requires
        0 <= x <= y <= a.len(),
        forall|i: int| x <= i < y ==> !is_rx(#[trigger] a[i]),
    ensures
        tls(h, cfg, l, a.take(y)) == tls(h, cfg, l, a.take(x)),
    decreases y - x,
{
    if x < y {
        lemma_quiet_tls(h, cfg, l, a, x, y - 1);
        let (b, c) = (a.take(y), a.take(y - 1));
        assert(b.drop_last() =~= c);
        assert(b.last() == a[y - 1]);
        assert(!is_rx(b.last()));
    }
}

/// Nor the largest number opened.
#[verifier::spinoff_prover]
proof fn lemma_quiet_top(a: Seq<Act>, x: int, y: int, k: PacketKind)
    requires
        0 <= x <= y <= a.len(),
        forall|i: int| x <= i < y ==> !is_rx(#[trigger] a[i]),
    ensures
        largest_opened(a.take(y), k) == largest_opened(a.take(x), k),
    decreases y - x,
{
    if x < y {
        lemma_quiet_top(a, x, y - 1, k);
        let (b, c) = (a.take(y), a.take(y - 1));
        assert(b.drop_last() =~= c);
        assert(b.last() == a[y - 1]);
        assert(!is_rx(b.last()));
    }
}

/// So they do not change what opens.
#[verifier::spinoff_prover]
proof fn lemma_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: int, y: int, k: PacketKind)
    requires
        0 <= x <= y <= a.len(),
        forall|i: int| x <= i < y ==> !is_rx(#[trigger] a[i]),
    ensures
        tls(h, cfg, l, a.take(y)) == tls(h, cfg, l, a.take(x)),
        largest_opened(a.take(y), k) == largest_opened(a.take(x), k),
        discarded(h, cfg, l, a.take(y), k) ==> discarded(h, cfg, l, a.take(x), k),
{
    lemma_quiet_tls(h, cfg, l, a, x, y);
    lemma_quiet_top(a, x, y, k);
    if k is Initial && discarded(h, cfg, l, a.take(y), k) {
        let c = a.take(y);
        let i = choose|i: int| 0 <= i < c.len() && ((#[trigger] c[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
        assert(c[i] == a[i] && !(x <= i));
        assert(a.take(x)[i] is Opened);
    }
}

/// So a packet asked for opens for the life without loss recovery's acts too.
#[verifier::spinoff_prover]
proof fn lemma_opens_too(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, c: Seq<Act>, a: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        asked_for(h, cfg, z, a, at, off, g, p, bad),
        l.odcid == z.odcid,
        tls(h, cfg, l, c) == tls(h, cfg, z, a),
        largest_opened(c, p.kind) == largest_opened(a, p.kind),
        discarded(h, cfg, l, c, p.kind) ==> discarded(h, cfg, z, a, p.kind),
        // of a later datagram than the one that began the life: its numbers are read against the acts'
        at != born(z),
    ensures
        opens_under(h, cfg, l, c, ev_data(h[at]), off, g, p, bad),
{
    reveal(opens_under);
    assert(a.take(a.len() as int) =~= a);
    let k = p.kind;
    assert(keys_of(h, cfg, l, c, k, g) == keys_of(h, cfg, z, a, k, g));
    assert(Seq::new(3, |i: int| if i == space_idx(k) { keys_of(h, cfg, l, c, k, g) } else { None }) =~= Seq::new(
        3,
        |i: int| if i == space_idx(k) { keys_of(h, cfg, z, a, k, g) } else { None },
    ));
    if keys_of(h, cfg, z, a, k, g) is None {
        lemma_no_key(h, cfg, z, a, ev_data(h[at]), off, k, g, largest_opened(a, k));
    }
}

/// Nothing opens without a key.
#[verifier::spinoff_prover]
pub proof fn lemma_no_key(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, k: PacketKind, g: nat, lg: Option<u64>)
    requires
        keys_of(h, cfg, l, a, k, g) is None,
    ensures
        !(unprotected(h, cfg, l, a, d, off, k, g, lg) matches Ok((Some(p), _)) && p.kind == k),
        !(unprotected(h, cfg, l, a, d, off, k, g, lg) matches Err((_, p)) && p.kind == k),
{
    hide(keys_of);
}

/// The turn's acts are the same but for loss recovery's.
#[verifier::spinoff_prover]
pub proof fn lemma_turn_alike(h: Seq<Ev>, l: Life, z: Life, at: int)
    requires
        same_life(l, z),
        life_timed(h, l),
        life_timed(h, z),
    ensures
        alike(l, z, in_turn(h, l, at), in_turn(h, z, at)),
{
    let t = next_clock(h, at);
    lemma_blind_until(l, z, t);
    if until_tick(z, t) is Some {
        lemma_until_value(h, l, z, t);
    }
    reveal(same_life);
}

/// The acts of the datagram are of its turn.
#[verifier::spinoff_prover]
proof fn lemma_brought_in(h: Seq<Ev>, l: Life, at: int, m: int, e: int)
    requires
        brought(h, l, at, m, e),
    ensures
        e <= in_turn(h, l, at).len() <= l.acts.len(),
        in_turn(h, l, at) == l.acts.take(in_turn(h, l, at).len() as int),
{
    let t = next_clock(h, at);
    lemma_clock_next(h, at);
    if until_tick(l, t) is Some {
        let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
        if i < e {
            assert(placed_by(l.acts[i], at + 1));
        }
    } else {
        assert(l.acts.take(l.acts.len() as int) =~= l.acts);
    }
}

/// `n` acts into the turn `b`, in `c`: no less than `a`, which ends in a clock read, if it was so before.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_past(b: Seq<Act>, c: Seq<Act>, u: int, v: int, n: int) -> (k: int)
    requires
        strip(b) == strip(c),
        0 < u <= n <= b.len(),
        0 < v <= c.len(),
        strip(b.take(u)) == strip(c.take(v)),
        !is_rec(c[v - 1]),
    ensures
        v <= k <= c.len(),
        strip(c.take(k)) == strip(b.take(n)),
{
    let k = lemma_cut(b, c, n);
    if k < v {
        lemma_strip_take(c, k, v - 1);
        lemma_strip_take(c, v - 1, v);
        lemma_strip_take(b, u, n);
    }
    k
}

// =====================================================================================================================
// The reasons
// =====================================================================================================================

proof fn lemma_ch_count(fs: Seq<SpecFrame>)
    ensures
        v_count_ch(fs) == fs.filter(|f: SpecFrame| f is PathChallenge).len(),
    decreases fs.len(),
{
    reveal(Seq::filter);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_count_ch(fs);
    if fs.len() > 0 {
        lemma_ch_count(fs.drop_last());
    }
}

/// An ID or keys out of use.
#[verifier::spinoff_prover]
proof fn lemma_misplaced(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, c: Seq<Act>, b: Seq<Act>, at: int, p: SpecPlain)
    requires
        alike(l, z, c, b),
        astray(h, cfg, l, c, p),
    ensures
        misplaced(h, cfg, z, b, at, p),
{
    lemma_turn(l, z, c, b);
    if discarded(h, cfg, l, c, p.kind) {
        lemma_discarded(h, cfg, l, z, c, b, p.kind);
    } else {
        if given_in_use(h, b, p.dcid) {
            lemma_blind_given_use(h, b, c, p.dcid);
        }
        if discarded(h, cfg, z, b, PacketKind::Initial) {
            lemma_discarded(h, cfg, z, l, b, c, PacketKind::Initial);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_before_too(c: Seq<Act>, b: Seq<Act>, at: int, off: nat)
    requires
        strip(c) == strip(b),
        opened_before(c, at, off),
    ensures
        opened_before(b, at, off),
{
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { at: m, off: o, .. } ==> m < at || m == at && o < off) by {
        if b[i] is Opened {
            let n = lemma_act_in(b, c, i);
            assert(c[n] is Opened);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_order_too(c: Seq<Act>, b: Seq<Act>, n: int, k: int, at: int, off: nat)
    requires
        strip(c) == strip(b),
        0 <= n <= c.len(),
        0 <= k <= b.len(),
        strip(c.take(n)) == strip(b.take(k)),
        in_order_at(c, n, at, off),
    ensures
        in_order_at(b, k, at, off),
{
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { at: m, off: o, .. } ==> if i < k {
        m < at || m == at && o < off
    } else {
        m > at || m == at && o >= off
    }) by {
        if b[i] is Opened {
            let x = lemma_place(c, b, i);
            assert(c[x] is Opened);
            if i < k {
                lemma_strip_take(b, i, k);
                if n <= x {
                    lemma_strip_take(c, n, x);
                }
            } else {
                lemma_strip_take(b, k, i);
                if x < n {
                    lemma_strip_take(c, x, n);
                }
            }
        }
    }
}

proof fn lemma_opened_same(c: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        strip(c) == strip(b),
    ensures
        forall|pn: u64| #[trigger] was_opened(b, k, pn) == was_opened(c, k, pn),
{
    assert forall|pn: u64| #[trigger] was_opened(b, k, pn) == was_opened(c, k, pn) by {
        if was_opened(b, k, pn) {
            lemma_blind_opened(b, c, k, pn);
        }
        if was_opened(c, k, pn) {
            lemma_blind_opened(c, b, k, pn);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_runs_too(c: Seq<Act>, b: Seq<Act>, k: PacketKind, pn: u64)
    requires
        strip(c) == strip(b),
        below_runs(c, k, pn),
    ensures
        below_runs(b, k, pn),
{
    lemma_opened_same(c, b, k);
    let s = choose|s: Seq<u64>| #[trigger] s.len() == quic::ack_track::MAX_ACK_RANGES && (forall|i: int, j: int|
        0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]) && forall|i: int|
        0 <= i < s.len() ==> pn < #[trigger] s[i] && was_opened(c, k, s[i]) && !was_opened(c, k, (s[i] - 1) as u64);
    assert forall|i: int| 0 <= i < s.len() implies pn < #[trigger] s[i] && was_opened(b, k, s[i]) && !was_opened(b, k, (s[i] - 1) as u64) by {
        assert(was_opened(c, k, s[i]) && !was_opened(c, k, (s[i] - 1) as u64));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_forgotten_too(c: Seq<Act>, b: Seq<Act>, k: PacketKind, pn: u64)
    requires
        strip(c) == strip(b),
    ensures
        forgotten(c, k, pn) ==> forgotten(b, k, pn),
        let_go(c, k, pn) ==> let_go(b, k, pn),
{
    if forgotten(c, k, pn) {
        let m = choose|m: int| 0 <= m <= c.len() && #[trigger] below_runs(c.take(m), k, pn);
        let n = lemma_cut(c, b, m);
        lemma_runs_too(c.take(m), b.take(n), k, pn);
    }
    if let_go(c, k, pn) {
        let m = choose|m: int| 0 <= m <= c.len() && #[trigger] below_runs(c.take(m), k, pn) && was_opened(c.take(m), k, pn);
        let n = lemma_cut(c, b, m);
        lemma_runs_too(c.take(m), b.take(n), k, pn);
        lemma_blind_opened(c.take(m), b.take(n), k, pn);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_awaited_too(h: Seq<Ev>, c: Seq<Act>, b: Seq<Act>, k: PacketKind, s: Seq<u64>, i: int) -> (n: int)
    requires
        strip(c) == strip(b),
        starts(c) && starts(b),
        ack_awaited(h, c, k, s, i),
    ensures
        ack_awaited(h, b, k, s, n),
{
    lemma_opened_same(c, b, k);
    lemma_blind(h, c);
    lemma_blind(h, b);
    let n = lemma_act_in(c, b, i);
    let pn = c[i]->Opened_p.pn;
    assert(b[n] is Opened && b[n]->Opened_p == c[i]->Opened_p);
    lemma_forgotten_too(b, c, k, pn);
    assert(!acked_out(h, b, k, pn));
    assert forall|x: int| 0 <= x < s.len() implies was_opened(b, k, #[trigger] s[x]) && (s[x] == 0 || !was_opened(b, k, (s[x] - 1) as u64)) by {
        assert(was_opened(c, k, s[x]));
    }
    n
}

/// A full record.
#[verifier::spinoff_prover]
pub proof fn lemma_full_too(h: Seq<Ev>, c: Seq<Act>, b: Seq<Act>, k: PacketKind, pn: u64)
    requires
        strip(c) == strip(b),
        starts(c) && starts(b),
        full_record(h, c, k, pn),
    ensures
        full_record(h, b, k, pn),
{
    if forgotten(c, k, pn) {
        lemma_forgotten_too(c, b, k, pn);
    } else {
        lemma_opened_same(c, b, k);
        let (s, i) = choose|s: Seq<u64>, i: int| #[trigger] ack_awaited(h, c, k, s, i);
        let n = lemma_awaited_too(h, c, b, k, s, i);
    }
}

/// A packet turned away in order: the master has the reason. `c` are the acts of the turn, `b` with loss recovery's.
#[verifier::spinoff_prover]
proof fn lemma_turned(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, c: Seq<Act>, b: Seq<Act>, a: Seq<Act>, n: int, k: int, at: int, off: nat, p: SpecPlain, bad: bool)
    requires
        alike(l, z, c, b),
        0 <= n <= c.len(),
        a.len() <= k <= b.len(),
        strip(b.take(k)) == strip(c.take(n)),
        turned_away(h, cfg, l, c.take(n), ev_peer(h[at]), p),
        !turned_oddly(h, cfg, l, c, n, at, off, p, bad),
        !bad ==> opened_before(c.take(n), at, off) && in_order_at(c, n, at, off),
    ensures
        seen_to(h, cfg, z, a, b, at, off, p, bad),
{
    let (x, y) = (c.take(n), b.take(k));
    assert(starts(x) && starts(y));
    assert(alike(l, z, x, y));
    if astray(h, cfg, l, x, p) {
        lemma_misplaced(h, cfg, l, z, x, y, at, p);
        lemma_before_too(x, y, at, off);
        assert(misplaced(h, cfg, z, b.take(k), at, p) && opened_before(b.take(k), at, off));
        assert(passed_over(h, cfg, z, a, b, at, off, p));
    } else if was_opened(x, p.kind, p.pn) {
        lemma_blind_opened(x, y, p.kind, p.pn);
        let i = choose|i: int| 0 <= i < y.len() && ((#[trigger] y[i]) matches Act::Opened { p: q, .. } && q.kind == p.kind && q.pn == p.pn);
        assert(b[i] == y[i]);
        assert(was_opened(b, p.kind, p.pn));
    } else if full_record(h, x, p.kind, p.pn) {
        lemma_full_too(h, x, y, p.kind, p.pn);
        lemma_order_too(c, b, n, k, at, off);
        assert(full_record(h, b.take(k), p.kind, p.pn) && in_order_at(b, k, at, off));
        assert(passed_over(h, cfg, z, a, b, at, off, p));
    } else {
        lemma_folds(h, cfg, l, z, x, y);
        lemma_ch_count(p.frames);
        assert(echoes_due(h, b.take(k), ev_peer(h[at])) == echoes_due(h, x, ev_peer(h[at])));
        assert(passed_over(h, cfg, z, a, b, at, off, p));
    }
}

// =====================================================================================================================
// The generation tried
// =====================================================================================================================

/// What the client had shown by the acts of the datagram, without loss recovery's, it had shown by those at the start of the turn with them.
#[verifier::spinoff_prover]
proof fn lemma_shown_back(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, c: Seq<Act>, u: Seq<Act>, a: Seq<Act>, at: int, g: nat)
    requires
        shown_before(h, cfg, l, c, at, g),
        l.odcid == z.odcid && l.tp == z.tp,
        strip(u) == strip(a),
        0 <= u.len() <= c.len(),
        u == c.take(u.len() as int),
        forall|i: int| u.len() <= i < c.len() ==> !is_rx(#[trigger] c[i]),
        tls(h, cfg, l, c) == tls(h, cfg, z, a),
    ensures
        shown_before(h, cfg, z, a, at, g),
{
    hide(unprotected);
    let k = PacketKind::OneRtt;
    let (i, off, s) = choose|i: int, off: nat, s: int| 0 <= i < at && h[i] is Recv && 0 <= s <= c.len() && #[trigger] shows_gen(
        h, cfg, l, c, ev_data(h[i]), g, off, largest_opened(c.take(s), k));
    let lg = largest_opened(c.take(s), k);
    let n = if s <= u.len() {
        assert(c.take(s) =~= u.take(s));
        let n = crate::blind_rest::lemma_cut(u, a, s);
        lemma_strip_gens(a.take(n), k);
        lemma_strip_gens(u.take(s), k);
        n
    } else {
        lemma_quiet_top(c, u.len() as int, s, k);
        lemma_strip_gens(a, k);
        lemma_strip_gens(u, k);
        assert(a.take(a.len() as int) =~= a);
        a.len() as int
    };
    assert(largest_opened(a.take(n), k) == lg);
    assert(shows_gen(h, cfg, z, a, ev_data(h[i]), g, off, lg)) by {
        lemma_shows_alike(h, cfg, l, z, c, a, ev_data(h[i]), g, off, lg);
    }
}

/// `shows_gen` reads of the acts their TLS state.
#[verifier::spinoff_prover]
proof fn lemma_shows_alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, c: Seq<Act>, a: Seq<Act>, d: Seq<u8>, g: nat, off: nat, lg: Option<u64>)
    requires
        shows_gen(h, cfg, l, c, d, g, off, lg),
        l.odcid == z.odcid && l.tp == z.tp,
        tls(h, cfg, l, c) == tls(h, cfg, z, a),
    ensures
        shows_gen(h, cfg, z, a, d, g, off, lg),
{
    let k = PacketKind::OneRtt;
    let x = space_idx(k);
    assert(keys_of(h, cfg, l, c, k, g) == keys_of(h, cfg, z, a, k, g));
    assert(Seq::new(3, |i: int| if i == x { keys_of(h, cfg, l, c, k, g) } else { None }) =~= Seq::new(3, |i: int| if i == x { keys_of(h, cfg, z, a, k, g) } else { None }));
}

/// What was used stays used.
proof fn lemma_used_grows(a: Seq<Act>, b: Seq<Act>)
    requires
        a.len() <= b.len(),
        a == b.take(a.len() as int),
    ensures
        gen_used(a) <= gen_used(b),
    decreases b.len(),
{
    if a.len() < b.len() {
        let c = b.drop_last();
        assert(a =~= c.take(a.len() as int));
        lemma_used_grows(a, c);
    } else {
        assert(a =~= b);
    }
}

/// A generation tried by the acts at the start of the turn with loss recovery's is one that has to be tried by those of the datagram.
#[verifier::spinoff_prover]
proof fn lemma_tries_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, c: Seq<Act>, u: Seq<Act>, a: Seq<Act>, at: int, g: nat, pn: u64)
    requires
        tries_gen(h, cfg, z, a, at, PacketKind::OneRtt, g, pn),
        l.odcid == z.odcid && l.tp == z.tp,
        strip(u) == strip(a),
        0 <= u.len() <= c.len(),
        u == c.take(u.len() as int),
        forall|i: int| u.len() <= i < c.len() ==> !is_rx(#[trigger] c[i]),
        tls(h, cfg, l, c) == tls(h, cfg, z, a),
    ensures
        (g == gen_used(c) && !shown_before(h, cfg, l, c, at, g + 1)) || (g == gen_used(c) + 1 && may_update(c, gen_used(c), pn)) || (g + 1 == gen_used(c)
            && !shown_before(h, cfg, l, c, at, g + 1)) || (gen_used(u) < gen_used(c) && (g == gen_used(u) + 1 || ((g == gen_used(u) || g + 1 == gen_used(u))
            && !shown_before(h, cfg, l, c, at, g + 1)))),
{
    hide(shown_before);
    hide(tls);
    let k = PacketKind::OneRtt;
    lemma_strip_gens(u, k);
    lemma_strip_gens(a, k);
    if shown_before(h, cfg, l, c, at, g + 1) {
        lemma_shown_back(h, cfg, l, z, c, u, a, at, g + 1);
    }
    lemma_used_grows(u, c);
    let n = gen_used(c);
    if gen_used(u) == n && g == n + 1 && may_update(a, n, pn) && n > 0 {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } && p.kind is OneRtt && gen == n && p.pn <= pn);
        let j = crate::blind_rest::lemma_act_in(a, u, i);
        assert(c[j] == u[j]);
    }
}

/// `must_try` of a 1-RTT packet, from its two halves.
proof fn lemma_must_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, at: int, off: nat, g: nat, pn: u64)
    requires
        kp_bit(ev_data(h[at]).skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, l, c, PacketKind::OneRtt, g)->0.rx.hp) == (g % 2 == 1),
        until_tick(l, tick_of(h, at)) is Some,
        (g == gen_used(c) && !shown_before(h, cfg, l, c, at, g + 1)) || (g == gen_used(c) + 1 && may_update(c, gen_used(c), pn)) || (g + 1 == gen_used(c)
            && !shown_before(h, cfg, l, c, at, g + 1)) || (gen_used(at_read(h, l, at)) < gen_used(c) && (g == gen_used(at_read(h, l, at)) + 1 || ((g
            == gen_used(at_read(h, l, at)) || g + 1 == gen_used(at_read(h, l, at))) && !shown_before(h, cfg, l, c, at, g + 1)))),
    ensures
        must_try(h, cfg, l, c, at, off, g, PacketKind::OneRtt, pn),
{
    hide(keys_of);
    hide(kp_bit);
    hide(shown_before);
    hide(may_update);
    hide(at_read);
    reveal(must_try);
}

/// And of any other packet it asks nothing.
proof fn lemma_must_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, at: int, off: nat, g: nat, k: PacketKind, pn: u64)
    requires
        !(k is OneRtt),
    ensures
        must_try(h, cfg, l, c, at, off, g, k, pn),
{
    reveal(must_try);
}

/// So a generation that the master asks for is one the server has to try.
#[verifier::spinoff_prover]
proof fn lemma_asked_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, off: nat, g: nat, p: SpecPlain, m: int, e: int)
    requires
        same_life(l, z),
        life_timed(h, l),
        life_timed(h, z),
        until_tick(z, tick_of(h, at)) is Some,
        brought(h, l, at, m, e),
        0 <= at,
        tries_gen(h, cfg, z, at_read(h, z, at), at, p.kind, g, p.pn),
        p.kind is OneRtt ==> kp_bit(ev_data(h[at]).skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, z, at_read(h, z, at), p.kind, g)->0.rx.hp) == (g % 2 == 1),
    ensures
        must_try(h, cfg, l, l.acts.take(m), at, off, g, p.kind, p.pn),
{
    hide(keys_of);
    hide(kp_bit);
    hide(shown_before);
    hide(tries_gen);
    hide(may_update);
    let k = p.kind;
    if k is OneRtt {
        let (c, a, u) = (l.acts.take(m), at_read(h, z, at), at_read(h, l, at));
        lemma_reads_alike(h, cfg, l, z, at, m, e, k);
        assert(l.odcid == z.odcid && l.tp == z.tp) by {
            reveal(same_life);
        }
        assert(strip(u) == strip(a));
        assert(u =~= c.take(u.len() as int));
        assert(keys_of(h, cfg, l, c, k, g) == keys_of(h, cfg, z, a, k, g)) by {
            reveal(keys_of);
        }
        assert forall|i: int| u.len() <= i < c.len() implies !is_rx(#[trigger] c[i]) by {
            reveal(brought);
            assert(c[i] == l.acts[i]);
        }
        lemma_tries_must(h, cfg, l, z, c, u, a, at, g, p.pn);
        lemma_must_of(h, cfg, l, c, at, off, g, p.pn);
    } else {
        lemma_must_other(h, cfg, l, l.acts.take(m), at, off, g, k, p.pn);
    }
}

/// What the master asks of the generation: it is one tried, and the packet has its Key Phase bit.
#[verifier::spinoff_prover]
proof fn lemma_asked_gen(h: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        asked_for(h, cfg, z, a, at, off, g, p, bad),
    ensures
        tries_gen(h, cfg, z, a, at, p.kind, g, p.pn),
        p.kind is OneRtt ==> kp_bit(ev_data(h[at]).skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, z, a, p.kind, g)->0.rx.hp) == (g % 2 == 1),
{
    hide(keys_of);
    hide(kp_bit);
    hide(hs_complete);
    hide(discarded);
    hide(unprotected);
    hide(tries_gen);
    hide(issued_id);
}

// =====================================================================================================================
// A connection that was over
// =====================================================================================================================

/// A clock read no later than `at` is no later than its turn's.
proof fn lemma_read_no_later(h: Seq<Ev>, t: int, at: int)
    requires
        0 <= t <= at < h.len(),
        h[t] is Clock,
    ensures
        t <= tick_of(h, at),
    decreases at - t,
{
    if t < at && !(h[at] is Clock) {
        lemma_read_no_later(h, t, at - 1);
    }
}

/// The acts `brought` says were done before the datagram, and by the end of it, are such that the life had them then.
#[verifier::spinoff_prover]
proof fn lemma_brought_had(h: Seq<Ev>, l: Life, at: int, m: int, e: int)
    requires
        brought(h, l, at, m, e),
        ticks_ok(h, l),
        0 <= at < h.len() && h[at] is Recv,
        at_read(h, l, at).len() > 0,
        at_read(h, l, at) == l.acts.take(at_read(h, l, at).len() as int),
    ensures
        had_by(l, at, m),
        had_by(l, at + 1, e),
{
    let (u, t) = (at_read(h, l, at), tick_of(h, at));
    let k = u.len() - 1;
    assert(l.acts[k] == u[k]);
    assert(l.acts[k] == (Act::Tick { at: t }));
    assert forall|i: int| u.len() <= i < l.acts.len() && (#[trigger] l.acts[i]) is Tick implies l.acts[i]->Tick_at > at by {
        let b = l.acts[i]->Tick_at;
        assert(l.acts[k] is Tick);
        assert(t < b);
        assert(h[b] is Clock);
        if b <= at {
            lemma_read_no_later(h, b, at);
        }
    }
    assert forall|i: int| 0 <= i < m implies before(#[trigger] l.acts[i], at) || l.acts[i] is Tls by {
        assert(placed_by(l.acts[i], at));
        match l.acts[i] {
            Act::Opened { at: b, .. } => assert(takes(l.acts[i], b)),
            Act::Refused { at: b, .. } => assert(takes(l.acts[i], b)),
            Act::Reset { at: b } => assert(takes(l.acts[i], b)),
            Act::Sent { at: b, .. } => assert(takes(l.acts[i], b)),
            _ => {},
        }
    }
    assert forall|i: int| 0 <= i < e implies before(#[trigger] l.acts[i], at + 1) || l.acts[i] is Tls by {
        assert(placed_by(l.acts[i], at + 1));
        match l.acts[i] {
            Act::Opened { at: b, .. } => assert(takes(l.acts[i], b)),
            Act::Refused { at: b, .. } => assert(takes(l.acts[i], b)),
            Act::Reset { at: b } => assert(takes(l.acts[i], b)),
            Act::Sent { at: b, .. } => assert(takes(l.acts[i], b)),
            _ => {},
        }
    }
    assert forall|i: int| m <= i < l.acts.len() implies ((#[trigger] l.acts[i]) is Tick || l.acts[i] is Sent ==> !before(l.acts[i], at)) by {}
    assert forall|i: int| e <= i < l.acts.len() implies ((#[trigger] l.acts[i]) is Tick || l.acts[i] is Sent ==> !before(l.acts[i], at + 1)) by {}
}

/// What the life had when the datagram came, or within its turn, is among the acts of the turn.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_had_in_turn(h: Seq<Ev>, z: Life, at: int, t: int, n: int)
    requires
        had_by(z, t, n),
        t == at || t == at + 1,
    ensures
        n <= in_turn(h, z, at).len(),
{
    let x = next_clock(h, at);
    lemma_clock_next(h, at);
    if until_tick(z, x) is Some {
        let i = choose|i: int| 0 <= i < z.acts.len() && z.acts[i] == (Act::Tick { at: x });
        if i < n {
            assert(before(z.acts[i], t) || z.acts[i] is Tls);
        }
    }
}

/// So a connection that was over, as the acts without loss recovery's have it, is excused with them.
#[verifier::spinoff_prover]
pub proof fn lemma_over_carried(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, t: int, e: int)
    requires
        same_life(l, z),
        life_timed(h, l),
        life_timed(h, z),
        t == at || t == at + 1,
        had_by(l, t, e),
        was_over(h, cfg, l, e, t),
    ensures
        over_then(h, cfg, z, in_turn(h, z, at), at),
{
    let n = crate::tokens_here::lemma_blind_given(h, cfg, l, z, t, e);
    lemma_had_in_turn(h, z, at, t, n);
    reveal(over_then);
    reveal(over_by);
    assert(over_by(h, cfg, z, in_turn(h, z, at), t));
}

// =====================================================================================================================
// One packet
// =====================================================================================================================

/// The acts at the clock read, on both sides, and up to the datagram.
#[verifier::spinoff_prover]
proof fn lemma_reads_alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, m: int, e: int, k: PacketKind)
    requires
        same_life(l, z),
        life_timed(h, l),
        life_timed(h, z),
        until_tick(z, tick_of(h, at)) is Some,
        brought(h, l, at, m, e),
        0 <= at,
    ensures
        ({
            let (c, a, u) = (l.acts.take(m), at_read(h, z, at), at_read(h, l, at));
            &&& until_tick(l, tick_of(h, at)) is Some
            &&& alike(l, z, u, a) && u.len() > 0 && a.len() > 0 && !is_rec(a.last())
            &&& u == l.acts.take(u.len() as int) && u.len() <= m
            &&& a == z.acts.take(a.len() as int) && a.len() <= in_turn(h, z, at).len() <= z.acts.len()
            &&& in_turn(h, z, at) == z.acts.take(in_turn(h, z, at).len() as int)
            &&& tls(h, cfg, l, c) == tls(h, cfg, z, a)
            &&& largest_opened(c, k) == largest_opened(a, k)
            &&& discarded(h, cfg, l, c, k) ==> discarded(h, cfg, z, a, k)
        }),
{
    let (c, a, u, t) = (l.acts.take(m), at_read(h, z, at), at_read(h, l, at), tick_of(h, at));
    lemma_until_value(h, l, z, t);
    assert(a.drop_last() =~= until_tick(z, t)->0 && u.drop_last() =~= until_tick(l, t)->0);
    assert(alike(l, z, u, a)) by {
        reveal(same_life);
        assert(strip(a) == strip(a.drop_last()).push(blank(a.last())));
        assert(strip(u) == strip(u.drop_last()).push(blank(u.last())));
    }
    let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
    assert(u =~= l.acts.take(i + 1));
    let j = choose|i: int| 0 <= i < z.acts.len() && z.acts[i] == (Act::Tick { at: t });
    assert(a =~= z.acts.take(j + 1));
    lemma_clock_next(h, at);
    lemma_clock_before(h, at);
    if until_tick(z, next_clock(h, at)) is Some {
        let x = choose|i: int| 0 <= i < z.acts.len() && z.acts[i] == (Act::Tick { at: next_clock(h, at) });
        if x <= j {
            assert(z.acts[x] is Tick && z.acts[j] is Tick);
        }
    } else {
        assert(z.acts.take(z.acts.len() as int) =~= z.acts);
    }
    lemma_quiet(h, cfg, l, l.acts, u.len() as int, m, k);
    lemma_folds(h, cfg, l, z, u, a);
    lemma_strip_gens(u, k);
    lemma_strip_gens(a, k);
    if discarded(h, cfg, l, c, k) {
        lemma_discarded(h, cfg, l, z, u, a, k);
    }
}

/// An act of the datagram is one of its turn, with loss recovery's too.
#[verifier::spinoff_prover]
proof fn lemma_act_too(h: Seq<Ev>, l: Life, z: Life, at: int, m: int, e: int, p: SpecPlain)
    requires
        alike(l, z, in_turn(h, l, at), in_turn(h, z, at)),
        brought(h, l, at, m, e),
        act_since(l, m as nat, e as nat, at, p),
    ensures
        was_opened(in_turn(h, z, at), p.kind, p.pn),
{
    lemma_brought_in(h, l, at, m, e);
    let i = choose|i: int| m <= i < e && e <= l.acts.len() && ((#[trigger] l.acts[i]) matches Act::Opened { at: n, p: q, .. } && n == at && q == p);
    let c = in_turn(h, l, at);
    assert(c[i] == l.acts[i]);
    assert(was_opened(c, p.kind, p.pn));
    lemma_blind_opened(c, in_turn(h, z, at), p.kind, p.pn);
}

/// An Initial that is asked for is in a datagram long enough, and has the client's first Source Connection ID.
#[verifier::spinoff_prover]
proof fn lemma_asked_initial(h: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        asked_for(h, cfg, z, a, at, off, g, p, bad),
        a.len() > 0,
    ensures
        !odd_initial(a, ev_data(h[at]), p),
{
}

/// An Initial that the master asks for is not odd, and the first act is the same on both sides.
#[verifier::spinoff_prover]
proof fn lemma_not_odd(h: Seq<Ev>, l: Life, z: Life, a: Seq<Act>, at: int, p: SpecPlain)
    requires
        same_life(l, z),
        !odd_initial(a, ev_data(h[at]), p),
        0 < a.len() <= z.acts.len(),
        a == z.acts.take(a.len() as int),
    ensures
        !odd_initial(l.acts, ev_data(h[at]), p),
{
    reveal(same_life);
    assert(a[0] == z.acts[0]);
    lemma_strip_len(l.acts);
    lemma_strip_len(z.acts);
    assert(blank(l.acts[0]) == blank(z.acts[0])) by {
        assert(strip(l.acts)[0] == strip(z.acts)[0]);
    }
}

/// What the life had opened when a packet's turn came lies in front of it: of earlier events, or at a place before it.
proof fn lemma_opened_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, off: nat, p: SpecPlain, m: int, e: int, n: int)
    requires
        brought(h, l, at, m, e),
        m <= n <= e <= in_turn(h, l, at).len(),
        in_turn(h, l, at) == l.acts.take(in_turn(h, l, at).len() as int),
        off < ev_data(h[at]).len(),
        turned_at(h, cfg, l, l.acts.take(m), l.acts.take(e), ev_data(h[at]), ev_peer(h[at]), off, p, n),
    ensures
        opened_before(in_turn(h, l, at).take(n), at, off),
{
    let (c, b) = (in_turn(h, l, at).take(n), l.acts.take(e));
    reveal(crate::whys::came_to);
    assert forall|i: int| 0 <= i < c.len() implies ((#[trigger] c[i]) matches Act::Opened { at: k, off: o, .. } ==> k < at || k == at && o < off) by {
        assert(c[i] == l.acts[i] && b[i] == l.acts[i]);
        assert(placed_by(l.acts[i], at + 1));
        if i < m {
            assert(placed_by(l.acts[i], at));
        }
        if c[i] is Opened {
            assert(takes(c[i], c[i]->Opened_at));
        }
    }
}

/// ... and whatever it opens after lies behind: the handshake's by where the walk turned it away, the 1-RTT one because it is the datagram's last,
/// and later turns' after a clock read.
#[verifier::spinoff_prover]
proof fn lemma_opened_rest(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, off: nat, p: SpecPlain, m: int, e: int, n: int)
    requires
        brought(h, l, at, m, e),
        crate::later::opens_after_clock(l, at, e),
        crate::later::opens_here_alone(h, l, at, m, e),
        ticks_ok(h, l),
        born(l) <= at,
        m <= n <= e <= in_turn(h, l, at).len(),
        in_turn(h, l, at) == l.acts.take(in_turn(h, l, at).len() as int),
        off < ev_data(h[at]).len(),
        quic::api_spec::opened::packet_at(ev_data(h[at]), off),
        turned_at(h, cfg, l, l.acts.take(m), l.acts.take(e), ev_data(h[at]), ev_peer(h[at]), off, p, n),
    ensures
        forall|i: int| n <= i < in_turn(h, l, at).len() ==> ((#[trigger] in_turn(h, l, at)[i]) matches Act::Opened { at: k, off: o, .. } ==> k > at || k == at && o >= off),
{
    hide(quic::api_spec::opened::packet_at);
    let (c, b, d) = (in_turn(h, l, at), l.acts.take(e), ev_data(h[at]));
    assert forall|i: int| n <= i < c.len() implies ((#[trigger] c[i]) matches Act::Opened { at: k, off: o, .. } ==> k > at || k == at && o >= off) by {
        assert(c[i] == l.acts[i]);
        if c[i] is Opened {
            if i >= e {
                crate::later::lemma_rest_quiet(h, l, at, e);
            } else {
                assert(b[i] == l.acts[i]);
                reveal(crate::later::opens_here_alone);
                if b[i]->Opened_p.kind is OneRtt {
                    lemma_short_behind(d, b[i]->Opened_off, off);
                } else {
                    reveal(crate::whys::came_to);
                }
            }
        }
    }
}

proof fn lemma_short_behind(d: Seq<u8>, a: nat, x: nat)
    requires
        short_at(d, a),
        quic::api_spec::opened::packet_at(d, x),
    ensures
        x <= a,
{
    hide(quic::api_spec::opened::packet_at);
    quic::api_spec::walk_gen::lemma_short_is_last(d, a, x);
}

/// Turned away, no matter of what the turn's acts are called.
#[verifier::spinoff_prover]
proof fn lemma_turned_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, off: nat, p: SpecPlain, bad: bool, m: int, e: int, n: int)
    requires
        alike(l, z, in_turn(h, l, at), in_turn(h, z, at)),
        alike(l, z, at_read(h, l, at), at_read(h, z, at)),
        brought(h, l, at, m, e),
        ({
            let (a, u) = (at_read(h, z, at), at_read(h, l, at));
            &&& u.len() > 0 && a.len() > 0 && !is_rec(a.last())
            &&& u == l.acts.take(u.len() as int) && u.len() <= m
            &&& a == z.acts.take(a.len() as int) && a.len() <= in_turn(h, z, at).len() <= z.acts.len()
            &&& in_turn(h, z, at) == z.acts.take(in_turn(h, z, at).len() as int)
        }),
        turned_at(h, cfg, l, l.acts.take(m), l.acts.take(e), ev_data(h[at]), ev_peer(h[at]), judged_after(ev_data(h[at]), off, bad), p, n),
        !turned_oddly(h, cfg, l, in_turn(h, l, at), n, at, off, p, bad),
        !bad ==> off < ev_data(h[at]).len() && quic::api_spec::opened::packet_at(ev_data(h[at]), off),
        crate::later::opens_after_clock(l, at, e),
        crate::later::opens_here_alone(h, l, at, m, e),
        ticks_ok(h, l),
        born(l) <= at,
    ensures
        seen_to(h, cfg, z, at_read(h, z, at), in_turn(h, z, at), at, off, p, bad),
{
    let (c, b, u, a) = (in_turn(h, l, at), in_turn(h, z, at), at_read(h, l, at), at_read(h, z, at));
    lemma_brought_in(h, l, at, m, e);
    assert(m <= n <= e) by {
        reveal(came_to);
    }
    assert(l.acts.take(e).take(n) =~= c.take(n));
    assert(c.take(u.len() as int) =~= u && b.take(a.len() as int) =~= a);
    assert(b[a.len() - 1] == a.last());
    if !bad {
        lemma_opened_first(h, cfg, l, at, off, p, m, e, n);
        lemma_opened_rest(h, cfg, l, at, off, p, m, e, n);
    }
    let k = lemma_cut_past(c, b, u.len() as int, a.len() as int, n);
    lemma_turned(h, cfg, l, z, c, b, a, n, k, at, off, p, bad);
}

proof fn lemma_blind_addrs(h: Seq<Ev>, a: Seq<Act>)
    ensures
        addrs(h, strip(a)) == addrs(h, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_blind_addrs(h, a.drop_last());
        if !is_rec(a.last()) {
            let s = strip(a.drop_last());
            assert(s.push(blank(a.last())).drop_last() =~= s);
        }
    }
}

proof fn lemma_quiet_addrs(h: Seq<Ev>, a: Seq<Act>, x: int, y: int)
    requires
        0 <= x <= y <= a.len(),
        forall|i: int| x <= i < y ==> !is_rx(#[trigger] a[i]) && !(a[i] is Dropped),
    ensures
        addrs(h, a.take(y)) == addrs(h, a.take(x)),
    decreases y - x,
{
    if x < y {
        lemma_quiet_addrs(h, a, x, y - 1);
        let b = a.take(y);
        assert(b.drop_last() =~= a.take(y - 1));
        assert(b.last() == a[y - 1]);
        assert(!is_rx(b.last()));
    }
}

/// Both begin at the same address of the server's.
#[verifier::spinoff_prover]
proof fn lemma_home_too(h: Seq<Ev>, l: Life, z: Life, n: int, m: int, x: Addr)
    requires
        same_life(l, z),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
        0 < n <= z.acts.len(),
        0 <= m <= l.acts.len(),
        at_home(h, z.acts.take(n), x),
    ensures
        at_home(h, l.acts.take(m), x),
{
    lemma_blind_ends(h, l, z);
    if m > 0 {
        assert(l.acts.take(m)[0] == l.acts[0] && z.acts.take(n)[0] == z.acts[0]);
    }
}

/// The first act of `z` is no clock read, so there is one before each.
#[verifier::spinoff_prover]
proof fn lemma_read_later(l: Life, z: Life, t: int)
    requires
        same_life(l, z),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
        until_tick(z, t) is Some,
    ensures
        until_tick(z, t)->0.len() > 0,
        until_tick(z, t)->0 == z.acts.take(until_tick(z, t)->0.len() as int),
{
    let i = choose|i: int| 0 <= i < z.acts.len() && z.acts[i] == (Act::Tick { at: t });
    assert(blank(l.acts[0]) == blank(z.acts[0])) by {
        reveal(same_life);
        lemma_strip_len(l.acts);
        lemma_strip_len(z.acts);
    }
    assert(i != 0);
}

/// A life that takes datagrams from the address at the clock read does when the datagram is taken up.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_room(h: Seq<Ev>, l: Life, z: Life, at: int, m: int, e: int)
    requires
        same_life(l, z),
        ticks_ok(h, l),
        life_timed(h, l),
        life_timed(h, z),
        until_tick(z, tick_of(h, at)) is Some,
        brought(h, l, at, m, e),
        takes_from(h, until_tick(z, tick_of(h, at))->0, ev_peer(h[at])),
    ensures
        takes_from(h, l.acts.take(m), ev_peer(h[at])),
{
    let (t, u) = (tick_of(h, at), at_read(h, l, at));
    lemma_until_value(h, l, z, t);
    let (a, b) = (until_tick(z, t)->0, until_tick(l, t)->0);
    assert(strip(a) == strip(b)) by {
        reveal(same_life);
    }
    lemma_blind_addrs(h, a);
    lemma_blind_addrs(h, b);
    assert(u.drop_last() =~= b);
    let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
    assert(u =~= l.acts.take(i + 1));
    lemma_quiet_addrs(h, l.acts, u.len() as int, m);
    lemma_read_later(l, z, t);
    lemma_home_too(h, l, z, a.len() as int, m, ev_peer(h[at]));
}

/// A life that had a clock read when the datagram came began with an earlier one.
#[verifier::spinoff_prover]
proof fn lemma_born_earlier(h: Seq<Ev>, l: Life, z: Life, at: int)
    requires
        same_life(l, z),
        ticks_ok(h, l),
        life_timed(h, l),
        life_timed(h, z),
        until_tick(z, tick_of(h, at)) is Some,
        0 <= at,
    ensures
        born(z) < at,
        born(l) < at,
{
    lemma_until_value(h, l, z, tick_of(h, at));
    lemma_blind_ends(h, l, z);
    lemma_clock_before(h, at);
    let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: tick_of(h, at) });
    assert(l.acts[i] is Tick);
}

/// `lemma_one_met`'s end, once the life is known to have had its room, apart for the rlimit.
#[verifier::spinoff_prover]
proof fn lemma_one_turned(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool, m: int, e: int)
    requires
        alike(l, z, in_turn(h, l, at), in_turn(h, z, at)),
        alike(l, z, at_read(h, l, at), at_read(h, z, at)),
        brought(h, l, at, m, e),
        ({
            let (a, u) = (at_read(h, z, at), at_read(h, l, at));
            &&& u.len() > 0 && a.len() > 0 && !is_rec(a.last())
            &&& u == l.acts.take(u.len() as int) && u.len() <= m
            &&& a == z.acts.take(a.len() as int) && a.len() <= in_turn(h, z, at).len() <= z.acts.len()
            &&& in_turn(h, z, at) == z.acts.take(in_turn(h, z, at).len() as int)
        }),
        !was_over(h, cfg, l, m, at) && !was_over(h, cfg, l, e, at + 1),
        each_answered(h, cfg, l, at, m, e),
        !packet_corner(h, cfg, l, at, off, g, p, bad),
        opens_under(h, cfg, l, l.acts.take(m), ev_data(h[at]), off, g, p, bad),
        must_try(h, cfg, l, l.acts.take(m), at, off, g, p.kind, p.pn),
        !odd_initial(l.acts, ev_data(h[at]), p),
        !crate::second_out::to_another(ev_data(h[at]), p.dcid),
        !(p.kind is OneRtt) && ev_peer(h[at]) != ev_peer(h[born(l)]) ==> current_path(h, cfg, z, at_read(h, z, at)) == ev_peer(h[born(l)]),
        crate::later::opens_after_clock(l, at, e),
        crate::later::opens_here_alone(h, l, at, m, e),
        ticks_ok(h, l),
        born(l) <= at,
    ensures
        seen_to(h, cfg, z, at_read(h, z, at), in_turn(h, z, at), at, off, p, bad),
{
    let (a, c, d, x) = (at_read(h, z, at), l.acts.take(m), ev_data(h[at]), ev_peer(h[at]));
    lemma_no_corner(h, cfg, l, z, at, off, g, p, bad, m, e);
    if !bad && act_since(l, c.len(), e as nat, at, p) {
        lemma_act_too(h, l, z, at, m, e, p);
    } else if !(p.kind is OneRtt) && x != ev_peer(h[born(l)]) {
        assert(x != current_path(h, cfg, z, a));
        assert(passed_over(h, cfg, z, a, in_turn(h, z, at), at, off, p));
    } else {
        let n = choose|n: int| #[trigger] turned_at(h, cfg, l, c, l.acts.take(e), d, x, judged_after(d, off, bad), p, n);
        assert(!bad ==> off < d.len() && quic::api_spec::opened::packet_at(d, off)) by {
            reveal(opens_under);
            crate::opens_here::lemma_there(d, off);
        }
        lemma_turned_there(h, cfg, l, z, at, off, p, bad, m, e, n);
    }
}

/// **One packet**: outside the corners `heard_out` gives what the master asks.
#[verifier::spinoff_prover]
proof fn lemma_one_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool, m: int, e: int)
    requires
        same_life(l, z),
        ticks_ok(h, l),
        life_timed(h, l),
        life_timed(h, z),
        until_tick(z, tick_of(h, at)) is Some,
        0 <= at,
        brought(h, l, at, m, e),
        crate::later::opens_after_clock(l, at, e),
        crate::later::opens_here_alone(h, l, at, m, e),
        was_over(h, cfg, l, m, at) || !takes_from(h, l.acts.take(m), ev_peer(h[at])) || each_answered(h, cfg, l, at, m, e),
        takes_from(h, until_tick(z, tick_of(h, at))->0, ev_peer(h[at])),
        !packet_corner(h, cfg, l, at, off, g, p, bad),
        !(p.kind is OneRtt) ==> current_path(h, cfg, z, at_read(h, z, at)) == ev_peer(h[born(l)]),
        asked_for(h, cfg, z, at_read(h, z, at), at, off, g, p, bad),
    ensures
        seen_to(h, cfg, z, at_read(h, z, at), in_turn(h, z, at), at, off, p, bad),
{
    let (a, c, d, x) = (at_read(h, z, at), l.acts.take(m), ev_data(h[at]), ev_peer(h[at]));
    lemma_turn_alike(h, l, z, at);
    lemma_reads_alike(h, cfg, l, z, at, m, e, p.kind);
    if was_over(h, cfg, l, m, at) || was_over(h, cfg, l, e, at + 1) {
        lemma_brought_had(h, l, at, m, e);
        lemma_over_carried(h, cfg, l, z, at, if was_over(h, cfg, l, m, at) { at } else { at + 1 }, if was_over(h, cfg, l, m, at) { m } else { e });
        return;
    }
    lemma_born_earlier(h, l, z, at);
    lemma_opens_too(h, cfg, l, z, c, a, at, off, g, p, bad);
    lemma_asked_initial(h, cfg, z, a, at, off, g, p, bad);
    lemma_not_odd(h, l, z, a, at, p);
    lemma_room(h, l, z, at, m, e);
    // The master asks for no packet to another ID than the datagram's first (`addressed`).
    assert(!crate::second_out::to_another(d, p.dcid));
    lemma_asked_gen(h, cfg, z, at_read(h, z, at), at, off, g, p, bad);
    lemma_asked_must(h, cfg, l, z, at, off, g, p, m, e);
    lemma_one_turned(h, cfg, l, z, at, off, g, p, bad, m, e);
}

/// A handshake packet that the master asks for finds the connection at the address where it began.
#[verifier::spinoff_prover]
proof fn lemma_at_birth(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        early(h, cfg, l, z, at),
        same_life(l, z),
        ticks_ok(h, l),
        life_timed(h, l),
        life_timed(h, z),
        0 <= at,
        until_tick(z, tick_of(h, at)) is Some,
        until_tick(l, tick_of(h, at)) is Some,
        dcid_of(ev_data(h[at])) == Some(p.dcid) && names(h, cfg, l, at, p.dcid),
        !packet_corner(h, cfg, l, at, off, g, p, bad),
        asked_for(h, cfg, z, at_read(h, z, at), at, off, g, p, bad),
        !(p.kind is OneRtt),
    ensures
        current_path(h, cfg, z, at_read(h, z, at)) == ev_peer(h[born(l)]) || over_then(h, cfg, z, in_turn(h, z, at), at),
{
    hide(discarded);
    let (a, x) = (at_read(h, z, at), ev_peer(h[born(l)]));
    let (m, e) = lemma_early_at(h, cfg, l, z, at, p.dcid);
    lemma_reads_alike(h, cfg, l, z, at, m, e, p.kind);
    if was_over(h, cfg, l, m, at) {
        assert(h[at] is Recv) by {
            reveal(brought);
        }
        lemma_brought_had(h, l, at, m, e);
        lemma_over_carried(h, cfg, l, z, at, at, m);
        return;
    }
    assert(!discarded(h, cfg, l, l.acts.take(m), p.kind)) by {
        assert(a.take(a.len() as int) =~= a);
    }
    assert(a[0] is Opened || a[0] is Refused) by {
        lemma_same_front(l, z);
        assert(a[0] == z.acts[0]);
    }
    crate::home::lemma_home_path(h, cfg, z, a, x);
}

#[verifier::spinoff_prover]
proof fn lemma_early_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, x: Seq<u8>) -> (r: (int, int))
    requires
        early(h, cfg, l, z, at),
        until_tick(l, tick_of(h, at)) is Some,
        dcid_of(ev_data(h[at])) == Some(x) && names(h, cfg, l, at, x),
    ensures
        brought(h, l, at, r.0, r.1),
        was_over(h, cfg, l, r.0, at) || crate::early_home::grown(h, cfg, l, l.acts.take(r.0)) || crate::home::homebody(h, at_read(h, z, at), ev_peer(h[born(l)])),
{
    reveal(early);
    choose|m: int, e: int| #[trigger]
        brought(h, l, at, m, e) && (was_over(h, cfg, l, m, at) || crate::early_home::grown(h, cfg, l, l.acts.take(m)) || crate::home::homebody(
            h, at_read(h, z, at), ev_peer(h[born(l)])))
}

/// Loss recovery's acts are none of the first.
proof fn lemma_same_front(l: Life, z: Life)
    requires
        same_life(l, z),
        l.acts.len() > 0,
        l.acts[0] is Opened || l.acts[0] is Refused,
    ensures
        z.acts.len() > 0,
        z.acts[0] is Opened || z.acts[0] is Refused,
{
    reveal(same_life);
    lemma_strip_len(l.acts);
    lemma_strip_len(z.acts);
    assert(z.acts.len() > 0) by {
        assert(strip(l.acts).len() > 0);
    }
    assert(blank(l.acts[0]) == blank(z.acts[0])) by {
        assert(strip(l.acts)[0] == strip(z.acts)[0]);
    }
}

/// Outside the corners the answer is an act, another address, or a turn.
#[verifier::spinoff_prover]
proof fn lemma_no_corner(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool, m: int, e: int)
    requires
        brought(h, l, at, m, e),
        !was_over(h, cfg, l, m, at) && !was_over(h, cfg, l, e, at + 1),
        each_answered(h, cfg, l, at, m, e),
        !packet_corner(h, cfg, l, at, off, g, p, bad),
        opens_under(h, cfg, l, l.acts.take(m), ev_data(h[at]), off, g, p, bad),
        must_try(h, cfg, l, l.acts.take(m), at, off, g, p.kind, p.pn),
        !odd_initial(l.acts, ev_data(h[at]), p),
        !crate::second_out::to_another(ev_data(h[at]), p.dcid),
    ensures
        ({
            let (c, d, x) = (l.acts.take(m), ev_data(h[at]), ev_peer(h[at]));
            ||| !bad && act_since(l, c.len(), e as nat, at, p)
            ||| !(p.kind is OneRtt) && x != ev_peer(h[born(l)])
            ||| exists|n: int| #[trigger] turned_at(h, cfg, l, c, l.acts.take(e), d, x, judged_after(d, off, bad), p, n)
        }),
        forall|n: int| #[trigger] turned_at(h, cfg, l, l.acts.take(m), l.acts.take(e), ev_data(h[at]), ev_peer(h[at]), judged_after(ev_data(h[at]), off, bad), p, n)
            ==> !turned_oddly(h, cfg, l, in_turn(h, l, at), n, at, off, p, bad),
{
    let (c, d, x) = (l.acts.take(m), ev_data(h[at]), ev_peer(h[at]));
    assert(!corner_at(h, cfg, l, at, off, g, p, bad, m, e));
    assert(!(bad && before_error(h, cfg, l, c, d, off))) by {
        reveal(corner_at);
    }
    assert forall|n: int| #[trigger] turned_at(h, cfg, l, c, l.acts.take(e), d, x, judged_after(d, off, bad), p, n) implies !turned_oddly(
        h, cfg, l, in_turn(h, l, at), n, at, off, p, bad) by {
        reveal(corner_at);
    }
    assert(packet_answered(h, cfg, l, l.acts.take(m), e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, bad));
}

// =====================================================================================================================
// Every datagram
// =====================================================================================================================

/// What `heard_out` says of the acts `m` to `e` of the datagram's turn.
#[verifier::opaque]
spec fn came_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, e: int) -> bool {
    brought(h, l, at, m, e) && crate::later::opens_after_clock(l, at, e) && crate::later::opens_here_alone(h, l, at, m, e) && (was_over(h, cfg, l, m, at) || !takes_from(h, l.acts.take(m), ev_peer(h[at])) || each_answered(h, cfg, l, at, m, e))
}

#[verifier::spinoff_prover]
proof fn lemma_came_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, x: Seq<u8>) -> (r: (int, int))
    requires
        heard_out(h, cfg, l, at),
        until_tick(l, tick_of(h, at)) is Some,
        dcid_of(ev_data(h[at])) == Some(x),
        names(h, cfg, l, at, x),
    ensures
        came_out(h, cfg, l, at, r.0, r.1),
{
    reveal(heard_out);
    reveal(came_out);
    choose|m: int, e: int| #[trigger]
        brought(h, l, at, m, e) && crate::later::opens_after_clock(l, at, e) && crate::later::opens_here_alone(h, l, at, m, e) && (was_over(h, cfg, l, m, at) || !takes_from(h, l.acts.take(m), ev_peer(h[at])) || each_answered(h, cfg, l, at, m, e))
}

/// Each life of the list heard the datagram out.
#[verifier::spinoff_prover]
proof fn lemma_one_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int)
    requires
        all_heard_out(h, cfg, ls),
        same_lives(ls, ms),
        0 <= j < ls.len(),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        1 <= at < h.len() && h[at] is Recv,
        !unlucky_turn(h, ms, at),
    ensures
        heard_out(h, cfg, ls[j], at),
{
    if unlucky_turn(h, ls, at) {
        let r = choose|r: int| tick_of(h, at) < r < at && #[trigger] unlucky(h, ls, r);
        lemma_same_unlucky(h, ls, ms, r);
    }
    reveal(all_heard_out);
    assert(h[at] is Recv && ls[j] == ls[j]);
}

/// And each that was so young then was where it began.
#[verifier::spinoff_prover]
proof fn lemma_one_early(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int)
    requires
        all_early(h, cfg, ls, ms),
        same_lives(ls, ms),
        0 <= j < ls.len(),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        1 <= at < h.len() && h[at] is Recv,
        !unlucky_turn(h, ms, at),
    ensures
        early(h, cfg, ls[j], ms[j], at),
{
    if unlucky_turn(h, ls, at) {
        let r = choose|r: int| tick_of(h, at) < r < at && #[trigger] unlucky(h, ls, r);
        lemma_same_unlucky(h, ls, ms, r);
    }
    reveal(all_early);
    assert(h[at] is Recv && ls[j] == ls[j]);
}

/// So the packets of the datagram are met, but for the corners.
#[verifier::spinoff_prover]
proof fn lemma_heard_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        heard_out(h, cfg, l, at),
        early(h, cfg, l, z, at),
        same_life(l, z),
        ticks_ok(h, l),
        life_timed(h, l),
        life_timed(h, z),
        0 <= at,
        until_tick(z, tick_of(h, at)) is Some,
        takes_from(h, until_tick(z, tick_of(h, at))->0, ev_peer(h[at])),
        !packet_corner(h, cfg, l, at, off, g, p, bad),
        asked_for(h, cfg, z, at_read(h, z, at), at, off, g, p, bad),
        addressed(h, cfg, z, at, p),
    ensures
        seen_to(h, cfg, z, at_read(h, z, at), in_turn(h, z, at), at, off, p, bad),
{
    lemma_blind_until(l, z, tick_of(h, at));
    lemma_blind_ends(h, l, z);
    lemma_was_named(h, cfg, l, z, at, p);
    let (m, e) = lemma_came_out(h, cfg, l, at, p.dcid);
    assert(brought(h, l, at, m, e) && crate::later::opens_after_clock(l, at, e) && crate::later::opens_here_alone(h, l, at, m, e) && (was_over(h, cfg, l, m, at) || !takes_from(h, l.acts.take(m), ev_peer(h[at])) || each_answered(h, cfg, l, at, m, e))) by {
        reveal(came_out);
    }
    if !(p.kind is OneRtt) {
        lemma_at_birth(h, cfg, l, z, at, off, g, p, bad);
        if over_then(h, cfg, z, in_turn(h, z, at), at) {
            return;
        }
    }
    lemma_one_met(h, cfg, l, z, at, off, g, p, bad, m, e);
}

/// **`all_opened` and `errors_seen` of every life that was there, but for the packets of the corners**: `ms` are the lives `ls` with loss recovery's
/// acts among them.
#[verifier::spinoff_prover]
pub proof fn lemma_packet_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, at: int, j: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        all_heard_out(h, cfg, ls),
        all_early(h, cfg, ls, ms),
        same_lives(ls, ms),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        life_timed(h, ls[j]),
        forall|j: int| 0 <= j < ls.len() ==> life_timed(h, #[trigger] ls[j]),
        forall|j: int| 0 <= j < ms.len() ==> life_timed(h, #[trigger] ms[j]),
        1 <= at < h.len() && h[at] is Recv,
        !unlucky_turn(h, ms, at),
        until_tick(ms[j], tick_of(h, at)) is Some,
        takes_from(h, until_tick(ms[j], tick_of(h, at))->0, ev_peer(h[at])),
        !packet_corner(h, cfg, ls[j], at, off, g, p, bad),
    ensures
        packet_met(h, cfg, ms[j], at_read(h, ms[j], at), in_turn(h, ms[j], at), at, off, g, p, bad),
{
    let (l, z) = (ls[j], ms[j]);
    assert(ls.len() == ms.len() && same_life(l, z)) by {
        reveal(same_lives);
    }
    lemma_one_heard(h, cfg, ls, ms, at, j);
    lemma_one_early(h, cfg, ls, ms, at, j);
    if asked_for(h, cfg, z, at_read(h, z, at), at, off, g, p, bad) {
        lemma_heard_met(h, cfg, l, z, at, off, g, p, bad);
    }
}

/// The life was there before the datagram, so that named it.
#[verifier::spinoff_prover]
proof fn lemma_was_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, at: int, p: SpecPlain)
    requires
        same_life(l, z),
        ticks_ok(h, l),
        life_timed(h, l),
        life_timed(h, z),
        until_tick(l, tick_of(h, at)) is Some,
        born(l) == born(z),
        0 <= at,
        addressed(h, cfg, z, at, p),
    ensures
        dcid_of(ev_data(h[at])) == Some(p.dcid) && names(h, cfg, l, at, p.dcid),
{
    lemma_clock_before(h, at);
    let t = tick_of(h, at);
    let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
    assert(l.acts[i] is Tick);
    assert(born(l) < t <= at);
    lemma_blind_named(h, cfg, l, z, at, p.dcid);
}

} // verus!
