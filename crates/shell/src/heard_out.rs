//! `master::received_ok` over the lives, of the history alone: each packet of each datagram `h[at]` that names a life and opens under its keys is an
//! act of that life, or the acts and the datagram show why not (`excused.rs`), or the turn's draw was unlucky, or the life takes nothing in from then
//! on. No word of the server's state: which unit took the datagram up, and which connection it went to, are found in the proof (`excused_run.rs` has the
//! same of a unit and its slot).
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::woven::whole;
use crate::moved_over::over_moved;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, no_drop, slot_amp};
use crate::birthplace::*;
use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::excused_run::*;
use crate::gens::*;
use crate::later::{opens_after_clock, opens_here_alone};
use crate::heard::*;
use crate::heard_step::*;
use crate::key_early::{all_rx_came, came_in, early_told, opened_rx};
use crate::second_out::none_app;
use quictls::api_spec::qs_taken::{came_as, came_at};
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::progress::*;
use crate::master::*;
use crate::met_run::*;
use crate::opened_from::*;
use crate::opens_here::opens_under;
use crate::outs::logs_same;
use crate::reaches::{lemma_reaches, reached};
use crate::received::{at_read, lemma_as_read, lemma_lives_then};
use crate::slot_paths::*;
use crate::taken::{lemma_added, lemma_prefix, took};
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::gen_held::held_kp;
use crate::why_run::{all_led, first_rx, led_ok, lemma_led_known};
use crate::wrote::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::opened::packet_at;
use quic::api_spec::p4d::*;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_link::rx_ready;
use quictls::api_spec::qs_opens::*;
use quictls::api_spec::qs_taken::{began, began_at};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::updates::kp_sum;
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;

verus! {

// ---- the statement -------------------------------------------------------------------------------------------------------

/// Act `x` is of no event from `h[n]` on.
pub open spec fn placed_by(x: Act, n: int) -> bool {
    (x matches Act::Tick { at } ==> at < n) && forall|at: int| #[trigger] takes(x, at) ==> at < n
}

/// The acts `m`..`e` of life `l` are those of the datagram `h[at]`: before them it did all it did before `h[at]`, and received nothing since the
/// clock read of that turn, and gave no address up; and none up to `e` is of an event after `h[at]`.
pub open spec fn brought(h: Seq<Ev>, l: Life, at: int, m: int, e: int) -> bool {
    &&& at_read(h, l, at).len() <= m <= e <= l.acts.len()
    &&& forall|i: int| at_read(h, l, at).len() <= i < m ==> !is_rx(#[trigger] l.acts[i]) && !(l.acts[i] is Tick) && !(l.acts[i] is Dropped)
    &&& forall|i: int| 0 <= i < m ==> placed_by(#[trigger] l.acts[i], at)
    &&& forall|i: int| 0 <= i < e ==> placed_by(#[trigger] l.acts[i], at + 1)
    &&& forall|i: int| m <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at: b, .. } ==> at < b)
}

/// While no packet of a generation came, but the first, the key phase's record has no number of it.
pub open spec fn old_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, kp: Option<SpecKeyPhase>) -> bool {
    kp matches Some(x) ==> forall|g: nat|
        g >= 1 && !#[trigger] shown_before(h, cfg, l, l.acts, at, g) ==> forall|j: int| 0 <= j < x.rx.len() ==> (#[trigger] x.rx[j]).1 != g
}

/// A generation that a server has to try on the packet at `off` of `h[at]`, by the acts `a` before it (RFC 9001 §6.1 to §6.5): the packet has its Key
/// Phase bit, and it is the last one used, no packet of the next having come; or the next one, if a client may have sent the packet `pn` under it
/// (`master::may_update`). How long the last one is tried once a packet of the next came is open: docs/carryovers.tsv, e4-gen-tried.
/// And with a generation that the server began since the turn's clock read, when it had `u` last used: the next after `u`, and `u` and the one
/// before it while no packet of the one after came.
#[verifier::opaque]
pub open spec fn must_try(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, k: PacketKind, pn: u64) -> bool {
    k is OneRtt ==> {
        &&& kp_bit(ev_data(h[at]).skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, l, a, k, g)->0.rx.hp) == (g % 2 == 1)
        &&& (g == gen_used(a) && !shown_before(h, cfg, l, a, at, g + 1)) || (g == gen_used(a) + 1 && may_update(a, gen_used(a), pn))
            // the one before the last used, while no packet of that came
            || (g + 1 == gen_used(a) && !shown_before(h, cfg, l, a, at, g + 1))
            // the server began a generation within the turn: what had to be tried at its clock read still has to
            || (until_tick(l, tick_of(h, at)) is Some && gen_used(at_read(h, l, at)) < gen_used(a) && (g == gen_used(at_read(h, l, at)) + 1 || ((g
            == gen_used(at_read(h, l, at)) || g + 1 == gen_used(at_read(h, l, at))) && !shown_before(h, cfg, l, a, at, g + 1))))
    }
}

/// Each packet of `h[at]` is answered (`packet_answered`), the acts of the datagram being `m`..`e`.
pub open spec fn each_answered(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, at: int, m: int, e: int) -> bool {
    let a = l.acts.take(m);
    forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] opens_under(h, cfg, l, a, ev_data(h[at]), off, g, p, bad) && must_try(h, cfg, l, a, at, off, g, p.kind, p.pn)
        ==> packet_answered(h, cfg, l, y, a, e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, bad)
}

/// Life `l` heard out the datagram `h[at]`: if that names it and it takes datagrams from there (`takes_from`), each packet is answered, unless the
/// life was over (`was_over`).
#[verifier::opaque]
pub open spec fn heard_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, at: int) -> bool {
    until_tick(l, tick_of(h, at)) is Some && (dcid_of(ev_data(h[at])) matches Some(x) && names(h, cfg, l, at, x)) ==> exists|m: int, e: int| #[trigger]
        brought(h, l, at, m, e) && opens_after_clock(l, at, e) && opens_here_alone(h, l, at, m, e) && (over_moved(h, cfg, l, y, m, at) || !takes_from(h, l.acts.take(m), ev_peer(h[at])) || each_answered(h, cfg, l, y, at, m, e))
}

/// Every datagram of the history, by every life there.
#[verifier::opaque]
pub open spec fn all_heard_out(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() ==> unlucky_turn(h, ls, at) || heard_out(h, cfg, ls[j], ms[j], at)
}

// ---- the generation ------------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_key_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, g: nat, key: SpecKeyPair)
    requires
        told_by(h, cfg.chains, l, log),
        log.len() > 0,
        key_is(log, PacketKind::OneRtt, g, key),
    ensures
        keys_of(h, cfg, l, l.acts, PacketKind::OneRtt, g) == Some(key),
{
    hide(keys_of);
    reveal(told_by);
    assert(log.take(log.len() as int) =~= log);
    crate::heard_fold::lemma_keys(h, cfg, l, l.acts, log, log.len() as int, PacketKind::OneRtt, g, key);
}

#[verifier::spinoff_prover]
proof fn lemma_shows(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, d: Seq<u8>, g: nat, off: nat, seen: nat, key: SpecKeyPair)
    requires
        packet_at(d, off),
        keys_of(h, cfg, l, a, PacketKind::OneRtt, g) == Some(key),
        removed(log, d, off, seen, PacketKind::OneRtt, key) matches Ok((p, _)) ==> p is Some,
    ensures
        shows_gen(h, cfg, l, a, d, g, off, largest_got(log.take(seen as int), PacketKind::OneRtt)),
{
    hide(keys_of);
    let k = PacketKind::OneRtt;
    let x = quic::conn::space_idx(k);
    assert(Seq::new(3, |i: int| if i == x { keys_of(h, cfg, l, a, k, g) } else { None }) =~= Seq::new(3, |i: int| if i == x { Some(key) } else { None }));
}

/// A packet that showed a generation, by the log, showed it by the acts.
#[verifier::spinoff_prover]
pub proof fn lemma_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, d: Seq<u8>, g: nat) -> (r: (nat, int))
    requires
        told_by(h, cfg.chains, l, log),
        log.len() > 0,
        began(log, d, g),
    ensures
        0 <= r.1 <= l.acts.len(),
        shows_gen(h, cfg, l, l.acts, d, g, r.0, largest_opened(l.acts.take(r.1), PacketKind::OneRtt)),
{
    reveal(began);
    let (off, seen, key) = choose|off: nat, seen: nat, key: SpecKeyPair| #[trigger] began_at(log, d, g, off, seen, key);
    lemma_key_acts(h, cfg, l, log, g, key);
    lemma_shows(h, cfg, l, l.acts, log, d, g, off, seen, key);
    let s = crate::heard_fold::lemma_largest_held(h, cfg, l, log, seen as int, PacketKind::OneRtt);
    (off, s)
}

/// No packet of the generation `g` came, so the record has no number of it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_old_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, h0: Seq<Ev>, log: Seq<TlsCall>, x: SpecKeyPhase, at: int, g: nat)
    requires
        told_by(h, cfg.chains, l, log),
        log.len() > 0,
        all_rx_came(h0, log, x.rx),
        h0.is_prefix_of(h),
        at == h0.len(),
        !shown_before(h, cfg, l, l.acts, at, g),
    ensures
        forall|j: int| 0 <= j < x.rx.len() ==> (#[trigger] x.rx[j]).1 != g,
{
    assert forall|j: int| 0 <= j < x.rx.len() implies (#[trigger] x.rx[j]).1 != g by {
        if x.rx[j].1 == g {
            let z = x.rx[j];
            assert(x.rx.contains(z));
            assert(came_in(h0, log, z.1, z.0));
            let i = choose|i: int| 0 <= i < h0.len() && (#[trigger] h0[i]) is Recv && came_as(log, ev_data(h0[i]), z.1, z.0);
            assert(h[i] == h0[i]);
            lemma_came_began(log, ev_data(h[i]), z.1, z.0);
            let r = lemma_shown(h, cfg, l, log, ev_data(h[i]), g);
            assert(shows_gen(h, cfg, l, l.acts, ev_data(h[i]), g, r.0, largest_opened(l.acts.take(r.1), PacketKind::OneRtt)));
            assert(shown_before(h, cfg, l, l.acts, at, g));
        }
    }
}

/// With no number of the generation in use, the keys of the one before are held and tried on every number.
#[verifier::spinoff_prover]
proof fn lemma_prev_tried(x: SpecKeyPhase, pn: u64)
    requires
        kp_inv(x),
        x.gen >= 1,
        forall|j: int| 0 <= j < x.rx.len() ==> (#[trigger] x.rx[j]).1 != x.gen,
    ensures
        gen_tried(x, (x.gen - 1) as nat, pn),
{
    reveal(kp_history);
    let i = (x.gen - 1) as nat;
    if x.prev_rx is None {
        assert(!rx_held(x.gen, false, i));
        assert(rx_after(x.rx, i));
        let j = choose|j: int| 0 <= j < x.rx.len() && (#[trigger] x.rx[j]).1 > i;
        assert(x.rx[j].1 == x.gen);
    }
}

proof fn lemma_came_began(log: Seq<TlsCall>, d: Seq<u8>, g: nat, pn: u64)
    requires
        came_as(log, d, g, pn),
    ensures
        began(log, d, g),
{
    reveal(came_as);
    reveal(began);
    let (off, seen, key) = choose|off: nat, seen: nat, key: SpecKeyPair| #[trigger] came_at(log, d, g, pn, off, seen, key);
    assert(began_at(log, d, g, off, seen, key));
}

/// The key phase of an open connection: the last generation used, or the next, begun by the client.
proof fn lemma_phase_there(s: SpecServer, w: World, h: Seq<Ev>, cfg: SpecConfig, c: ConnId, at: int)
    requires
        slots_led(s, w),
        w.who.contains_key(c),
        s.hist.is_prefix_of(h),
        at == s.hist.len(),
        told_by(h, cfg.chains, w.ls[w.who[c]], s.slots[c].q.log),
        s.slots[c].q.log.len() > 0,
        s.slots[c].q.kp is Some,
    ensures
        ({
            let (l, x) = (w.ls[w.who[c]], s.slots[c].q.kp->0);
            &&& gen_used(l.acts) <= x.gen <= gen_used(l.acts) + 1
            &&& x.gen == gen_used(l.acts) + 1 ==> shown_before(h, cfg, l, l.acts, at, x.gen)
        }),
        old_held(h, cfg, w.ls[w.who[c]], at, s.slots[c].q.kp),
{
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    reveal(slots_led);
    assert(gens_told(s.hist, l.acts, q));
    reveal(gens_told);
    let x = q.kp->0;
    assert(early_told(s.hist, l.acts, q));
    assert forall|g: nat| g >= 1 && !#[trigger] shown_before(h, cfg, l, l.acts, at, g) implies forall|j: int| 0 <= j < x.rx.len() ==> (#[trigger] x.rx[j]).1
        != g by {
        assert(all_rx_came(s.hist, q.log, x.rx)) by {
            reveal(early_told);
        }
        lemma_old_kept(h, cfg, l, s.hist, q.log, x, at, g);
    }
    if x.gen == gen_used(l.acts) + 1 {
        let i = choose|i: int| 0 <= i < s.hist.len() && (#[trigger] s.hist[i]) is Recv && began(q.log, ev_data(s.hist[i]), x.gen);
        assert(h[i] == s.hist[i]);
        let r = lemma_shown(h, cfg, l, q.log, ev_data(h[i]), x.gen);
        assert(shows_gen(h, cfg, l, l.acts, ev_data(h[i]), x.gen, r.0, largest_opened(l.acts.take(r.1), PacketKind::OneRtt)));
    }
}

/// The packets opened in the generation in use bar the one before it from a packet with a higher number, or there is none before it.
proof fn lemma_next_tried(a: Seq<Act>, x: SpecKeyPhase, pn: u64)
    requires
        kp_inv(x),
        opened_rx(a, Some(x)),
        may_update(a, x.gen, pn),
    ensures
        gen_tried(x, x.gen + 1, pn),
{
    reveal(kp_history);
    if x.gen > 0 {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } && p.kind is OneRtt && gen == x.gen && p.pn <= pn);
        let z = (a[i]->Opened_p.pn, x.gen);
        assert(x.rx.contains(z));
        let j = choose|j: int| 0 <= j < x.rx.len() && x.rx[j] == z;
        assert(x.rx[j].1 == x.gen);
    }
}

/// The number of a 1-RTT packet that opens is the one its header protection gives.
proof fn lemma_opens_pn(h: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, d: Seq<u8>, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        opens_under(h, cfg, z, a, d, off, g, p, bad),
        p.kind is OneRtt,
    ensures
        pn_at(d, off, keys_of(h, cfg, z, a, p.kind, g)->0, largest_opened(a, p.kind)) == p.pn,
{
    hide(keys_of);
    reveal(opens_under);
    let (ks, lg) = (keys_of(h, cfg, z, a, p.kind, g), largest_opened(a, p.kind));
    lemma_read_number(
        d.skip(off as int),
        Seq::new(3, |i: int| if i == quic::conn::space_idx(p.kind) { ks } else { None }),
        Seq::new(3, |i: int| lg),
        p,
    );
}

proof fn lemma_read_number(b: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>, p: SpecPlain)
    requires
        ks.len() == 3 && lg.len() == 3 && ks[2] is Some,
        p.kind is OneRtt,
        match quic::protect::rfc_unprotect(b, ks, lg) {
            Ok((x, _)) => x == Some(p),
            Err((_, x)) => x == p,
        },
    ensures
        p.pn == kp_pn(b, 1 + quic::cid::LOCAL_CID_LEN as nat, ks[2]->0.rx.hp, lg[2]),
{
    hide(quic::protect::rfc_open);
    quic::protect::lemma_header_bounds(b);
    lemma_open_number(b, 1 + quic::cid::LOCAL_CID_LEN as nat, ks[2]->0.rx, lg[2]);
}

proof fn lemma_open_number(b: Seq<u8>, o: nat, k: quic::aead::SpecKeys, lg: Option<u64>)
    ensures
        quic::protect::rfc_open(b, PacketKind::OneRtt, o, k, lg) matches Some((pn, _)) ==> pn == kp_pn(b, o, k.hp, lg),
{
}

/// So a generation to be tried is one that the connection tries.
#[verifier::spinoff_prover]
pub proof fn lemma_must_tries(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, q: SpecQuicServer, at: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        opens_ready(q),
        opened_rx(l.acts, q.kp),
        l.odcid == z.odcid && l.tp == z.tp,
        q.kp matches Some(x) ==> gen_used(l.acts) <= x.gen <= gen_used(l.acts) + 1 && (x.gen == gen_used(l.acts) + 1 ==> shown_before(h, cfg, l, l.acts, at, x.gen)),
        old_held(h, cfg, l, at, q.kp),
        held_kp(gen_used(at_read(h, z, at)), l.acts, q.kp),
        opens_under(h, cfg, z, l.acts, ev_data(h[at]), off, g, p, bad),
        must_try(h, cfg, z, l.acts, at, off, g, p.kind, p.pn),
    ensures
        tries_it_here(h, cfg, q, z, l.acts, ev_data(h[at]), off, g, p.kind),
{
    hide(keys_of);
    hide(kp_bit);
    hide(kp_pn);
    hide(shown_before);
    hide(may_update);
    reveal(must_try);
    reveal(tries_it_here);
    reveal(tries_here);
    if p.kind is OneRtt {
        lemma_opens_pn(h, cfg, z, l.acts, ev_data(h[at]), off, g, p, bad);
        if let Some(x) = q.kp {
            assert(kp_inv(x)) by {
                reveal(opens_ready);
                reveal(rx_ready);
            }
            let (n, u) = (gen_used(l.acts), gen_used(at_read(h, z, at)));
            if x.gen == n + 1 {
                lemma_shown_life(h, cfg, l, z, l.acts, at, x.gen);
            }
            if u < n && (g == u + 1 || ((g == u || g + 1 == u) && !shown_before(h, cfg, z, l.acts, at, g + 1))) {
                // begun within the turn: no packet came under keys past the next after `u`
                assert(x.gen == n);
                if x.gen > u + 2 {
                    assert(phase_opened(x.rx, (x.gen - 1) as nat)) by {
                        reveal(kp_history);
                    }
                    let j = choose|j: int| 0 <= j < x.rx.len() && (#[trigger] x.rx[j]).1 == x.gen - 1;
                    assert(x.rx.contains(x.rx[j]));
                }
                if g == u + 1 {
                    if g + 1 == x.gen {
                        assert forall|j: int| 0 <= j < x.rx.len() implies (#[trigger] x.rx[j]).1 != x.gen by {
                            assert(x.rx.contains(x.rx[j]));
                        }
                        lemma_prev_tried(x, p.pn);
                    }
                } else {
                    let i = g + 1;
                    if shown_before(h, cfg, l, l.acts, at, i) {
                        lemma_shown_life(h, cfg, l, z, l.acts, at, i);
                    }
                    if i < x.gen {
                        assert(phase_opened(x.rx, i)) by {
                            reveal(kp_history);
                        }
                        let j = choose|j: int| 0 <= j < x.rx.len() && (#[trigger] x.rx[j]).1 == i;
                        assert(false);
                    }
                    assert(i == x.gen);
                    lemma_prev_tried(x, p.pn);
                }
            } else if g + 1 == n {
                // the one before the last used: no packet of the last came, so the next was not begun, and its keys are held
                if shown_before(h, cfg, l, l.acts, at, n) {
                    lemma_shown_life(h, cfg, l, z, l.acts, at, n);
                }
                if x.gen == n + 1 {
                    assert(phase_opened(x.rx, n)) by {
                        reveal(kp_history);
                    }
                }
                lemma_prev_tried(x, p.pn);
            } else if x.gen != n + 1 && g == x.gen + 1 {
                lemma_next_tried(l.acts, x, p.pn);
            }
        }
    }
}

/// `shown_before` reads of a life its ID and its transport parameters.
proof fn lemma_shown_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, a: Seq<Act>, at: int, g: nat)
    requires
        l.odcid == z.odcid && l.tp == z.tp,
        shown_before(h, cfg, l, a, at, g),
    ensures
        shown_before(h, cfg, z, a, at, g),
{
    hide(keys_of);
    let (i, off, s) = choose|i: int, off: nat, s: int| 0 <= i < at && h[i] is Recv && 0 <= s <= a.len() && #[trigger] shows_gen(
        h, cfg, l, a, ev_data(h[i]), g, off, largest_opened(a.take(s), PacketKind::OneRtt));
    let lg = largest_opened(a.take(s), PacketKind::OneRtt);
    crate::sealed::lemma_keys_life(h, cfg, l, z, a);
    let k = PacketKind::OneRtt;
    let x = quic::conn::space_idx(k);
    assert(keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, z, a, k, g));
    assert(Seq::new(3, |i: int| if i == x { keys_of(h, cfg, l, a, k, g) } else { None }) =~= Seq::new(3, |i: int| if i == x { keys_of(h, cfg, z, a, k, g) } else { None }));
    assert(shows_gen(h, cfg, z, a, ev_data(h[i]), g, off, lg));
}

// ---- one datagram --------------------------------------------------------------------------------------------------------

/// What the run says of the datagram's slot and life: `l` and `m` before and after its unit, `z` in the end.
#[verifier::opaque]
pub open spec fn led_here(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, c: ConnId, l: Life, m: Life, z: Life, at: int) -> bool {
    &&& life_grows(l, m) && life_grows(m, z)
    &&& at == s.hist.len() && s.hist.is_prefix_of(h)
    &&& ticks_ok(s.hist, l) && forall|i: int, b: int| 0 <= i < l.acts.len() && #[trigger] takes(l.acts[i], b) ==> b < at
    &&& forall|i: int| 0 <= i < m.acts.len() ==> placed_by(#[trigger] m.acts[i], at + 1)
    &&& forall|i: int| l.acts.len() <= i < z.acts.len() ==> ((#[trigger] z.acts[i]) matches Act::Sent { at: b, .. } ==> at < b)
    &&& at_read(h, z, at).is_prefix_of(l.acts)
    &&& forall|i: int| at_read(h, z, at).len() <= i < l.acts.len() ==> !is_rx(#[trigger] l.acts[i]) && !(l.acts[i] is Tick) && !(l.acts[i] is Dropped)
}

pub proof fn lemma_brought(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, c: ConnId, l: Life, m: Life, z: Life, at: int)
    requires
        led_here(h, cfg, s, c, l, m, z, at),
    ensures
        brought(h, z, at, l.acts.len() as int, m.acts.len() as int),
        z.acts.take(l.acts.len() as int) == l.acts,
{
    reveal(led_here);
    assert(z.acts.take(l.acts.len() as int) =~= l.acts);
    assert forall|i: int| 0 <= i < l.acts.len() implies placed_by(#[trigger] z.acts[i], at) by {
        assert(z.acts[i] == l.acts[i]);
    }
    assert forall|i: int| 0 <= i < m.acts.len() implies placed_by(#[trigger] z.acts[i], at + 1) by {
        assert(z.acts[i] == m.acts[i]);
    }
    assert forall|i: int| at_read(h, z, at).len() <= i < l.acts.len() implies !is_rx(#[trigger] z.acts[i]) && !(z.acts[i] is Tick) && !(z.acts[i] is Dropped) by {
        assert(z.acts[i] == l.acts[i]);
    }
}

/// The datagram went to the connection, which was open and had room.
proof fn lemma_each(h: Seq<Ev>, cfg: SpecConfig, q: SpecQuicServer, l: Life, m: Life, z: Life, y: Life, at: int, d: Seq<u8>, from: Addr)
    requires
        datagram_answered(h, cfg, q, z, y, l.acts.len(), m.acts.len(), at, d, from),
        d == ev_data(h[at]) && from == ev_peer(h[at]),
        z.acts.take(l.acts.len() as int) == l.acts,
        opens_ready(q),
        opened_rx(l.acts, q.kp),
        l.odcid == z.odcid && l.tp == z.tp,
        q.kp matches Some(x) ==> gen_used(l.acts) <= x.gen <= gen_used(l.acts) + 1 && (x.gen == gen_used(l.acts) + 1 ==> shown_before(h, cfg, l, l.acts, at, x.gen)),
        old_held(h, cfg, l, at, q.kp),
        held_kp(gen_used(at_read(h, z, at)), l.acts, q.kp),
    ensures
        each_answered(h, cfg, z, y, at, l.acts.len() as int, m.acts.len() as int),
{
    reveal(datagram_answered);
    let a = l.acts;
    assert forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] opens_under(h, cfg, z, a, d, off, g, p, bad) && must_try(h, cfg, z, a, at, off, g, p.kind, p.pn) implies packet_answered(
        h, cfg, z, y, a, m.acts.len(), at, d, from, off, p, bad) by {
        lemma_must_tries(h, cfg, l, z, q, at, off, g, p, bad);
    }
}

/// The slot's addresses and the acts.
pub proof fn lemma_shut_out(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId, from: Addr)
    requires
        amps_told(h, s, w),
        homes(h, s, w),
        slots_on_paths(s),
        w.who.contains_key(c) && s.slots.contains_key(c),
        slot_told(h, cfg, w.ls[w.who[c]], s.slots[c].q),
        led_ok(w.ls[w.who[c]], s.slots[c].q),
        w.ls[w.who[c]].acts.len() > 0,
        w.ls[w.who[c]].acts[0] is Opened || w.ls[w.who[c]].acts[0] is Refused,
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        shut_out(s.slots[c], from),
    ensures
        !takes_from(h, w.ls[w.who[c]].acts, from),
{
    let (l, x) = (w.ls[w.who[c]], s.slots[c]);
    assert(heard_from(h, l.acts, x.q.h3s.conn, x.addrs) && no_drop(l.acts)) by {
        reveal(amps_told);
        assert(slot_amp(h, s, w, c));
        reveal(amp_told);
    }
    assert(slot_on_paths(x) && crate::slot_paths::addrs_apart(x.addrs)) by {
        reveal(slots_on_paths);
    }
    assert(home_at(h, s, w, c)) by {
        reveal(homes);
    }
    assert(l.acts[0] is Opened) by {
        reveal(told_by);
        reveal(acts_in);
        reveal(quictls::api_spec::tls_broke::clean);
        if l.acts[0] is Refused {
            crate::ends_on::lemma_refused_log(h, l.acts, x.q.log, 0);
        }
    }
    lemma_full_shut(h, l.acts, x, from);
}

// ---- the run -------------------------------------------------------------------------------------------------------------

/// The life there.
#[verifier::spinoff_prover]
pub proof fn lemma_led_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        run[k + 1].hist.len() == at + 1,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
    ensures
        led_here(h, cfg, run[k], c, led_of(run, units, k).0.ls[j], led_of(run, units, k + 1).0.ls[j], ls[j], at),
{
    hide(run_ok);
    let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_run_views(h, cfg, run, units, ls, k, j);
    assert(!over(w.ls[j]));
    lemma_as_read(h, cfg, run, units, ls, k, j);
    lemma_no_sent(run[k], run[k + 1], w, w2, j);
    lemma_none_dropped(h, cfg, run, units, k, c);
    lemma_led_views(h, cfg, run[k], run[k + 1], w, w2, ls, c, j, at);
}

/// The server forgets no path: a life with a slot gave no address up.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_none_dropped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        no_drop(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
{
    hide(server_ok_run);
    lemma_amps_upto(h, cfg, run, units, k);
    reveal(amps_told);
    assert(slot_amp(h, run[k], led_of(run, units, k).0, c));
    reveal(amp_told);
}

/// The two views of the unit.
#[verifier::spinoff_prover]
proof fn lemma_run_views(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        exists|c: ConnId| #[trigger] led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
    ensures
        ({
            let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
            &&& world_ok(run[k], w) && world_ok(run[k + 1], w2)
            &&& 0 <= j < w.ls.len() <= w2.ls.len() && j < ls.len()
            &&& life_grows(w.ls[j], w2.ls[j]) && life_grows(w2.ls[j], ls[j])
            &&& crate::outs::sends_new(run[k], run[k + 1], w, w2) && logs_same(run[k], run[k + 1])
            &&& crate::named::later(run[k + 1].hist.len() as int, w2.ls, ls)
        }),
{
    hide(server_ok_run);
    lemma_led_step(h, cfg, run, units, k);
    lemma_lives_then(h, cfg, run, units, ls, k + 1, j);
    crate::named::lemma_later(h, cfg, run, units, k + 1, units.len() as int);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_led_views(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, new: SpecServer, w: World, w2: World, ls: Seq<Life>, c: ConnId, j: int, at: int)
    requires
        world_ok(old, w),
        world_ok(new, w2),
        old.hist.is_prefix_of(h),
        at == old.hist.len(),
        new.hist.len() == at + 1,
        0 <= j < w.ls.len() <= w2.ls.len(),
        j < ls.len(),
        life_grows(w.ls[j], w2.ls[j]) && life_grows(w2.ls[j], ls[j]),
        crate::named::later(at + 1, w2.ls, ls),
        forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[i]) is Sent),
        at_read(h, ls[j], at).is_prefix_of(w.ls[j].acts),
        forall|i: int| at_read(h, ls[j], at).len() <= i < w.ls[j].acts.len() ==> !is_rx(#[trigger] w.ls[j].acts[i]) && !(w.ls[j].acts[i] is Tick),
        no_drop(w.ls[j].acts),
    ensures
        led_here(h, cfg, old, c, w.ls[j], w2.ls[j], ls[j], at),
{
    hide(at_read);
    let (l, m, z) = (w.ls[j], w2.ls[j], ls[j]);
    assert(owns(old.hist, w.owner, l, j) && owns(new.hist, w2.owner, m, j) && ticks_ok(new.hist, m) && ticks_ok(old.hist, l));
    assert forall|i: int| 0 <= i < m.acts.len() implies placed_by(#[trigger] m.acts[i], at + 1) by {}
    assert forall|i: int| l.acts.len() <= i < z.acts.len() implies ((#[trigger] z.acts[i]) matches Act::Sent { at: b, .. } ==> at < b) by {
        if i < m.acts.len() {
            assert(z.acts[i] == m.acts[i]);
        } else {
            reveal(crate::named::later);
            assert(ls[j].acts[i] == z.acts[i]);
        }
    }
    reveal(led_here);
}

/// A unit that logs nothing sent adds no act that sent something.
proof fn lemma_no_sent(old: SpecServer, new: SpecServer, w: World, w2: World, j: int)
    requires
        crate::outs::sends_new(old, new, w, w2),
        logs_same(old, new),
        0 <= j < w.ls.len() <= w2.ls.len(),
    ensures
        forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[i]) is Sent),
{
    assert forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() implies !((#[trigger] w2.ls[j].acts[i]) is Sent) by {
        if let Act::Sent { at, ps, .. } = w2.ls[j].acts[i] {
            let (c, m) = choose|c: ConnId, m: int| #[trigger] crate::outs::logged_since(old, new, c, m, at, ps) && w2.who.contains_key(c) && w2.who[c] == j;
        }
    }
}

/// What the life of slot `c` opens after the datagram's unit, it opens after a later clock read (`later.rs`).
#[verifier::spinoff_prover]
proof fn lemma_after_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> crate::heard::acts_heard(h, cfg, #[trigger] ls[j]),
        crate::fair::one_opener_a_turn(units),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        run[k + 1].hist.len() == at + 1,
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
    ensures
        opens_after_clock(ls[j], at, led_of(run, units, k + 1).0.ls[j].acts.len() as int),
        opens_here_alone(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int),
{
    hide(server_ok_run);
    lemma_run_views(h, cfg, run, units, ls, k, j);
    crate::later::lemma_opens_later(h, cfg, run, units, ls, k, j, at);
}

/// The datagram that unit `k` gave slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_given_out(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        packets_answered(run, units, h, cfg, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        at == run[k].hist.len(),
        at < h.len(),
        h[at] == (Ev::Recv { now: units[k]->Datagram_now, from: units[k]->Datagram_from, bytes: units[k]->Datagram_d }),
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        run[k + 1].hist.len() == at + 1,
        slots_sound(run[k]),
        reached(run[k], led_of(run, units, k).0, units[k]->Datagram_d, c, j),
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
        crate::fair::one_opener_a_turn(units),
    ensures
        opens_after_clock(ls[j], at, led_of(run, units, k + 1).0.ls[j].acts.len() as int),
        opens_here_alone(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int),
        ({
            let (m, e) = (led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int);
            brought(h, ls[j], at, m, e) && (over_moved(h, cfg, ls[j], whole(run, units, ls)[j], m, at) || !takes_from(h, ls[j].acts.take(m), ev_peer(h[at])) || each_answered(h, cfg, ls[j], whole(run, units, ls)[j], at, m, e))
        }),
{
    hide(server_ok_run);
    let (s, w, w2) = (run[k], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let (l, m, z, q) = (w.ls[j], w2.ls[j], ls[j], s.slots[c].q);
    let (d, from) = (units[k]->Datagram_d, units[k]->Datagram_from);
    lemma_led_here(h, cfg, run, units, ls, k, c, j, at);
    lemma_brought(h, cfg, s, c, l, m, z, at);
    assert(forall|j: int| 0 <= j < ls.len() ==> crate::heard::acts_heard(h, cfg, #[trigger] ls[j])) by {
        reveal(run_told);
    }
    lemma_after_given(h, cfg, run, units, ls, k, c, j, at);
    if !(q.h3s.conn.v_phase_spec() is Open) {
        crate::moved_over::lemma_over_moved(h, cfg, run, units, ls, k, c, j);
        return;
    }
    lemma_view_known(h, cfg, run, units, k, c);
    if shut_out(s.slots[c], from) {
        lemma_amps_upto(h, cfg, run, units, k);
        lemma_homes(h, cfg, run, units, k);
        lemma_paths_there(h, cfg, run, units, k);
        assert(!takes_from(h, l.acts, from)) by {
            reveal(view_known);
            lemma_shut_out(h, cfg, s, w, c, from);
        }
        return;
    }
    assert(gave_to(s, units[k], c));
    assert(datagram_answered(h, cfg, q, z, whole(run, units, ls)[j], l.acts.len(), m.acts.len(), at, d, from)) by {
        reveal(packets_answered);
    }
    lemma_slots_upto(h, cfg, run, units, k);
    assert(at_read(h, z, at).is_prefix_of(l.acts)) by {
        reveal(led_here);
    }
    crate::gen_held::lemma_held_here(h, cfg, run, units, k, c, z, at);
    lemma_open_out(h, cfg, s, w, c, l, m, z, whole(run, units, ls)[j], at, d, from);
}

/// It was open and had room.
proof fn lemma_open_out(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId, l: Life, m: Life, z: Life, y: Life, at: int, d: Seq<u8>, from: Addr)
    requires
        view_known(h, cfg, l, s.slots[c]),
        w.who.contains_key(c) && w.ls[w.who[c]] == l,
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        slots_led(s, w),
        slots_sound(s),
        led_here(h, cfg, s, c, l, m, z, at),
        z.acts.take(l.acts.len() as int) == l.acts,
        d == ev_data(h[at]) && from == ev_peer(h[at]),
        datagram_answered(h, cfg, s.slots[c].q, z, y, l.acts.len(), m.acts.len(), at, d, from),
        held_kp(gen_used(at_read(h, z, at)), l.acts, s.slots[c].q.kp),
    ensures
        each_answered(h, cfg, z, y, at, l.acts.len() as int, m.acts.len() as int),
{
    let q = s.slots[c].q;
    assert(l.odcid == z.odcid && l.tp == z.tp && s.hist.is_prefix_of(h) && at == s.hist.len()) by {
        reveal(led_here);
    }
    assert(q.log.len() > 0 && told_by(h, cfg.chains, l, q.log)) by {
        reveal(view_known);
        reveal(first_rx);
    }
    if q.kp is Some {
        lemma_phase_there(s, w, h, cfg, c, at);
    }
    assert(opens_ready(q)) by {
        reveal(slots_sound);
        reveal(slot_sound);
        reveal(view_known);
        lemma_opens_ready(q);
    }
    assert(opened_rx(l.acts, q.kp)) by {
        reveal(slots_led);
        reveal(crate::key_early::early_told);
    }
    lemma_each(h, cfg, q, l, m, z, y, at, d, from);
}

pub proof fn lemma_paths_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        slots_on_paths(run[k]),
{
    lemma_slots_on_paths(h, cfg, run, units, k);
}

/// What a unit that took a datagram up leaves of the history.
pub proof fn lemma_unit_took(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        at == run[k].hist.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        units[k] is Datagram,
    ensures
        slots_sound(run[k]),
        routes_held(run[k]),
        route_spec(run[k].route, units[k]->Datagram_d) is Existing ==> run[k + 1].hist.len() == at + 1,
{
    assert(unit_ok(run[k], units[k], run[k + 1]));
    assert(unit_turn(run[k], units[k]));
}

/// Each datagram, by each life.
#[verifier::spinoff_prover]
proof fn lemma_one_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        packets_answered(run, units, h, cfg, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        crate::fair::one_opener_a_turn(units),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
    ensures
        unlucky_turn(h, ls, at) || heard_out(h, cfg, ls[j], whole(run, units, ls)[j], at),
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    let (s, u) = (run[k], units[k]);
    let d = ev_data(h[at]);
    assert(s.hist.is_prefix_of(h));
    if u is Dropped {
        let r = crate::unlucky::lemma_dropped_unlucky(h, cfg, run, units, ls, k, at);
        assert(unlucky(h, ls, r));
        return;
    }
    if until_tick(ls[j], tick_of(h, at)) is Some && dcid_of(d) is Some && names(h, cfg, ls[j], at, dcid_of(d)->0) {
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        lemma_unit_took(h, cfg, run, units, k, at);
        let c = lemma_reaches(h, cfg, run, units, ls, k, j, dcid_of(d)->0);
        lemma_given_out(h, cfg, run, units, ls, k, c, j, at);
        let (m, e) = (led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int);
        assert(brought(h, ls[j], at, m, e));
    }
    reveal(heard_out);
}

/// Every one.
pub proof fn lemma_all_heard_out(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        packets_answered(run, units, h, cfg, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        crate::fair::one_opener_a_turn(units),
    ensures
        all_heard_out(h, cfg, ls, whole(run, units, ls)),
{
    hide(server_ok_run);
    hide(run_ok);
    reveal(all_heard_out);
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() implies unlucky_turn(h, ls, at) || heard_out(h, cfg, ls[j], whole(run, units, ls)[j], at) by {
        lemma_one_heard(h, cfg, run, units, ls, at, j);
    }
}

} // verus!
