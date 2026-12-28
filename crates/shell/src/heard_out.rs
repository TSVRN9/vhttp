//! `master::received_ok` over the lives, of the history alone: each packet of each datagram `h[at]` that names a life and opens under its keys is an
//! act of that life, or the acts and the datagram show why not (`excused.rs`), or the turn's draw was unlucky, or the life takes nothing in from then
//! on. No word of the server's state: which unit took the datagram up, and which connection it went to, are found in the proof (`excused_run.rs` has the
//! same of a unit and its slot).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, no_drop, slot_amp};
use crate::birthplace::*;
use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::excused_run::*;
use crate::gens::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::key_early::{all_rx_came, came_in, early_told, opened_rx};
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::progress::*;
use crate::master::*;
use crate::met_run::*;
use crate::old_keys::*;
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
use crate::why_run::{all_led, first_rx, led_ok, lemma_led_known};
use crate::wrote::*;
use quic::aead::SpecKeyPair;
use quic::api::recovery::K_GRANULARITY_US;
use quic::api_spec::opened::packet_at;
use quic::api_spec::p4d::*;
use quic::datagram::SpecPlain;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_link::rx_ready;
use quictls::api_spec::qs_opens::*;
use quictls::api_spec::qs_taken::{began, began_at, came_as, came_at};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gen::gen_keys;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::updates::{kp_rx, kp_sum};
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

/// Some 1-RTT packet of the client's was opened.
pub open spec fn app_opened(a: Seq<Act>) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is OneRtt)
}

/// The packet at `off` of `d` opens, or is in error, under the 1-RTT keys of generation `g` that life `l` has after `a`, its number read against `lg`.
pub open spec fn shows_gen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, g: nat, off: nat, lg: Option<u64>) -> bool {
    packet_at(d, off) && keys_of(h, cfg, l, a, PacketKind::OneRtt, g) is Some && (unprotected(h, cfg, l, a, d, off, PacketKind::OneRtt, g, lg) matches Ok((p, _)) ==> p is Some)
}

/// The client showed the generation `g` before `h[at]`: a packet under it came (RFC 9001 §6.2), whether or not it was taken.
pub open spec fn shown_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat) -> bool {
    exists|i: int, off: nat, lg: Option<u64>| 0 <= i < at && h[i] is Recv && #[trigger] shows_gen(h, cfg, l, a, ev_data(h[i]), g, off, lg)
}

/// The number of the packet at `off` of `d`, read against `lg`, under the 1-RTT keys of generation `g`.
pub open spec fn number_under(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, g: nat, off: nat, lg: Option<u64>) -> u64 {
    kp_pn(d.skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, l, a, PacketKind::OneRtt, g)->0.rx.hp, lg)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint SHOULD
//# retain old keys for some time after unprotecting a packet sent using
//# the new keys.
//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# A recovered packet number that is lower than any
//# packet number from the current key phase uses the previous packet
//# protection keys;
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# PTO = smoothed_rtt + max(4*rttvar, kGranularity) + max_ack_delay
/// The least that the probe timeout for 1-RTT packets can be, whatever the round trip: the timer's granularity and the client's max_ack_delay.
pub open spec fn least_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> u64 {
    quic::recovery::sat_add(K_GRANULARITY_US, their_mad(tls(h, cfg, l, a).1))
}

/// The keys of generation `g` are still due for the packet `pn` of `h[at]`, whatever showed the next: it is numbered below each packet that did
/// before `h[at]`, and came less than three times `least_wait` after each.
pub open spec fn still_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, pn: u64) -> bool {
    forall|i: int, off: nat, lg: Option<u64>| 0 <= i < at && h[i] is Recv && #[trigger] shows_gen(h, cfg, l, a, ev_data(h[i]), g + 1, off, lg)
        ==> pn < number_under(h, cfg, l, a, ev_data(h[i]), g + 1, off, lg) && ev_now(h[at]) < pto3_after(ev_now(h[i]), least_wait(h, cfg, l, a))
}

/// It is some time.
#[verifier::spinoff_prover]
pub proof fn lemma_least_some(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        least_wait(h, cfg, l, a) >= 1_000,
{
    hide(tls);
    hide(their_mad);
    hide(their_tp);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.
/// A generation that a server has to try on the packet at `off` of `h[at]`, by the acts `a` before it (RFC 9001 §6.1 to §6.5): the packet has its Key
/// Phase bit, and it is the last one used, no packet of the next having come; or the next one, if a client may have sent the packet `pn` under it
/// (`master::may_update`); or, once a 1-RTT packet of the client's was opened (`app_opened`), the last one used, or the one before it if no packet
/// came under the next after the last used, while it is due (`still_due`): until a packet under the generation after it came, and a while on. That
/// while is three times the least that the client's max_ack_delay lets the probe timeout be, not yet three times the connection's own, which its
/// round trips make longer: docs/carryovers.tsv, e4-gen-tried.
#[verifier::opaque]
pub open spec fn must_try(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, k: PacketKind, pn: u64) -> bool {
    k is OneRtt ==> {
        &&& kp_bit(ev_data(h[at]).skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, l, a, k, g)->0.rx.hp) == (g % 2 == 1)
        &&& {
            ||| g == gen_used(a) && !shown_before(h, cfg, l, a, at, g + 1)
            ||| g == gen_used(a) + 1 && may_update(a, gen_used(a), pn)
            ||| app_opened(a) && still_due(h, cfg, l, a, at, g, pn) && (g == gen_used(a) || g + 1 == gen_used(a) && !shown_before(h, cfg, l, a, at,
                gen_used(a) + 1))
        }
    }
}

/// Each packet of `h[at]` is answered (`packet_answered`), the acts of the datagram being `m`..`e`.
pub open spec fn each_answered(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, e: int) -> bool {
    let a = l.acts.take(m);
    forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] opens_under(h, cfg, l, a, ev_data(h[at]), off, g, p, bad) && must_try(h, cfg, l, a, at, off, g, p.kind, p.pn)
        ==> packet_answered(h, cfg, l, a, e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, bad)
}

/// Life `l` heard out the datagram `h[at]`: if that names it and it takes datagrams from there (`takes_from`), each packet is answered, unless the
/// life was over (`was_over`).
#[verifier::opaque]
pub open spec fn heard_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int) -> bool {
    until_tick(l, tick_of(h, at)) is Some && (dcid_of(ev_data(h[at])) matches Some(x) && names(h, cfg, l, at, x)) ==> exists|m: int, e: int| #[trigger]
        brought(h, l, at, m, e) && (was_over(h, cfg, l, m, at) || !takes_from(h, l.acts.take(m), ev_peer(h[at])) || each_answered(h, cfg, l, at, m, e))
}

/// Every datagram of the history, by every life there.
#[verifier::opaque]
pub open spec fn all_heard_out(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() ==> unlucky_turn(h, ls, at) || heard_out(h, cfg, ls[j], at)
}

// ---- the generation ------------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
proof fn lemma_key_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, g: nat, key: SpecKeyPair)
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
pub proof fn lemma_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, d: Seq<u8>, g: nat) -> (r: (nat, Option<u64>))
    requires
        told_by(h, cfg.chains, l, log),
        log.len() > 0,
        began(log, d, g),
    ensures
        shows_gen(h, cfg, l, l.acts, d, g, r.0, r.1),
{
    reveal(began);
    let (off, seen, key) = choose|off: nat, seen: nat, key: SpecKeyPair| #[trigger] began_at(log, d, g, off, seen, key);
    let lg = largest_got(log.take(seen as int), PacketKind::OneRtt);
    lemma_key_acts(h, cfg, l, log, g, key);
    lemma_shows(h, cfg, l, l.acts, log, d, g, off, seen, key);
    (off, lg)
}

/// The number a 1-RTT packet was read with is the one its header protection gives.
proof fn lemma_number_read(d: Seq<u8>, off: nat, key: SpecKeyPair, lg: Option<u64>, pn: u64)
    requires
        quictls::api_spec::qs_taken::numbered(quic::api_spec::opened::unprotected_at(d, off, PacketKind::OneRtt, key, lg), pn),
        !(quic::api_spec::opened::unprotected_at(d, off, PacketKind::OneRtt, key, lg) matches Ok((Some(p), _)) && !(p.kind is OneRtt)),
        !(quic::api_spec::opened::unprotected_at(d, off, PacketKind::OneRtt, key, lg) matches Err((_, p)) && !(p.kind is OneRtt)),
    ensures
        pn == kp_pn(d.skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, key.rx.hp, lg),
{
    let ks = Seq::new(3, |i: int| if i == quic::conn::space_idx(PacketKind::OneRtt) { Some(key) } else { None });
    let p = match quic::api_spec::opened::unprotected_at(d, off, PacketKind::OneRtt, key, lg) {
        Ok((x, _)) => x->0,
        Err((_, x)) => x,
    };
    lemma_read_number(d.skip(off as int), ks, Seq::new(3, |i: int| lg), p);
}

/// Of the keys of one kind alone, a packet opens or is refused only as one of that kind.
proof fn lemma_kind_read(d: Seq<u8>, off: nat, key: SpecKeyPair, lg: Option<u64>)
    ensures
        quic::api_spec::opened::unprotected_at(d, off, PacketKind::OneRtt, key, lg) matches Ok((Some(p), _)) ==> p.kind is OneRtt,
        quic::api_spec::opened::unprotected_at(d, off, PacketKind::OneRtt, key, lg) matches Err((_, p)) ==> p.kind is OneRtt,
{
    hide(quic::protect::rfc_open);
}

#[verifier::spinoff_prover]
proof fn lemma_number_of(log: Seq<TlsCall>, d: Seq<u8>, off: nat, seen: nat, key: SpecKeyPair, pn: u64)
    requires
        quictls::api_spec::qs_taken::numbered(removed(log, d, off, seen, PacketKind::OneRtt, key), pn),
    ensures
        pn == kp_pn(d.skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, key.rx.hp, largest_got(log.take(seen as int), PacketKind::OneRtt)),
{
    hide(quic::api_spec::opened::unprotected_at);
    hide(kp_pn);
    let lg = largest_got(log.take(seen as int), PacketKind::OneRtt);
    lemma_kind_read(d, off, key, lg);
    lemma_number_read(d, off, key, lg, pn);
}

/// A number that the key phase opened under the keys of generation `g` came in a datagram that shows `g`.
#[verifier::spinoff_prover]
proof fn lemma_came_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, d: Seq<u8>, g: nat, pn: u64) -> (r: (nat, Option<u64>))
    requires
        told_by(h, cfg.chains, l, log),
        log.len() > 0,
        came_as(log, d, g, pn),
    ensures
        shows_gen(h, cfg, l, l.acts, d, g, r.0, r.1),
        number_under(h, cfg, l, l.acts, d, g, r.0, r.1) == pn,
{
    hide(keys_of);
    hide(removed);
    hide(kp_pn);
    let (off, seen, key) = lemma_came_opened(log, d, g, pn);
    let lg = largest_got(log.take(seen as int), PacketKind::OneRtt);
    lemma_key_acts(h, cfg, l, log, g, key);
    lemma_shows(h, cfg, l, l.acts, log, d, g, off, seen, key);
    lemma_number_of(log, d, off, seen, key, pn);
    (off, lg)
}

/// What `came_as` says, as `lemma_shows` asks for it.
proof fn lemma_came_opened(log: Seq<TlsCall>, d: Seq<u8>, g: nat, pn: u64) -> (r: (nat, nat, SpecKeyPair))
    requires
        came_as(log, d, g, pn),
    ensures
        packet_at(d, r.0),
        key_is(log, PacketKind::OneRtt, g, r.2),
        removed(log, d, r.0, r.1, PacketKind::OneRtt, r.2) matches Ok((p, _)) ==> p is Some,
        quictls::api_spec::qs_taken::numbered(removed(log, d, r.0, r.1, PacketKind::OneRtt, r.2), pn),
{
    hide(gen_keys);
    reveal(came_as);
    let (off, seen, key) = choose|off: nat, seen: nat, key: SpecKeyPair| #[trigger] came_at(log, d, g, pn, off, seen, key);
    assert(came_at(log, d, g, pn, off, seen, key));
    (off, seen, key)
}

/// A datagram before `h[at]` showed the generation `g` in a packet numbered `f`.
pub open spec fn low_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, f: u64) -> bool {
    exists|i: int, off: nat, lg: Option<u64>| 0 <= i < at && h[i] is Recv && #[trigger] shows_gen(h, cfg, l, a, ev_data(h[i]), g, off, lg)
        && number_under(h, cfg, l, a, ev_data(h[i]), g, off, lg) == f
}

/// One before `h[at]` showed the generation `g`, and three times `least_wait` after it are over at `t`.
pub open spec fn long_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, t: u64) -> bool {
    exists|i: int, off: nat, lg: Option<u64>| 0 <= i < at && h[i] is Recv && #[trigger] shows_gen(h, cfg, l, a, ev_data(h[i]), g, off, lg)
        && t >= pto3_after(ev_now(h[i]), least_wait(h, cfg, l, a))
}

/// What the key phase `x` has of the keys before its own, told by the datagrams before `h[at]`: they are gone only if one that showed `x`'s generation
/// came three times `least_wait` before `h[at]` or earlier; and the lowest number under `x`'s own is one that such a datagram showed.
pub open spec fn olds_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, x: SpecKeyPhase) -> bool {
    x.gen > 0 ==> {
        &&& x.prev_rx is None ==> x.first_rx is Some && long_shown(h, cfg, l, a, at, x.gen, ev_now(h[at]))
        &&& x.first_rx matches Some(f) ==> low_shown(h, cfg, l, a, at, x.gen, f)
    }
}

/// The least probe timeout by the connection's log is that by the acts of its life.
proof fn lemma_least_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
    ensures
        least_wait(h, cfg, l, l.acts) == quictls::api_spec::qs_kp::least_pto(q.log),
{
    hide(tls);
    crate::ran::lemma_tls_at(h, cfg, l, q);
    reveal(crate::ran::tls_at);
    crate::home_log::lemma_tp_same(q.log);
}

/// The first packet under `x`'s keys was shown.
#[verifier::spinoff_prover]
proof fn lemma_low_shown(hist: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, x: SpecKeyPhase, f: u64)
    requires
        hist.is_prefix_of(h),
        told_by(h, cfg.chains, l, log),
        log.len() > 0,
        came_in(hist, log, x.gen, f),
    ensures
        low_shown(h, cfg, l, l.acts, hist.len() as int, x.gen, f),
{
    hide(shows_gen);
    hide(number_under);
    let i = choose|i: int| 0 <= i < hist.len() && (#[trigger] hist[i]) is Recv && came_as(log, ev_data(hist[i]), x.gen, f);
    assert(h[i] == hist[i]);
    let r = lemma_came_shown(h, cfg, l, log, ev_data(h[i]), x.gen, f);
    assert(shows_gen(h, cfg, l, l.acts, ev_data(h[i]), x.gen, r.0, r.1));
}

/// The one that set the time of the keys before was shown.
#[verifier::spinoff_prover]
proof fn lemma_time_shown(hist: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>, x: SpecKeyPhase, w: u64, i: int, t: u64)
    requires
        w == least_wait(h, cfg, l, l.acts),
        t >= x.prev_until,
        hist.is_prefix_of(h),
        told_by(h, cfg.chains, l, log),
        log.len() > 0,
        timed_from(hist, log, x, w, i),
    ensures
        long_shown(h, cfg, l, l.acts, hist.len() as int, x.gen, t),
{
    hide(shows_gen);
    hide(pto3_after);
    hide(least_wait);
    assert(h[i] == hist[i]);
    let pn = choose|pn: u64| #[trigger] came_as(log, ev_data(hist[i]), x.gen, pn);
    let r = lemma_came_shown(h, cfg, l, log, ev_data(h[i]), x.gen, pn);
    assert(shows_gen(h, cfg, l, l.acts, ev_data(h[i]), x.gen, r.0, r.1));
}

/// What `slot_olds` says of a key phase past the first, in parts.
#[verifier::spinoff_prover]
proof fn lemma_olds_parts(hist: Seq<Ev>, q: SpecQuicServer, t: u64) -> (i: int)
    requires
        slot_olds(hist, q, t),
        q.kp is Some && q.kp->0.gen > 0,
    ensures
        q.kp->0.prev_rx is None ==> q.kp->0.first_rx is Some && t >= q.kp->0.prev_until,
        q.kp->0.first_rx matches Some(f) ==> q.kp->0.rx.contains((f, q.kp->0.gen)) && timed_from(hist, q.log, q.kp->0,
            quictls::api_spec::qs_kp::least_pto(q.log), i),
{
    hide(quictls::api_spec::qs_kp::least_pto);
    hide(quictls::api_spec::qs_kp::params_known);
    hide(timed_from);
    reveal(slot_olds);
    choose|i: int| #[trigger] timed_from(hist, q.log, q.kp->0, quictls::api_spec::qs_kp::least_pto(q.log), i)
}

/// So of an open connection, at the time of `h[at]` (`old_keys::olds_told`).
#[verifier::spinoff_prover]
proof fn lemma_olds_shown(hist: Seq<Ev>, q: SpecQuicServer, h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int)
    requires
        slot_olds(hist, q, ev_now(h[at])),
        hist.is_prefix_of(h),
        at == hist.len(),
        told_by(h, cfg.chains, l, q.log),
        least_wait(h, cfg, l, l.acts) == quictls::api_spec::qs_kp::least_pto(q.log),
        q.log.len() > 0,
        q.kp is Some,
        all_rx_came(hist, q.log, kp_rx(q.kp)),
    ensures
        olds_shown(h, cfg, l, l.acts, at, q.kp->0),
{
    hide(low_shown);
    hide(long_shown);
    hide(timed_from);
    hide(came_in);
    hide(least_wait);
    hide(quictls::api_spec::qs_kp::least_pto);
    let x = q.kp->0;
    if x.gen > 0 {
        let i = lemma_olds_parts(hist, q, ev_now(h[at]));
        if let Some(f) = x.first_rx {
            assert(kp_rx(q.kp).contains((f, x.gen)));
            lemma_low_shown(hist, h, cfg, l, q.log, x, f);
        }
        if x.prev_rx is None {
            lemma_time_shown(hist, h, cfg, l, q.log, x, quictls::api_spec::qs_kp::least_pto(q.log), i, ev_now(h[at]));
        }
    }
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
{
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    reveal(slots_led);
    assert(gens_told(s.hist, l.acts, q));
    reveal(gens_told);
    let x = q.kp->0;
    if x.gen == gen_used(l.acts) + 1 {
        let i = choose|i: int| 0 <= i < s.hist.len() && (#[trigger] s.hist[i]) is Recv && began(q.log, ev_data(s.hist[i]), x.gen);
        assert(h[i] == s.hist[i]);
        let r = lemma_shown(h, cfg, l, q.log, ev_data(h[i]), x.gen);
        assert(shows_gen(h, cfg, l, l.acts, ev_data(h[i]), x.gen, r.0, r.1));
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
        app_opened(l.acts) ==> (q.kp matches Some(x) ==> olds_shown(h, cfg, l, l.acts, at, x)),
        opens_under(h, cfg, z, l.acts, ev_data(h[at]), off, g, p, bad),
        must_try(h, cfg, z, l.acts, at, off, g, p.kind, p.pn),
    ensures
        tries_it_here(h, cfg, q, z, l.acts, ev_data(h[at]), off, g, p.kind),
{
    hide(keys_of);
    hide(kp_bit);
    hide(kp_pn);
    hide(shown_before);
    hide(still_due);
    hide(olds_shown);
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
            if x.gen == gen_used(l.acts) + 1 {
                lemma_shown_life(h, cfg, l, z, l.acts, at, x.gen);
            }
            if g == x.gen + 1 {
                lemma_next_tried(l.acts, x, p.pn);
            } else if g + 1 == x.gen {
                lemma_olds_tried(h, cfg, l, z, l.acts, at, x, p.pn);
            }
        }
    }
}

/// Keys that are due are held, and the number selects them.
#[verifier::spinoff_prover]
proof fn lemma_olds_tried(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, a: Seq<Act>, at: int, x: SpecKeyPhase, pn: u64)
    requires
        l.odcid == z.odcid && l.tp == z.tp,
        x.gen > 0,
        olds_shown(h, cfg, l, a, at, x),
        still_due(h, cfg, z, a, at, (x.gen - 1) as nat, pn),
    ensures
        gen_tried(x, (x.gen - 1) as nat, pn),
{
    hide(keys_of);
    hide(kp_pn);
    hide(least_wait);
    let g = (x.gen - 1) as nat;
    assert(g + 1 == x.gen);
    if x.prev_rx is None {
        let (i, off, lg) = choose|i: int, off: nat, lg: Option<u64>| 0 <= i < at && h[i] is Recv && #[trigger] shows_gen(h, cfg,
            l, a, ev_data(h[i]), x.gen, off, lg) && ev_now(h[at]) >= pto3_after(ev_now(h[i]), least_wait(h, cfg, l, a));
        lemma_shows_life(h, cfg, l, z, a, ev_data(h[i]), g + 1, off, lg);
    }
    if let Some(f) = x.first_rx {
        let (i, off, lg) = choose|i: int, off: nat, lg: Option<u64>| 0 <= i < at && h[i] is Recv && #[trigger] shows_gen(h, cfg,
            l, a, ev_data(h[i]), x.gen, off, lg) && number_under(h, cfg, l, a, ev_data(h[i]), x.gen, off, lg) == f;
        lemma_shows_life(h, cfg, l, z, a, ev_data(h[i]), g + 1, off, lg);
    }
}

/// `shows_gen` and `number_under` read of a life its ID and its transport parameters.
#[verifier::spinoff_prover]
proof fn lemma_shows_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, a: Seq<Act>, d: Seq<u8>, g: nat, off: nat, lg: Option<u64>)
    requires
        l.odcid == z.odcid && l.tp == z.tp,
        shows_gen(h, cfg, l, a, d, g, off, lg),
    ensures
        shows_gen(h, cfg, z, a, d, g, off, lg),
        number_under(h, cfg, z, a, d, g, off, lg) == number_under(h, cfg, l, a, d, g, off, lg),
        least_wait(h, cfg, z, a) == least_wait(h, cfg, l, a),
{
    hide(keys_of);
    hide(tls);
    crate::sealed::lemma_tls_life(h, cfg, l, z, a);
    crate::sealed::lemma_keys_life(h, cfg, l, z, a);
    let k = PacketKind::OneRtt;
    let x = quic::conn::space_idx(k);
    assert(keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, z, a, k, g));
    assert(Seq::new(3, |i: int| if i == x { keys_of(h, cfg, l, a, k, g) } else { None }) =~= Seq::new(3, |i: int| if i == x { keys_of(h, cfg, z, a, k, g) } else { None }));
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
    let (i, off, lg) = choose|i: int, off: nat, lg: Option<u64>| 0 <= i < at && h[i] is Recv && #[trigger] shows_gen(h, cfg, l, a, ev_data(h[i]), g, off, lg);
    lemma_shows_life(h, cfg, l, z, a, ev_data(h[i]), g, off, lg);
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
proof fn lemma_each(h: Seq<Ev>, cfg: SpecConfig, q: SpecQuicServer, l: Life, m: Life, z: Life, at: int, d: Seq<u8>, from: Addr)
    requires
        datagram_answered(h, cfg, q, z, l.acts.len(), m.acts.len(), at, d, from),
        d == ev_data(h[at]) && from == ev_peer(h[at]),
        z.acts.take(l.acts.len() as int) == l.acts,
        opens_ready(q),
        opened_rx(l.acts, q.kp),
        l.odcid == z.odcid && l.tp == z.tp,
        q.kp matches Some(x) ==> gen_used(l.acts) <= x.gen <= gen_used(l.acts) + 1 && (x.gen == gen_used(l.acts) + 1 ==> shown_before(h, cfg, l, l.acts, at, x.gen)),
        app_opened(l.acts) ==> (q.kp matches Some(x) ==> olds_shown(h, cfg, l, l.acts, at, x)),
    ensures
        each_answered(h, cfg, z, at, l.acts.len() as int, m.acts.len() as int),
{
    reveal(datagram_answered);
    let a = l.acts;
    assert forall|off: nat, g: nat, p: SpecPlain, bad: bool| #[trigger] opens_under(h, cfg, z, a, d, off, g, p, bad) && must_try(h, cfg, z, a, at, off, g, p.kind, p.pn) implies packet_answered(
        h, cfg, z, a, m.acts.len(), at, d, from, off, p, bad) by {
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
proof fn lemma_none_dropped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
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
    ensures
        ({
            let (m, e) = (led_of(run, units, k).0.ls[j].acts.len() as int, led_of(run, units, k + 1).0.ls[j].acts.len() as int);
            brought(h, ls[j], at, m, e) && (was_over(h, cfg, ls[j], m, at) || !takes_from(h, ls[j].acts.take(m), ev_peer(h[at])) || each_answered(h, cfg, ls[j], at, m, e))
        }),
{
    hide(server_ok_run);
    let (s, w, w2) = (run[k], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    let (l, m, z, q) = (w.ls[j], w2.ls[j], ls[j], s.slots[c].q);
    let (d, from) = (units[k]->Datagram_d, units[k]->Datagram_from);
    lemma_led_here(h, cfg, run, units, ls, k, c, j, at);
    lemma_brought(h, cfg, s, c, l, m, z, at);
    if !(q.h3s.conn.v_phase_spec() is Open) {
        crate::over_why::lemma_was_over(h, cfg, run, units, ls, k, c, j);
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
    assert(datagram_answered(h, cfg, q, z, l.acts.len(), m.acts.len(), at, d, from)) by {
        reveal(packets_answered);
    }
    lemma_slots_upto(h, cfg, run, units, k);
    lemma_olds_upto(h, cfg, run, units, k);
    assert(unit_turn(s, units[k]));
    lemma_open_out(h, cfg, s, w, c, l, m, z, at, d, from);
}

/// It was open and had room.
proof fn lemma_open_out(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId, l: Life, m: Life, z: Life, at: int, d: Seq<u8>, from: Addr)
    requires
        view_known(h, cfg, l, s.slots[c]),
        w.who.contains_key(c) && w.ls[w.who[c]] == l,
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        slots_led(s, w),
        olds_told(s),
        ev_now(h[at]) == s.last_now,
        slots_sound(s),
        led_here(h, cfg, s, c, l, m, z, at),
        z.acts.take(l.acts.len() as int) == l.acts,
        d == ev_data(h[at]) && from == ev_peer(h[at]),
        datagram_answered(h, cfg, s.slots[c].q, z, l.acts.len(), m.acts.len(), at, d, from),
    ensures
        each_answered(h, cfg, z, at, l.acts.len() as int, m.acts.len() as int),
{
    let q = s.slots[c].q;
    assert(l.odcid == z.odcid && l.tp == z.tp && s.hist.is_prefix_of(h) && at == s.hist.len()) by {
        reveal(led_here);
    }
    assert(q.log.len() > 0 && slot_told(h, cfg, l, q)) by {
        reveal(view_known);
        reveal(first_rx);
    }
    if q.kp is Some {
        lemma_least_same(h, cfg, l, q);
        lemma_phase_there(s, w, h, cfg, c, at);
        assert(all_rx_came(s.hist, q.log, kp_rx(q.kp))) by {
            reveal(slots_led);
            reveal(early_told);
        }
        assert(slot_olds(s.hist, q, s.last_now)) by {
            reveal(olds_told);
        }
        lemma_olds_shown(s.hist, q, h, cfg, l, at);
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
    lemma_each(h, cfg, q, l, m, z, at, d, from);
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
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
    ensures
        unlucky_turn(h, ls, at) || heard_out(h, cfg, ls[j], at),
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
    ensures
        all_heard_out(h, cfg, ls),
{
    hide(server_ok_run);
    hide(run_ok);
    reveal(all_heard_out);
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() implies unlucky_turn(h, ls, at) || heard_out(h, cfg, ls[j], at) by {
        lemma_one_heard(h, cfg, run, units, ls, at, j);
    }
}

} // verus!
