//! The good run whose response is lost (docs/areas/cl-witness.md): its probe timeout expires, the server declares the packet lost in place
//! of a probe (RFC 9002 §6.2.4), the controller counts it, and the response goes again under a new number (RFC 9000 §13.3).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::{act_fine, fits, frames_fine, lemma_packet_is};
#[cfg(verus_keep_ghost)]
use crate::critic::get::asleep::lemma_stream_elicits;
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::idle::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::opens::lemma_gens;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::sends::*;
// not `master::wired`, a count
#[cfg(verus_keep_ghost)]
use crate::critic::get::sends::wired;
#[cfg(verus_keep_ghost)]
use crate::critic::get::state::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_close;
#[cfg(verus_keep_ghost)]
use h3::conn::critical;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::ctrl_preamble;
#[cfg(verus_keep_ghost)]
use h3::uni::kind_of_bytes;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::{out_packet_len, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::protect::{protect_ok, rfc_protect_g};
#[cfg(verus_keep_ghost)]
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// The clock is read again only once the response's probe timeout expired, however the round trip was measured, and what then goes is
/// the response in a packet of its own.
pub open spec fn probed(r: Run) -> bool {
    &&& r.t3 + 5 * slowest(r) + K_GRANULARITY_US + r.tp.max_ack_delay * 1000 <= r.t4
    &&& protect_ok(o_again(r)) && out_packet_len(o_again(r)) <= 1200
    &&& r.w4 == rfc_protect_g(o_again(r), late_keys(r).tx, r.upd)
}

/// What a run needs of its last clock read, by how it ends.
pub open spec fn waited(r: Run) -> bool {
    (r.idle ==> late(r)) && (lossy(r) ==> probed(r))
}

// ---------------------------------------------------------------------------------------------------------------------
// Acts that move nothing but the recovery state
// ---------------------------------------------------------------------------------------------------------------------

/// The act is of the loss recovery alone: no event, no stream, no key is its.
pub open spec fn quiet(x: Act) -> bool {
    x is Pto || x is Lost || x is Counted
}

/// The first acts of `a` are `b`, and quiet ones follow.
pub open spec fn quieted(a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& 0 < b.len() <= a.len()
    &&& a.take(b.len() as int) == b
    &&& forall|i: int| b.len() <= i < a.len() ==> quiet(#[trigger] a[i])
}

proof fn lemma_quieted_step(a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        b.len() < a.len(),
    ensures
        quieted(a.drop_last(), b),
        quiet(a.last()),
{
    assert(a.drop_last().take(b.len() as int) =~= a.take(b.len() as int));
    assert(quiet(a[a.len() - 1]));
    assert forall|i: int| b.len() <= i < a.drop_last().len() implies quiet(#[trigger] a.drop_last()[i]) by {
        assert(a.drop_last()[i] == a[i]);
    }
}

proof fn lemma_quieted_whole(a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        b.len() == a.len(),
    ensures
        a == b,
{
    assert(a.take(b.len() as int) =~= a);
}

/// What was sent, received and handed to TLS is what it was.
proof fn lemma_quiet_wire(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
    ensures
        frames_in(h, a) == frames_in(h, b),
        frames_out(h, a) == frames_out(h, b),
        pkts(h, a) == pkts(h, b),
        tls(h, cfg, l, a) == tls(h, cfg, l, b),
        time_of(h, a) == time_of(h, b),
        last_tick(a) == last_tick(b),
        first_scid(a) == first_scid(b),
    decreases a.len(),
{
    if a.len() == b.len() {
        lemma_quieted_whole(a, b);
    } else {
        lemma_quieted_step(a, b);
        lemma_quiet_wire(h, cfg, l, a.drop_last(), b);
        assert(frames_in(h, a) =~= frames_in(h, a.drop_last()));
        assert(frames_out(h, a) =~= frames_out(h, a.drop_last()));
        assert(pkts(h, a) =~= pkts(h, a.drop_last()));
        assert(a.drop_last()[0] == a[0]);
    }
}

/// So are the counts over the acts alone, and what ACKs decided.
proof fn lemma_quiet_counts(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
    ensures
        gen_got(a) == gen_got(b),
        gen_sent(a) == gen_sent(b),
        closed_by_us(h, a) == closed_by_us(h, b),
        read_ids(a) == read_ids(b),
        forall|id: u64| #[trigger] h3_read(a, id) == h3_read(b, id),
        forall|lv: Level| #[trigger] tls_fed(a, lv) == tls_fed(b, lv),
        forall|k: PacketKind, g: nat| #[trigger] sealed(a, k, g) == sealed(b, k, g),
    decreases a.len(),
{
    if a.len() == b.len() {
        lemma_quieted_whole(a, b);
    } else {
        lemma_quieted_step(a, b);
        let q = a.drop_last();
        lemma_quiet_counts(h, q, b);
        assert forall|id: u64| #[trigger] h3_read(a, id) == h3_read(b, id) by {
            assert(h3_read(q, id) == h3_read(b, id));
        }
        assert forall|lv: Level| #[trigger] tls_fed(a, lv) == tls_fed(b, lv) by {
            assert(tls_fed(q, lv) == tls_fed(b, lv));
        }
        assert forall|k: PacketKind, g: nat| #[trigger] sealed(a, k, g) == sealed(b, k, g) by {
            assert(sealed(q, k, g) == sealed(b, k, g));
        }
    }
}

proof fn lemma_quiet_fated(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, x: Pkt)
    requires
        quieted(a, b),
    ensures
        fated(h, cfg, l, a, x) == fated(h, cfg, l, b, x),
    decreases a.len(),
{
    if a.len() == b.len() {
        lemma_quieted_whole(a, b);
    } else {
        lemma_quieted_step(a, b);
        lemma_quiet_fated(h, cfg, l, a.drop_last(), b, x);
    }
}

/// The acts of `a` are those of `b`, and quiet ones.
proof fn lemma_quieted_acts(a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
    ensures
        forall|i: int| 0 <= i < b.len() ==> #[trigger] a[i] == b[i],
        forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i] && i < b.len() || quiet(a[i]),
{
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] a[i] == b[i] by {
        assert(a.take(b.len() as int)[i] == a[i]);
    }
}

proof fn lemma_quiet_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
    ensures
        forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == discarded(h, cfg, l, b, k),
        was_reset(a) == was_reset(b),
{
    lemma_quieted_acts(a, b);
    lemma_quiet_wire(h, cfg, l, a, b);
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == discarded(h, cfg, l, b, k) by {
        if discarded(h, cfg, l, b, k) && k is Initial {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(a[i] == b[i]);
        }
    }
    if was_reset(b) {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Reset;
        assert(a[i] == b[i]);
    }
}

/// Nor what HTTP/3 had read of a request when it needed no more of it.
proof fn lemma_quiet_heeded(h: Seq<Ev>, l: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        quieted(a, b),
    ensures
        heeded(h, l, a, id) == heeded(h, l, b, id),
    decreases a.len(),
{
    if a.len() == b.len() {
        lemma_quieted_whole(a, b);
    } else {
        lemma_quieted_step(a, b);
        lemma_quiet_heeded(h, l, a.drop_last(), b, id);
    }
}

proof fn lemma_quiet_critical(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        critical_ends(h, a),
    ensures
        critical_ends(h, b),
{
    lemma_quiet_wire(h, cfg, l, a, b);
    lemma_quiet_counts(h, a, b);
    if exists|id: u64| id % 4 == 2 && #[trigger] reset_early(frames_in(h, a), id) && critical(kind_of_bytes(read_bytes(h, a, id))) {
        let id = choose|id: u64| id % 4 == 2 && #[trigger] reset_early(frames_in(h, a), id) && critical(kind_of_bytes(read_bytes(h, a, id)));
        assert(h3_read(a, id) == h3_read(b, id));
        assert(reset_early(frames_in(h, b), id));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_quiet_h3_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, c: u64)
    requires
        quieted(a, b),
        app_ends(h, cfg, l, a, c),
    ensures
        app_ends(h, cfg, l, b, c),
{
    hide(rfc_h3_close);
    lemma_quiet_wire(h, cfg, l, a, b);
    lemma_quiet_counts(h, a, b);
    assert forall|id: u64| #[trigger] read_bytes(h, a, id) == read_bytes(h, b, id) by {
        assert(h3_read(a, id) == h3_read(b, id));
    }
    if c == h3::codes::H3_CLOSED_CRITICAL_STREAM && critical_ends(h, a) {
        lemma_quiet_critical(h, cfg, l, a, b);
    } else {
        assert(h3_seen(h, l, a).req =~= h3_seen(h, l, b).req);
        assert(h3_seen(h, l, a).uni =~= h3_seen(h, l, b).uni);
        assert(h3_seen(h, l, a) == h3_seen(h, l, b));
        let id = choose|id: u64| h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c) && (id % 4 == 0
            ==> request_ends(h, l, a, id));
        assert(h3_read(a, id) == h3_read(b, id));
        lemma_quiet_heeded(h, l, a, b, id);
        lemma_quiet_request(h, l, a, b, id);
        assert(rfc_h3_close(h3_seen(h, l, b), id, h3_read(b, id).1, c));
    }
}

proof fn lemma_quiet_request(h: Seq<Ev>, l: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        heeded(h, l, a, id) == heeded(h, l, b, id),
        frames_in(h, a) == frames_in(h, b),
    ensures
        request_ends(h, l, a, id) == request_ends(h, l, b, id),
{
}

proof fn lemma_quiet_act_ends(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        quieted(a, b),
        act_ends(h, cfg, a, n),
    ensures
        act_ends(h, cfg, b, n),
{
    lemma_quieted_acts(a, b);
    assert(n < b.len());
    assert(a.take(n) =~= b.take(n));
    assert(a.take(n + 1) =~= b.take(n + 1));
    assert(a[0] == b[0]);
}

/// Nor does it change what HTTP/3 has read of the client's unidirectional streams.
proof fn lemma_quiet_uni_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        uni_ends(h, l, a),
    ensures
        uni_ends(h, l, b),
{
    lemma_quiet_wire(h, cfg, l, a, b);
    lemma_quiet_counts(h, a, b);
    assert forall|id: u64| #[trigger] read_bytes(h, a, id) == read_bytes(h, b, id) by {
        assert(h3_read(a, id) == h3_read(b, id));
    }
    assert(h3_seen(h, l, a).req =~= h3_seen(h, l, b).req);
    assert(h3_seen(h, l, a).uni =~= h3_seen(h, l, b).uni);
    assert(h3_seen(h, l, a) == h3_seen(h, l, b));
    let (id, c) = choose|id: u64, c: u64| id % 4 == 2 && h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c);
    assert(h3_read(a, id) == h3_read(b, id));
    assert(rfc_h3_close(h3_seen(h, l, b), id, h3_read(b, id).1, c));
}

/// Nor of a request stream.
proof fn lemma_quiet_req_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        req_ends(h, l, a),
    ensures
        req_ends(h, l, b),
{
    lemma_quiet_wire(h, cfg, l, a, b);
    lemma_quiet_counts(h, a, b);
    assert forall|id: u64| #[trigger] read_bytes(h, a, id) == read_bytes(h, b, id) by {
        assert(h3_read(a, id) == h3_read(b, id));
    }
    assert(h3_seen(h, l, a).req =~= h3_seen(h, l, b).req);
    assert(h3_seen(h, l, a).uni =~= h3_seen(h, l, b).uni);
    assert(h3_seen(h, l, a) == h3_seen(h, l, b));
    let (id, c) = choose|id: u64, c: u64| id % 4 == 0 && h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c)
        && request_ends(h, l, a, id);
    assert(h3_read(a, id) == h3_read(b, id));
    lemma_quiet_heeded(h, l, a, b, id);
    lemma_quiet_request(h, l, a, b, id);
    assert(rfc_h3_close(h3_seen(h, l, b), id, h3_read(b, id).1, c));
}

/// Nor does one make the connection end for what the client did.
#[verifier::spinoff_prover]
proof fn lemma_quiet_must_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        must_end(h, cfg, l, a),
    ensures
        must_end(h, cfg, l, b),
{
    lemma_quieted_acts(a, b);
    lemma_quiet_wire(h, cfg, l, a, b);
    lemma_quiet_counts(h, a, b);
    if exists|n: int| #[trigger] act_ends(h, cfg, a, n) {
        let n = choose|n: int| #[trigger] act_ends(h, cfg, a, n);
        lemma_quiet_act_ends(h, cfg, a, b, n);
    }
    if uni_ends(h, l, a) {
        lemma_quiet_uni_ends(h, cfg, l, a, b);
    }
    if req_ends(h, l, a) {
        lemma_quiet_req_ends(h, cfg, l, a, b);
    }
    if critical_ends(h, a) {
        lemma_quiet_critical(h, cfg, l, a, b);
    }
}

proof fn lemma_quiet_must_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        must_close(h, cfg, l, a),
    ensures
        must_close(h, cfg, l, b),
{
    if must_end(h, cfg, l, a) {
        lemma_quiet_must_end(h, cfg, l, a, b);
    } else {
        let c = choose|c: u64| #[trigger] app_ends(h, cfg, l, a, c);
        lemma_quiet_h3_ends(h, cfg, l, a, b, c);
    }
}

proof fn lemma_quiet_unspent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        spent(h, cfg, l, a),
    ensures
        spent(h, cfg, l, b),
{
    lemma_quiet_wire(h, cfg, l, a, b);
    lemma_quiet_counts(h, a, b);
    lemma_quiet_kept(h, cfg, l, a, b);
    assert forall|k: PacketKind| #[trigger] sent_since_ack(h, a, k) == sent_since_ack(h, b, k) by {
        assert(pkts(h, a) == pkts(h, b) && frames_in(h, a) == frames_in(h, b));
    }
}

proof fn lemma_quiet_shut(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
    ensures
        closed_by_us(h, a) == closed_by_us(h, b),
        closed_by_them(h, a) == closed_by_them(h, b),
{
    lemma_quiet_wire(h, cfg, l, a, b);
    lemma_quiet_counts(h, a, b);
    lemma_quiet_kept(h, cfg, l, a, b);
}

proof fn lemma_quiet_ending(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        ending(h, cfg, l, a),
    ensures
        ending(h, cfg, l, b),
{
    if closed_by_us(h, a) is Some || closed_by_them(h, a) {
        lemma_quiet_shut(h, cfg, l, a, b);
    } else if spent(h, cfg, l, a) {
        lemma_quiet_unspent(h, cfg, l, a, b);
    } else {
        lemma_quiet_must_close(h, cfg, l, a, b);
    }
}

/// A connection that was not ending is not.
proof fn lemma_quiet_calm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        quieted(a, b),
        !ending(h, cfg, l, b),
    ensures
        !ending(h, cfg, l, a),
{
    if ending(h, cfg, l, a) {
        lemma_quiet_ending(h, cfg, l, a, b);
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// The run's last acts
// ---------------------------------------------------------------------------------------------------------------------

/// After the response's timeout, before it goes again.
pub open spec fn tail(r: Run, n: nat) -> bool {
    good_run(r) && lossy(r) && 16 <= n <= 19
}

proof fn lemma_tail(r: Run, n: nat)
    requires
        tail(r, n),
    ensures
        quieted(upto(r, n), upto(r, 16)),
        upto(r, n).len() == n,
{
    lemma_take(r, 16, n);
    assert forall|i: int| 16 <= i < n implies quiet(#[trigger] upto(r, n)[i]) by {
        assert(i == 16 || i == 17 || i == 18);
    }
}

/// What the statement knows then.
proof fn lemma_tail_state(r: Run, n: nat)
    requires
        tail(r, n),
    ensures
        ({
            let (h, l, a) = (hist(r), life(r), upto(r, n));
            &&& frames_in(h, a) == got(r, 16) && frames_out(h, a) == sent(r, 16) && pkts(h, a) == packets(r, 16)
            &&& time_of(h, a) == r.t4
        }),
{
    let (h, l, a, b) = (hist(r), life(r), upto(r, n), upto(r, 16));
    lemma_tail(r, n);
    lemma_quiet_wire(h, r.cfg, l, a, b);
    lemma_got(r, 16);
    lemma_sent(r, 16);
    lemma_packets(r, 16);
    lemma_when(r, 16);
}

/// And TLS is where it was.
proof fn lemma_tail_tls(r: Run, n: nat)
    requires
        tail(r, n),
    ensures
        tls(hist(r), r.cfg, life(r), upto(r, n)) == tls(hist(r), r.cfg, life(r), upto(r, 16)),
{
    lemma_tail(r, n);
    lemma_quiet_wire(hist(r), r.cfg, life(r), upto(r, n), upto(r, 16));
}

/// It is not ending.
proof fn lemma_tail_calm(r: Run, n: nat)
    requires
        tail(r, n),
    ensures
        ({
            let (h, l, a) = (hist(r), life(r), upto(r, n));
            !ending(h, r.cfg, l, a) && closed_by_us(h, a) is None && !closed_by_them(h, a) && !was_reset(a) && !spent(h, r.cfg, l, a)
        }),
{
    let (h, l, a, b) = (hist(r), life(r), upto(r, n), upto(r, 16));
    lemma_tail(r, n);
    lemma_calm(r, 16);
    lemma_still_open(r, 16);
    lemma_unspent(r, 16);
    lemma_quiet_calm(h, r.cfg, l, a, b);
}

pub proof fn lemma_tail_open(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        closed_by_us(hist(r), upto(r, 19)) is None,
{
    lemma_tail_calm(r, 19);
}

/// All frames the run sends.
#[verifier::spinoff_prover]
pub proof fn lemma_all_sent(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        frames_out(hist(r), life(r).acts) == sent(r, 16).push(fr(PacketKind::OneRtt, 2, r.t4, r, o_again(r).frames[0])),
{
    let q = o_again(r);
    lemma_tail_state(r, 19);
    lemma_upto(r, 19);
    lemma_event(r);
    lemma_of_one(r.t4, r.from, q);
    assert(frs(q.kind, q.pn, r.t4, r.from, q.frames) =~= Seq::empty().push(fr(q.kind, q.pn, r.t4, r, q.frames[0])));
    assert(frames_out(hist(r), upto(r, 20)) =~= sent(r, 16).push(fr(PacketKind::OneRtt, 2, r.t4, r, q.frames[0])));
}

/// The key generations of the whole run.
pub proof fn lemma_all_gens(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        gen_got(life(r).acts) == late_gen(r),
        gen_sent(life(r).acts) == late_gen(r),
{
    lemma_tail(r, 19);
    lemma_quiet_counts(hist(r), upto(r, 19), upto(r, 16));
    lemma_gens(r, 16);
    lemma_upto(r, 19);
}

/// One address, validated by the client's Handshake packet.
proof fn lemma_tail_valid(r: Run, n: nat)
    requires
        tail(r, n),
    ensures
        validated(hist(r), upto(r, n), r.from),
{
    lemma_event(r);
    assert(upto(r, n)[4] == act(r, 4));
    assert(hist(r)[7 + z(r)] == event(r, 7 + z(r)));
}

proof fn lemma_tail_unchallenged(r: Run, n: nat)
    requires
        tail(r, n),
    ensures
        forall|i: int, x: Addr, b: bool| 0 <= i < n ==> !#[trigger] challenged(hist(r), upto(r, n), i, x, b),
{
    assert forall|i: int, x: Addr, b: bool| 0 <= i < n implies !#[trigger] challenged(hist(r), upto(r, n), i, x, b) by {
        if i < 16 {
            lemma_each(i);
        }
        assert(upto(r, n)[i] == act(r, i));
        lemma_of_two(0, x, o_hello(r), o_flight(r));
        lemma_of_one(0, x, o_done(r));
        lemma_of_one(0, x, o_resp(r));
    }
}

proof fn lemma_tail_path(r: Run, n: nat)
    requires
        tail(r, n),
    ensures
        current_path(hist(r), r.cfg, life(r), upto(r, n)) == r.from,
    decreases n,
{
    if n == 16 {
        lemma_path(r, 16);
    } else {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_tail_path(r, m);
        lemma_tail_unchallenged(r, n);
        assert(quiet(act(r, m as int)));
        assert(!given_up(hist(r), r.cfg, life(r), upto(r, n), r.from));
        assert forall|i: int| 0 <= i < upto(r, n).len() implies !((#[trigger] upto(r, n)[i]) is Small) by {
            if i < 16 {
                lemma_each(i);
            }
            assert(upto(r, n)[i] == act(r, i));
        }
        crate::critic::cut_short::lemma_never_failed(hist(r), r.cfg, life(r), upto(r, n), r.from);
    }
}

/// The timeout allows two datagrams past the window.
proof fn lemma_tail_probes(r: Run, n: nat)
    requires
        tail(r, n),
        n >= 17,
    ensures
        probes(hist(r), upto(r, n)) == 2,
        n == 17 ==> unprobed(hist(r), r.cfg, life(r), upto(r, n), PacketKind::OneRtt),
    decreases n,
{
    lemma_upto(r, (n - 1) as nat);
    if n > 17 {
        lemma_tail_probes(r, (n - 1) as nat);
        assert(n == 18 || n == 19);
    }
}

/// What is acknowledged, lost and counted.
proof fn lemma_tail_marks(r: Run, n: nat)
    requires
        tail(r, n),
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(upto(r, n), k, pn) == (k is OneRtt && pn == 0),
        forall|k: PacketKind, pn: u64| #[trigger] is_lost(upto(r, n), k, pn) == (n >= 18 && k is OneRtt && pn == 1),
        !is_counted(upto(r, 18), PacketKind::OneRtt, 1),
{
    let a = upto(r, n);
    assert forall|i: int| 0 <= i < n implies ((#[trigger] a[i]) is Acked ==> i == 12) && (a[i] is Lost ==> i == 17) by {
        if i < 16 {
            lemma_each(i);
        }
        assert(a[i] == act(r, i));
    }
    assert(a[12] == act(r, 12));
    if n >= 18 {
        assert(a[17] == act(r, 17));
    }
    let b = upto(r, 18);
    assert forall|i: int| 0 <= i < 18 implies ((#[trigger] b[i]) matches Act::Counted { pn, .. } ==> pn == 0) by {
        if i < 16 {
            lemma_each(i);
        }
        assert(b[i] == act(r, i));
    }
}

/// The response's packet, which waits for an acknowledgment.
proof fn lemma_resp_found(r: Run)
    requires
        good_run(r),
    ensures
        ({
            let x = pkt_of(r.t3, r.from, o_resp(r));
            find_pkt(packets(r, 16), PacketKind::OneRtt, 1) == Some(x) && x.eliciting && x.counts && packets(r, 16)[3] == x
        }),
{
    lemma_stream_elicits(o_resp(r).frames);
    assert(packets(r, 16).last() == pkt_of(r.t3, r.from, o_resp(r)));
}

// ---------------------------------------------------------------------------------------------------------------------
// The timeout, the loss, the count
// ---------------------------------------------------------------------------------------------------------------------

/// No timeout was counted since the client's last ACK.
pub proof fn lemma_first_pto(r: Run)
    requires
        good_run(r),
    ensures
        pto_count(hist(r), r.cfg, life(r), upto(r, 16)) == 0,
{
    let h = hist(r);
    lemma_upto(r, 12);
    lemma_upto(r, 13);
    lemma_upto(r, 14);
    lemma_upto(r, 15);
    assert(pto_count(h, r.cfg, life(r), upto(r, 13)) == 0);
    assert(pto_count(h, r.cfg, life(r), upto(r, 14)) == 0);
    assert(pto_count(h, r.cfg, life(r), upto(r, 15)) == 0);
}

proof fn lemma_due(r: Run)
    requires
        good_run(r),
        r.t3 + 5 * slowest(r) + K_GRANULARITY_US + r.tp.max_ack_delay * 1000 <= r.t4,
    ensures
        pto_at(hist(r), r.cfg, life(r), upto(r, 16), PacketKind::OneRtt) matches Some(t) && t <= r.t4,
{
    let (h, l, a) = (hist(r), life(r), upto(r, 16));
    crate::critic::get::probe::lemma_good_pto(r);
    crate::critic::get::probe::lemma_resp_out(r);
    lemma_first_pto(r);
    lemma_path(r, 16);
    lemma_rtt_low(r, 16);
    lemma_limits_theirs(r, 16);
    vstd::arithmetic::power2::lemma2_to64();
    let mad = their_mad(tls(h, r.cfg, l, a).1);
    lemma_base_low(rtt(h, r.cfg, l, a, r.from), mad, slowest(r));
    let b = rtt_base(rtt(h, r.cfg, l, a, r.from), mad, PacketKind::OneRtt);
    assert(pow2(0) == 1);
    assert(b * 1 == b);
}

proof fn lemma_pto_act(r: Run)
    requires
        good_run(r),
        lossy(r),
        probed(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 16), act(r, 16)),
{
    lemma_due(r);
    crate::critic::get::probe::lemma_good_pto(r);
    reveal(act_fine);
}

/// The packet just opened decided nothing of the response.
proof fn lemma_resp_undecided(r: Run, n: nat)
    requires
        tail(r, n),
    ensures
        fated(hist(r), r.cfg, life(r), upto(r, n), pkt_of(r.t3, r.from, o_resp(r))) is None,
{
    let (h, l) = (hist(r), life(r));
    let x = pkt_of(r.t3, r.from, o_resp(r));
    lemma_tail(r, n);
    lemma_quiet_fated(h, r.cfg, l, upto(r, n), upto(r, 16), x);
    crate::critic::get::settles::lemma_settled(r, 16);
    lemma_resp_found(r);
    lemma_tail_state(r, 16);
    lemma_tail_marks(r, 16);
    assert(pkts(h, upto(r, 16))[3] == x);
}

proof fn lemma_lost_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, x: Pkt)
    requires
        a.len() > 0 && !(a.last() is Gone),
        find_pkt(pkts(h, a), k, pn) == Some(x),
        x.counts && x.eliciting && outstanding(h, cfg, l, a, x),
        fated(h, cfg, l, a, x) is None,
        unprobed(h, cfg, l, a, PacketKind::OneRtt) && !discarded(h, cfg, l, a, PacketKind::OneRtt),
    ensures
        act_fine(h, cfg, l, a, Act::Lost { k, pn }),
{
    reveal(act_fine);
}

proof fn lemma_loss_act(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 17), act(r, 17)),
{
    lemma_tail_state(r, 17);
    lemma_tail_marks(r, 17);
    lemma_tail_probes(r, 17);
    lemma_resp_undecided(r, 17);
    lemma_resp_found(r);
    lemma_upto(r, 16);
    lemma_lost_step(hist(r), r.cfg, life(r), upto(r, 17), PacketKind::OneRtt, 1, pkt_of(r.t3, r.from, o_resp(r)));
}

proof fn lemma_count_act(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 18), act(r, 18)),
{
    lemma_tail_state(r, 18);
    lemma_tail_marks(r, 18);
    lemma_resp_found(r);
    lemma_upto(r, 17);
    crate::critic::get::settles::lemma_counted_step(
        hist(r),
        r.cfg,
        life(r),
        upto(r, 18),
        PacketKind::OneRtt,
        1,
        pkt_of(r.t3, r.from, o_resp(r)),
    );
}

// ---------------------------------------------------------------------------------------------------------------------
// The response again
// ---------------------------------------------------------------------------------------------------------------------

/// None of the frames sent resets a stream or retires an ID, and stream 0's are of packet 1.
#[verifier::spinoff_prover]
proof fn lemma_sent_are(r: Run)
    ensures
        forall|i: int| 0 <= i < sent(r, 16).len() ==> sent_is(#[trigger] sent(r, 16)[i]),
{
    let s = sent(r, 16);
    assert forall|i: int| 0 <= i < s.len() implies sent_is(#[trigger] s[i]) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
    }
}

spec fn sent_is(x: Fr) -> bool {
    &&& !(x.f is ResetStream) && !(x.f is RetireConnectionId)
    &&& x.f matches SpecFrame::Stream { stream_id, .. } ==> x.k is OneRtt && (stream_id == 0 ==> x.pn == 1)
}

/// None of the client's gives an ID.
proof fn lemma_got_are(r: Run)
    requires
        roomy_run(r),
    ensures
        forall|i: int| 0 <= i < got(r, 16).len() ==> !((#[trigger] got(r, 16)[i]).f is NewConnectionId),
{
    let g = got(r, 16);
    assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f is NewConnectionId) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
}

/// Where only packet 1 had anything of stream 0 and is not acknowledged, the stream is not through.
proof fn lemma_none_reached(h: Seq<Ev>, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i < frames_out(h, a).len() ==> sent_is(#[trigger] frames_out(h, a)[i]),
        !is_acked(a, PacketKind::OneRtt, 1),
    ensures
        !all_through(h, a, 0),
        !reset_by(frames_out(h, a), 0),
{
    assert(!byte_reached(h, a, 0, 0));
}

/// The client acknowledged nothing of the response, so its stream is not through.
proof fn lemma_not_there(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        !all_through(hist(r), upto(r, 19), 0),
        !reset_by(sent(r, 16), 0),
{
    lemma_tail_state(r, 19);
    lemma_tail_marks(r, 19);
    lemma_sent_are(r);
    lemma_none_reached(hist(r), upto(r, 19));
}

/// Sent again, it takes no more of the client's credit.
proof fn lemma_no_more(r: Run, x: Fr)
    requires
        x.f == o_again(r).frames[0],
    ensures
        high_all(sent(r, 16).push(x)) == ctrl_preamble().len() + r.resp.len(),
{
    let s = sent(r, 16);
    let y = s[7];
    assert(y.f == o_resp(r).frames[1]);
    lemma_highs(r, y);
    assert(sent(r, 14).take(7).push(y) =~= s);
    assert(s.push(x).drop_last() =~= s);
    assert(s.last() == y);
    assert(end_on(y.f, 0) == r.resp.len() && end_on(x.f, 0) == r.resp.len());
    assert(high(s, 0) >= r.resp.len());
    assert(high(s.push(x), 0) == high(s, 0));
}

proof fn lemma_tail_said(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        said(hist(r), r.cfg, life(r), upto(r, 19), 0),
{
    let (h, a, b) = (hist(r), upto(r, 19), upto(r, 16));
    lemma_tail(r, 19);
    lemma_quiet_wire(h, r.cfg, life(r), a, b);
    lemma_quiet_counts(h, a, b);
    lemma_read(r, 16);
    assert(h3_read(a, 0) == h3_read(b, 0));
    assert(read_bytes(h, a, 0) == r.req);
    assert(a[11] == act(r, 11));
    reveal(said);
    reveal(http_good);
}

#[verifier::spinoff_prover]
proof fn lemma_again_frame(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        frames_fine(hist(r), r.cfg, life(r), upto(r, 19), r.t4, r.from, just(o_again(r)), 0),
{
    let (h, l, a, q) = (hist(r), life(r), upto(r, 19), o_again(r));
    let s = crate::critic::get::sends::sent_before(h, a, r.t4, r.from, just(q), 0, 0);
    let all = ctrl_preamble().len() + r.resp.len();
    lemma_tail_state(r, 19);
    assert(s == sent(r, 16)) by {
        reveal(crate::critic::get::sends::sent_before);
        assert(just(q).take(0) =~= Seq::<SpecOutPacket>::empty());
        assert(frames_of(r.t4, r.from, just(q).take(0)) =~= Seq::<Fr>::empty());
        assert(frs(q.kind, q.pn, r.t4, r.from, q.frames.take(0)) =~= Seq::<Fr>::empty());
        assert(s =~= sent(r, 16));
    }
    lemma_not_there(r);
    lemma_no_more(r, Fr { k: PacketKind::OneRtt, pn: 2, now: 0, peer: arbitrary(), f: q.frames[0] });
    lemma_tail_tls(r, 19);
    lemma_limits_theirs(r, 16);
    lemma_roomy_for(r.tp, frames_in(h, a), 0, r.resp.len(), all);
    lemma_tail_said(r);
    lemma_reply_frame(h, r.cfg, l, a, s, 2, r.from, r.resp, all);
    lemma_few_frames(h, r.cfg, l, a, r.t4, r.from, just(q), 0);
}

/// The client's empty connection ID is still the one to send to.
proof fn lemma_tail_id(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        cid_for(hist(r), upto(r, 19), Seq::empty(), r.from),
{
    let a = upto(r, 19);
    lemma_tail_state(r, 19);
    assert(a[0] == act(r, 0));
    assert(first_scid(a) =~= Seq::<u8>::empty());
    lemma_sent_are(r);
    lemma_untold(sent(r, 16), SpecFrame::RetireConnectionId(0));
    lemma_got_are(r);
    assert(!we_retired(hist(r), a, 0));
}

/// Its number is new, and four bytes show it.
#[verifier::spinoff_prover]
proof fn lemma_again_numbered(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        quic::pn::pn_len_ok(2, top_named(frames_in(hist(r), upto(r, 19)), PacketKind::OneRtt), 4),
        forall|i: int| 0 <= i < pkts(hist(r), upto(r, 19)).len() && (#[trigger] pkts(hist(r), upto(r, 19))[i]).k is OneRtt ==> pkts(
            hist(r),
            upto(r, 19),
        )[i].pn < 2,
{
    lemma_tail_state(r, 19);
    lemma_top(r, 13);
    assert(got(r, 13) == got(r, 16));
    vstd::arithmetic::power2::lemma2_to64();
}

/// Its keys are the last used, and far from their limit.
proof fn lemma_again_gen(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        gen_ok(hist(r), r.cfg, life(r), upto(r, 19), o_again(r), late_gen(r)),
        sealed(upto(r, 19), PacketKind::OneRtt, late_gen(r)) < quic::api_spec::p4d::conf_limit(),
{
    let (h, a, b) = (hist(r), upto(r, 19), upto(r, 16));
    lemma_tail(r, 19);
    lemma_quiet_counts(h, a, b);
    lemma_gens(r, 16);
    lemma_unspent(r, 16);
    assert(sealed(a, PacketKind::OneRtt, late_gen(r)) == sealed(b, PacketKind::OneRtt, late_gen(r)));
}

/// The keys go by what TLS said.
proof fn lemma_same_key(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind, g: nat)
    requires
        tls(h, cfg, l, a) == tls(h, cfg, l, b),
    ensures
        keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, l, b, k, g),
{
}

#[verifier::spinoff_prover]
proof fn lemma_old_key(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        tx_of(hist(r), r.cfg, life(r), upto(r, 16), PacketKind::OneRtt, late_gen(r), late_keys(r).tx),
{
    lemma_keys(r, 16);
}

proof fn lemma_again_key(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        tx_of(hist(r), r.cfg, life(r), upto(r, 19), PacketKind::OneRtt, late_gen(r), late_keys(r).tx),
{
    lemma_tail_tls(r, 19);
    lemma_same_key(hist(r), r.cfg, life(r), upto(r, 19), upto(r, 16), PacketKind::OneRtt, late_gen(r));
    lemma_old_key(r);
}

#[verifier::spinoff_prover]
proof fn lemma_again_packet(r: Run)
    requires
        good_run(r),
        lossy(r),
        probed(r),
    ensures
        pkt_fine(hist(r), r.cfg, life(r), upto(r, 19), r.t4, r.from, just(o_again(r)), Seq::empty().push(late_gen(r)), 0),
{
    lemma_again_frame(r);
    lemma_tail_id(r);
    lemma_again_numbered(r);
    lemma_again_gen(r);
    lemma_again_key(r);
    lemma_one_packet_is(hist(r), r.cfg, life(r), upto(r, 19), r.t4, r.from, o_again(r), late_gen(r));
}

/// `lemma_packet_is` of a 1-RTT packet alone in its datagram, for a client that has no connection ID.
proof fn lemma_one_packet_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, q: SpecOutPacket, g: nat)
    requires
        protect_ok(q),
        q.kind is OneRtt && q.dcid == Seq::<u8>::empty(),
        quic::pn::pn_len_ok(q.pn, top_named(frames_in(h, a), PacketKind::OneRtt), q.pn_len as nat),
        forall|i: int| 0 <= i < q.frames.len() ==> !((#[trigger] q.frames[i]) is RetireConnectionId),
        keys_of(h, cfg, l, a, PacketKind::OneRtt, g) is Some && !discarded(h, cfg, l, a, PacketKind::OneRtt),
        gen_ok(h, cfg, l, a, q, g),
        sealed(a, PacketKind::OneRtt, g) < quic::api_spec::p4d::conf_limit(),
        forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k is OneRtt ==> pkts(h, a)[i].pn < q.pn,
        cid_for(h, a, Seq::empty(), to),
        frames_fine(h, cfg, l, a, now, to, just(q), 0),
    ensures
        pkt_fine(h, cfg, l, a, now, to, just(q), Seq::empty().push(g), 0),
{
    let gens = Seq::empty().push(g);
    assert(just(q)[0] == q && gens[0] == g);
    lemma_packet_is(h, cfg, l, a, now, to, just(q), gens, 0);
    reveal(pkt_fine);
}

proof fn lemma_again_wired(r: Run)
    requires
        good_run(r),
        lossy(r),
        probed(r),
    ensures
        wired(hist(r), r.cfg, life(r), upto(r, 19), just(o_again(r)), Seq::empty().push(late_gen(r)), r.w4),
        r.w4.len() <= 1200,
{
    let (h, l, a, x) = (hist(r), life(r), upto(r, 19), late_keys(r).tx);
    let e = Seq::<SpecOutPacket>::empty();
    let g = Seq::<nat>::empty();
    lemma_again_key(r);
    lemma_wire_none(h, r.cfg, l, a);
    lemma_wire_step(h, r.cfg, l, a, e, g, Seq::empty(), o_again(r), late_gen(r), x);
    assert(r.w4 == shut(o_again(r), x, r.upd)) by {
        reveal(shut);
    }
    lemma_none_first(r.w4);
    lemma_len_g(o_again(r), x, r.upd);
}

/// The path to the client is the one in use, and a timeout lets a probe go on it past the window.
#[verifier::opaque]
pub open spec fn probe_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    &&& exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == to)
    &&& current_path(h, cfg, l, a) == to && validated(h, a, to) && probes(h, a) > 0
    &&& at_home(h, a, to)
}

/// `sent_allowed` of a probe: a datagram of 1-RTT packets that a timeout lets past the window, on the client's validated path.
#[verifier::spinoff_prover]
proof fn lemma_probe_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        0 <= at < h.len() && h[at] is Sent && ev_now(h[at]) == time_of(h, a),
        ps.len() > 0 && gens.len() == ps.len(),
        wired(h, cfg, l, a, ps, gens, ev_data(h[at])),
        ev_data(h[at]).len() <= 1200,
        forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is Initial),
        their_tp(tls(h, cfg, l, a).1).max_udp_payload_size >= 1200,
        forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at),
        fits(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens),
        forall|j: int| 0 <= j < ps.len() ==> fresh_fine(h, cfg, l, at, #[trigger] ps[j]),
        pathless(ps),
        probe_open(h, cfg, l, a, ev_peer(h[at])),
        can_probe(ps),
        !ending(h, cfg, l, a),
        !was_reset(a),
        small_kept(h, cfg, l, a, ev_peer(h[at]), ps, ev_data(h[at]).len()),
    ensures
        sendable(h, cfg, l, a, at, ps, gens),
{
    reveal(fits);
    reveal(wired);
    reveal(fresh_fine);
    reveal(probe_open);
    reveal(sendable);
}

proof fn lemma_again_open(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        probe_open(hist(r), r.cfg, life(r), upto(r, 19), r.from),
{
    lemma_event(r);
    lemma_tail_valid(r, 19);
    lemma_tail_path(r, 19);
    lemma_tail_probes(r, 19);
    assert(upto(r, 19)[0] == act(r, 0));
    assert(ev_peer(hist(r)[3 + z(r)]) == r.from);
    reveal(probe_open);
}

#[verifier::spinoff_prover]
proof fn lemma_again_fits(r: Run)
    requires
        good_run(r),
        lossy(r),
        probed(r),
    ensures
        fits(hist(r), r.cfg, life(r), upto(r, 19), r.t4, r.from, just(o_again(r)), Seq::empty().push(late_gen(r))),
        fresh_fine(hist(r), r.cfg, life(r), 15 + z(r), o_again(r)),
{
    lemma_again_packet(r);
    lemma_fits(hist(r), r.cfg, life(r), upto(r, 19), r.t4, r.from, just(o_again(r)), Seq::empty().push(late_gen(r)));
    reveal(fresh_fine);
}

/// The client still allows a datagram of 1200 bytes.
proof fn lemma_tail_limit(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        their_tp(tls(hist(r), r.cfg, life(r), upto(r, 19)).1) == r.tp,
{
    lemma_tail_tls(r, 19);
    lemma_limits_theirs(r, 16);
}

proof fn lemma_tail_past(r: Run)
    requires
        lossy(r),
    ensures
        forall|i: int| 0 <= i < 19 ==> before(#[trigger] upto(r, 19)[i], 15 + z(r)),
{
    assert forall|i: int| 0 <= i < 19 implies before(#[trigger] upto(r, 19)[i], 15 + z(r)) by {
        if i < 16 {
            lemma_each(i);
        }
        assert(upto(r, 19)[i] == act(r, i));
    }
}

/// Nothing the client's ACKs decided is left to do.
proof fn lemma_tail_settled(r: Run)
    requires
        good_run(r),
        lossy(r),
    ensures
        settled(hist(r), r.cfg, life(r), upto(r, 19)),
{
    let (h, l, a, b) = (hist(r), life(r), upto(r, 19), upto(r, 16));
    lemma_tail(r, 19);
    lemma_tail_state(r, 19);
    lemma_tail_state(r, 16);
    lemma_tail_marks(r, 19);
    lemma_tail_marks(r, 16);
    lemma_quiet_kept(h, r.cfg, l, a, b);
    crate::critic::get::settles::lemma_settled(r, 16);
    assert forall|i: int| 0 <= i < pkts(h, a).len() && #[trigger] pkts(h, a)[i].counts && outstanding(h, r.cfg, l, a, pkts(h, a)[i]) implies fated(
        h,
        r.cfg,
        l,
        a,
        pkts(h, a)[i],
    ) is None by {
        let x = pkts(h, b)[i];
        lemma_quiet_fated(h, r.cfg, l, a, b, x);
        assert(discarded(h, r.cfg, l, a, x.k) == discarded(h, r.cfg, l, b, x.k));
        assert(outstanding(h, r.cfg, l, b, x));
    }
}

proof fn lemma_sent_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() > 0 && !(a.last() is Gone),
        settled(h, cfg, l, a),
        sendable(h, cfg, l, a, at, ps, gens),
    ensures
        act_fine(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    assert(sent_allowed(h, cfg, l, a, at, ps, gens)) by {
        reveal(sendable);
    }
    crate::critic::get::sends::lemma_allowed_act(h, cfg, l, a, at, ps, gens);
}

/// The same of one packet.
#[verifier::spinoff_prover]
proof fn lemma_probe_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, q: SpecOutPacket, g: nat, now: u64, to: Addr, w: Seq<u8>)
    requires
        0 <= at < h.len() && h[at] == (Ev::Sent { now, to, bytes: w, ok: true }) && now == time_of(h, a),
        wired(h, cfg, l, a, just(q), Seq::empty().push(g), w),
        w.len() <= 1200,
        q.kind is OneRtt && eliciting(q.frames) && pathless(just(q)),
        their_tp(tls(h, cfg, l, a).1).max_udp_payload_size >= 1200,
        forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at),
        fits(h, cfg, l, a, now, to, just(q), Seq::empty().push(g)),
        fresh_fine(h, cfg, l, at, q),
        probe_open(h, cfg, l, a, to),
        !ending(h, cfg, l, a),
        !was_reset(a),
        small_kept(h, cfg, l, a, to, just(q), w.len()),
    ensures
        sendable(h, cfg, l, a, at, just(q), Seq::empty().push(g)),
{
    let ps = just(q);
    assert(ps.len() == 1 && ps[0] == q);
    assert(eliciting(ps[0].frames));
    lemma_probe_from(h, cfg, l, a, at, ps, Seq::empty().push(g));
}

/// The datagram goes at the last clock read, and asks for an acknowledgment.
proof fn lemma_again_event(r: Run)
    requires
        lossy(r),
        !r.short,
    ensures
        0 <= 15 + z(r) < hist(r).len(),
        hist(r)[15 + z(r)] == (Ev::Sent { now: r.t4, to: r.from, bytes: r.w4, ok: true }),
        o_again(r).kind is OneRtt && eliciting(o_again(r).frames) && pathless(just(o_again(r))),
{
    lemma_event(r);
    lemma_asks(o_again(r).frames, 0);
}

proof fn lemma_again_no_small(r: Run, ps: Seq<SpecOutPacket>, len: nat)
    requires
        good_run(r),
        lossy(r),
    ensures
        small_kept(hist(r), r.cfg, life(r), upto(r, 19), r.from, ps, len),
{
    lemma_tail_unchallenged(r, 19);
    assert forall|i: int| 0 <= i < upto(r, 19).len() implies !((#[trigger] upto(r, 19)[i]) is Small) by {
        if i < 16 {
            lemma_each(i);
        }
        assert(upto(r, 19)[i] == act(r, i));
    }
    crate::critic::get::sends::lemma_never_small(hist(r), r.cfg, life(r), upto(r, 19), r.from, ps, len);
}

proof fn lemma_again_may(r: Run)
    requires
        good_run(r),
        lossy(r),
        probed(r),
    ensures
        sendable(hist(r), r.cfg, life(r), upto(r, 19), 15 + z(r), just(o_again(r)), Seq::empty().push(late_gen(r))),
{
    let (h, l, a) = (hist(r), life(r), upto(r, 19));
    lemma_again_event(r);
    lemma_tail_state(r, 19);
    lemma_tail_calm(r, 19);
    lemma_tail_limit(r);
    lemma_tail_past(r);
    lemma_again_fits(r);
    lemma_again_wired(r);
    lemma_again_open(r);
    lemma_again_no_small(r, just(o_again(r)), r.w4.len());
    lemma_probe_one(h, r.cfg, l, a, 15 + z(r), o_again(r), late_gen(r), r.t4, r.from, r.w4);
}

proof fn lemma_again_act(r: Run)
    requires
        good_run(r),
        lossy(r),
        probed(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 19), act(r, 19)),
{
    lemma_again_may(r);
    lemma_tail_settled(r);
    lemma_upto(r, 18);
    lemma_sent_step(hist(r), r.cfg, life(r), upto(r, 19), 15 + z(r), just(o_again(r)), Seq::empty().push(late_gen(r)));
}

/// The acts from the timeout on.
pub proof fn lemma_lost_act(r: Run, i: nat)
    requires
        16 <= i < 20,
        good_run(r),
        lossy(r),
        probed(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, i), act(r, i as int)),
{
    if i == 16 {
        lemma_pto_act(r);
    } else if i == 17 {
        lemma_loss_act(r);
    } else if i == 18 {
        lemma_count_act(r);
    } else {
        lemma_again_act(r);
    }
}

} // verus!
