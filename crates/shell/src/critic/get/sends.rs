//! The server's three datagrams of the good run may be sent: the flight, HANDSHAKE_DONE with the SETTINGS, and the response.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::{act_fine, fits, frames_fine, lemma_no_token, lemma_packet_is};
#[cfg(verus_keep_ghost)]
use crate::critic::get::bytes::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::opens::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::state::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames, nonincreasing};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::BURST;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, Token};
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::{out_packet_len, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use quic::frame::{spec_frame_type, SpecFrame};
#[cfg(verus_keep_ghost)]
use quic::payload::{ack_eliciting, PacketKind};
#[cfg(verus_keep_ghost)]
use quic::protect::{protect_ok, rfc_protect_g};
#[cfg(verus_keep_ghost)]
use quic::tp::{rfc_transport_params, SpecTp};
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;

verus! {

/// Our packets can be protected and fit their datagrams.
#[verifier::opaque]
pub open spec fn shapes_good(r: Run) -> bool {
    &&& protect_ok(o_hello(r)) && protect_ok(o_flight(r)) && protect_ok(o_done(r)) && protect_ok(o_resp(r))
    &&& out_packet_len(o_hello(r)) + out_packet_len(o_flight(r)) == 1200
    &&& out_packet_len(o_done(r)) <= 1200 && out_packet_len(o_resp(r)) <= 1200
}

/// The bytes sent are their protection.
#[verifier::opaque]
pub open spec fn sends_good(r: Run) -> bool {
    &&& r.w1 == rfc_protect_g(o_hello(r), rfc_initial_keys(r.p.dcid).tx, false) + rfc_protect_g(o_flight(r), r.hk.tx, false)
    &&& r.w2 == rfc_protect_g(o_done(r), r.ak.tx, false)
    &&& r.w3 == rfc_protect_g(o_resp(r), late_keys(r).tx, r.upd)
}

// ---------------------------------------------------------------------------------------------------------------------
// The clauses of `sent_allowed`
// ---------------------------------------------------------------------------------------------------------------------

#[verifier::opaque]
pub open spec fn wired(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>, w: Seq<u8>) -> bool {
    w == wire(h, cfg, l, a, ps, gens)
}

#[verifier::opaque]
pub open spec fn sendable(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    sent_allowed(h, cfg, l, a, at, ps, gens)
}

#[verifier::opaque]
pub open spec fn pkt_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int) -> bool {
    packet_allowed(h, cfg, l, a, now, to, ps, gens, j)
}

#[verifier::opaque]
pub open spec fn fresh_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, p: SpecOutPacket) -> bool {
    fresh_ok(h, cfg, l, at, p)
}

/// The frames hold no path data and are no PING.
pub open spec fn pathless(ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> !(ps[i].frames[j] is PathChallenge) && !(ps[i].frames[j] is PathResponse) && !(ps[i].frames[j]
            is Ping)
}

/// So no probe need be due.
pub proof fn lemma_pathless_due(a: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        pathless(ps),
    ensures
        pings_due(a, ps),
{
    assert forall|j: int| 0 <= j < ps.len() && only_pings((#[trigger] ps[j]).frames) implies probe_due(a, ps[j].kind) by {
        let i = choose|i: int| 0 <= i < ps[j].frames.len() && ack_eliciting(quic::frame::spec_frame_type(#[trigger] ps[j].frames[i]));
        assert(ps[j].frames[i] is Ping);
    }
}

/// The path to the client has room for a whole datagram.
#[verifier::opaque]
pub open spec fn path_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, to: Addr) -> bool {
    &&& exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == to)
    &&& current_path(h, cfg, l, a) == to
    &&& validated(h, a, to) || bytes_to(h, a, to) == 0 && bytes_from(h, cfg, l, at as nat, to) >= 1200 && bytes_for(h, l, at as nat, to) >= 1200
    &&& flight_bytes(h, cfg, l, a, to) + 1200 <= cc(h, a, to).cwnd
    &&& burst(h, cfg, l, a) + 1200 <= BURST
    &&& losses_counted(h, cfg, l, a)
    &&& at_home(h, a, to)
}

/// Where nothing was declared lost, no loss is kept from the controller.
proof fn lemma_none_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Lost),
    ensures
        losses_counted(h, cfg, l, a),
{
    assert forall|to: Addr, i: int, j: int| #[trigger] persistent_seen(h, cfg, l, a, to, i, j) implies persisted(h, a, to, i, j) by {
        let n = choose|n: int| 0 < n <= a.len() && #[trigger] persistent_judged(h, cfg, l, a.take(n), to, i, j);
        let b = a.take(n);
        let x = pkts(h, b)[i];
        assert(is_lost(b, x.k, x.pn));
        let m = choose|m: int| 0 <= m < b.len() && ((#[trigger] b[m]) matches Act::Lost { k, pn } && k == x.k && pn == x.pn);
        assert(a[m] is Lost);
    }
}

/// The bytes in flight of a datagram of one packet, or two.
pub proof fn lemma_ps_flight(p: SpecOutPacket, q: SpecOutPacket)
    ensures
        ps_flight(just(p)) <= out_packet_len(p),
        ps_flight(two(p, q)) <= out_packet_len(p) + out_packet_len(q),
{
    let e = Seq::<SpecOutPacket>::empty();
    assert(just(p).drop_last() =~= e && just(p).last() == p);
    assert(two(p, q).drop_last() =~= just(p) && two(p, q).last() == q);
    assert(ps_flight(e) == 0);
    assert(ps_flight(just(p)) <= out_packet_len(p));
}

/// What `sent_allowed` asks of the path, for a datagram of at most 1200 bytes.
proof fn lemma_path_lets(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>)
    requires
        0 <= at < h.len(),
        ev_data(h[at]).len() <= 1200,
        ps_flight(ps) <= 1200,
        path_open(h, cfg, l, a, at, ev_peer(h[at])),
    ensures
        exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == ev_peer(h[at])),
        current_path(h, cfg, l, a) == ev_peer(h[at]),
        at_home(h, a, ev_peer(h[at])),
        amp_ok(h, cfg, l, a, at),
        losses_counted(h, cfg, l, a),
        flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ps_flight(ps) <= cc(h, a, ev_peer(h[at])).cwnd,
        burst(h, cfg, l, a) + ps_flight(ps) <= BURST,
{
    reveal(path_open);
}

/// What it asks of the packets one by one, and of their bytes.
proof fn lemma_packets_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        wired(h, cfg, l, a, ps, gens, ev_data(h[at])),
        fits(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens),
        forall|j: int| 0 <= j < ps.len() ==> fresh_fine(h, cfg, l, at, #[trigger] ps[j]),
    ensures
        ev_data(h[at]) == wire(h, cfg, l, a, ps, gens),
        forall|j: int| 0 <= j < ps.len() ==> packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, #[trigger] gens_at(gens, j), j),
        forall|j: int| 0 <= j < ps.len() ==> fresh_ok(h, cfg, l, at, #[trigger] ps[j]),
{
    reveal(fits);
    reveal(wired);
    reveal(fresh_fine);
}

/// What it asks of the size.
proof fn lemma_sizes_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>)
    requires
        ev_data(h[at]).len() <= 1200,
        ps.len() > 0,
        ps[0].kind is Initial ==> ev_data(h[at]).len() == 1200,
        forall|i: int| 0 < i < ps.len() ==> !((#[trigger] ps[i]).kind is Initial),
        their_tp(tls(h, cfg, l, a).1).max_udp_payload_size >= 1200,
        pathless(ps),
    ensures
        ev_data(h[at]).len() <= quic::datagram::MAX_DATAGRAM && ev_data(h[at]).len() <= their_tp(tls(h, cfg, l, a).1).max_udp_payload_size,
        (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames)) ==> ev_data(h[at]).len()
            >= MIN_INITIAL_DATAGRAM,
        !(exists|i: int, j: int| #![trigger ps[i].frames[j]]
            0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse)),
{
}

/// A connection that is not ending was closed by neither side and has not used up its keys.
proof fn lemma_nothing_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !ending(h, cfg, l, a),
    ensures
        closed_by_us(h, a) is None,
        !closed_by_them(h, a),
        !spent(h, cfg, l, a),
{
}

/// `sent_allowed` of a datagram on the validated or still small path of a connection that is not ending.
#[verifier::spinoff_prover]
proof fn lemma_sent_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        0 <= at < h.len() && h[at] is Sent && ev_now(h[at]) == time_of(h, a),
        ps.len() > 0 && gens.len() == ps.len(),
        wired(h, cfg, l, a, ps, gens, ev_data(h[at])),
        ev_data(h[at]).len() <= 1200,
        ps_flight(ps) <= 1200,
        ps[0].kind is Initial ==> ev_data(h[at]).len() == 1200,
        forall|i: int| 0 < i < ps.len() ==> !((#[trigger] ps[i]).kind is Initial),
        their_tp(tls(h, cfg, l, a).1).max_udp_payload_size >= 1200,
        forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at),
        fits(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens),
        forall|j: int| 0 <= j < ps.len() ==> fresh_fine(h, cfg, l, at, #[trigger] ps[j]),
        pathless(ps),
        path_open(h, cfg, l, a, at, ev_peer(h[at])),
        exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames),
        !ending(h, cfg, l, a),
        !was_reset(a),
    ensures
        sendable(h, cfg, l, a, at, ps, gens),
{
    lemma_pathless_due(a, ps);
    lemma_packets_let(h, cfg, l, a, at, ps, gens);
    lemma_path_lets(h, cfg, l, a, at, ps);
    lemma_nothing_over(h, cfg, l, a);
    lemma_sizes_let(h, cfg, l, a, at, ps);
    reveal(sendable);
}

/// How much is in flight at most.
proof fn lemma_flight_le(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, to: Addr)
    requires
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).size <= 1200,
    ensures
        sum_flight(h, cfg, l, a, xs, to) <= 1200 * xs.len(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(xs.last() == xs[xs.len() - 1]);
        assert forall|i: int| 0 <= i < xs.drop_last().len() implies (#[trigger] xs.drop_last()[i]).size <= 1200 by {
            assert(xs.drop_last()[i] == xs[i]);
        }
        lemma_flight_le(h, cfg, l, a, xs.drop_last(), to);
    }
}

/// The acts after which something is sent.
pub open spec fn sending(n: nat) -> bool {
    n == 2 || n == 6 || n == 13
}

/// The key generation of what is sent then.
pub open spec fn gen_out(r: Run, n: nat) -> nat {
    if n == 13 {
        late_gen(r)
    } else {
        0
    }
}

/// The event of what is sent then.
pub open spec fn out_at(r: Run, n: nat) -> int {
    if n == 13 {
        12 + z(r)
    } else {
        n as int + 2 + z(r)
    }
}

proof fn lemma_no_burst(r: Run, n: nat)
    requires
        sending(n),
    ensures
        burst(hist(r), r.cfg, life(r), upto(r, n)) == 0,
{
    let m = (n - 1) as nat;
    let k = (n - 2) as nat;
    lemma_upto(r, m);
    lemma_upto(r, k);
    if n == 13 {
        lemma_upto(r, 9);
        lemma_upto(r, 8);
        lemma_upto(r, 10);
        assert(burst(hist(r), r.cfg, life(r), upto(r, 9)) == 0);
        assert(burst(hist(r), r.cfg, life(r), upto(r, 10)) == 0);
        assert(burst(hist(r), r.cfg, life(r), upto(r, k)) == 0);
    }
    assert(burst(hist(r), r.cfg, life(r), upto(r, m)) == 0);
}

/// The window has room.
proof fn lemma_room(r: Run, n: nat)
    requires
        sending(n),
        roomy_run(r),
        !r.short,
        shapes_good(r),
    ensures
        flight_bytes(hist(r), r.cfg, life(r), upto(r, n), r.from) + 1200 <= cc(hist(r), upto(r, n), r.from).cwnd,
{
    reveal(shapes_good);
    lemma_window(r, n);
    lemma_packets(r, n);
    let xs = packets(r, n);
    assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i]).size <= 1200 by {
        assert(i == 0 || i == 1 || i == 2);
    }
    lemma_flight_le(hist(r), r.cfg, life(r), upto(r, n), xs, r.from);
}

/// Before the address is validated, 1200 bytes came and none went.
proof fn lemma_first_room(r: Run)
    requires
        good_run(r),
        bytes_good(r),
    ensures
        bytes_to(hist(r), upto(r, 2), r.from) == 0,
        bytes_from(hist(r), r.cfg, life(r), (4 + z(r)) as nat, r.from) >= 1200,
        bytes_for(hist(r), life(r), (4 + z(r)) as nat, r.from) >= 1200,
{
    reveal(bytes_good);
    lemma_event(r);
    lemma_upto(r, 1);
    lemma_upto(r, 0);
    reveal_with_fuel(bytes_to, 3);
    assert(life(r).acts[0] == act(r, 0));
    assert(born(life(r)) == 3 + z(r));
}

// ---------------------------------------------------------------------------------------------------------------------
// The packets
// ---------------------------------------------------------------------------------------------------------------------

/// What the parameters TLS sends say.
proof fn lemma_params_say(r: Run)
    requires
        good_run(r),
    ensures
        rfc_transport_params(life(r).tp, false) == Ok::<SpecTp, u64>(our_tp(r)),
{
    reveal(tp_of);
    reveal(ours_wf);
    quic::tp::theorem_server_tp_roundtrip(our_tp(r));
}

/// The token of the connection's first datagram: the Retry's, or none of ours.
#[verifier::spinoff_prover]
proof fn lemma_token_told(r: Run)
    requires
        good_run(r),
        bytes_good(r),
    ensures
        r.asked matches Some(x) ==> token_in(hist(r), r.cfg, 3 + z(r)) == Token::Valid(crate::critic::retried::first_id(x.d)),
        r.asked is None ==> !(token_in(hist(r), r.cfg, 3 + z(r)) is Valid),
{
    reveal(bytes_good);
    reveal(led);
    lemma_event(r);
    if let Some(x) = r.asked {
        crate::critic::retried::lemma_token_back(hist(r), r.cfg, 3 + z(r), x.t, r.from, x.d);
    } else if initial_of(r.d1) is Some {
        let tok = initial_of(r.d1)->Some_0.2;
        assert(tok.len() == 0);
        lemma_no_token(r.cfg.retry_key, tok, r.from.b@, r.t1);
    }
}

/// The transport parameters TLS sends are this connection's.
pub proof fn lemma_params(r: Run)
    requires
        good_run(r),
        bytes_good(r),
    ensures
        tp_ok(hist(r), r.cfg, life(r), our_cid(r)),
        rfc_transport_params(life(r).tp, false) == Ok::<SpecTp, u64>(our_tp(r)),
{
    reveal(tp_of);
    reveal(ours_wf);
    quic::tp::theorem_server_tp_roundtrip(our_tp(r));
    assert(life(r).acts[0] == act(r, 0));
    lemma_token_told(r);
}

proof fn lemma_to_client(r: Run, n: nat)
    requires
        sending(n),
        roomy_run(r),
        !r.short,
    ensures
        cid_for(hist(r), upto(r, n), Seq::empty(), r.from),
{
    lemma_got(r, n);
    lemma_sent(r, n);
    let s = sent(r, n);
    assert(upto(r, n)[0] == act(r, 0));
    assert(first_scid(upto(r, n)) =~= Seq::<u8>::empty());
    lemma_untold(s, SpecFrame::RetireConnectionId(0));
    assert(!we_retired(hist(r), upto(r, n), 0));
}

pub proof fn lemma_untold(s: Seq<Fr>, f: SpecFrame)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).f != f,
    ensures
        times_in(s, f) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        assert forall|i: int| 0 <= i < s.drop_last().len() implies (#[trigger] s.drop_last()[i]).f != f by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_untold(s.drop_last(), f);
    }
}

/// The kinds and numbers of what is sent after act `n`.
pub open spec fn numbered(n: nat, q: SpecOutPacket) -> bool {
    &&& n == 2 ==> (q.kind is Initial || q.kind is Handshake) && q.pn == 0
    &&& n == 6 ==> q.kind is OneRtt && q.pn == 0
    &&& n == 13 ==> q.kind is OneRtt && q.pn == 1
}

proof fn lemma_keyed(r: Run, n: nat, q: SpecOutPacket)
    requires
        sending(n),
        good_run(r),
        numbered(n, q),
    ensures
        keys_of(hist(r), r.cfg, life(r), upto(r, n), q.kind, gen_out(r, n)) is Some,
        !discarded(hist(r), r.cfg, life(r), upto(r, n), q.kind),
{
    lemma_keys(r, n);
    lemma_discarded(r, n);
}

proof fn lemma_newer(r: Run, n: nat, q: SpecOutPacket)
    requires
        sending(n),
        numbered(n, q),
    ensures
        forall|i: int| 0 <= i < pkts(hist(r), upto(r, n)).len() && (#[trigger] pkts(hist(r), upto(r, n))[i]).k == q.kind ==> pkts(
            hist(r),
            upto(r, n),
        )[i].pn < q.pn,
        none_of(pkts(hist(r), upto(r, n)), q.kind) ==> q.pn == 0,
        gen_ok(hist(r), r.cfg, life(r), upto(r, n), q, gen_out(r, n)),
        sealed(upto(r, n), q.kind, gen_out(r, n)) < quic::api_spec::p4d::conf_limit(),
{
    lemma_packets(r, n);
    lemma_gens(r, n);
    lemma_unspent(r, n);
}

/// The largest number an ACK named, after one more frame.
proof fn lemma_top_push(s: Seq<Fr>, f: Fr, k: PacketKind)
    ensures
        top_named(s.push(f), k) == match f.f {
            SpecFrame::Ack(x) if f.k == k => top_of(top_named(s, k), Some(x.largest)),
            _ => top_named(s, k),
        },
{
    assert(s.push(f).drop_last() =~= s);
}

/// What ACKs named when a packet of ours goes: nothing of its space, but HANDSHAKE_DONE's packet before the response's.
pub proof fn lemma_top(r: Run, n: nat)
    requires
        r.p.frames.len() == 1 && r.p.frames[0] is Crypto,
        sending(n),
    ensures
        top_named(got(r, n), PacketKind::OneRtt) == if n == 13 { Some(0u64) } else { None },
        n == 2 ==> top_named(got(r, n), PacketKind::Initial) is None && top_named(got(r, n), PacketKind::Handshake) is None,
{
    let e = Seq::<Fr>::empty();
    let k = PacketKind::OneRtt;
    let g1 = got(r, 2);
    let f1 = fr(PacketKind::Initial, r.p.pn, r.t1, r, r.p.frames[0]);
    assert forall|j: PacketKind| #[trigger] top_named(g1, j) is None by {
        lemma_top_push(e, f1, j);
    }
    let (f2, f3) = (fr(PacketKind::Handshake, 0, r.t2, r, c_fin(r).frames[0]), fr(PacketKind::Handshake, 0, r.t2, r, c_fin(r).frames[1]));
    lemma_top_push(g1, f2, k);
    lemma_top_push(g1.push(f2), f3, k);
    let g2 = g1.push(f2).push(f3);
    let t = PacketKind::OneRtt;
    let (f4, f5, f6) = (fr(t, 0, r.t3, r, c_get(r).frames[0]), fr(t, 0, r.t3, r, c_get(r).frames[1]), fr(t, 0, r.t3, r, c_get(r).frames[2]));
    lemma_top_push(g2, f4, k);
    lemma_top_push(g2.push(f4), f5, k);
    lemma_top_push(g2.push(f4).push(f5), f6, k);
}

proof fn lemma_len_ok(r: Run, n: nat, q: SpecOutPacket)
    requires
        sending(n),
        numbered(n, q),
        good_run(r),
    ensures
        quic::pn::pn_len_ok(q.pn, top_named(frames_in(hist(r), upto(r, n)), q.kind), 4),
{
    lemma_got(r, n);
    lemma_top(r, n);
    vstd::arithmetic::power2::lemma2_to64();
}

/// `packet_allowed` from what is this packet's own.
proof fn lemma_may_send(r: Run, n: nat, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        sending(n),
        good_run(r),
        bytes_good(r),
        0 <= j < ps.len() && gens.len() == ps.len() && gens[j] == gen_out(r, n),
        protect_ok(ps[j]),
        ps[j].dcid == Seq::<u8>::empty(),
        ps[j].pn_len == 4 && forall|i: int| 0 <= i < ps[j].frames.len() ==> !((#[trigger] ps[j].frames[i]) is RetireConnectionId),
        forall|i: int| 0 <= i < j ==> !((#[trigger] ps[i]).kind is OneRtt),
        numbered(n, ps[j]),
        ps[j].kind is OneRtt || ps[j].scid == our_cid(r),
        forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != ps[j].kind && ps[i].dcid == ps[j].dcid,
        frames_fine(hist(r), r.cfg, life(r), upto(r, n), when(r, n), r.from, ps, j),
    ensures
        pkt_fine(hist(r), r.cfg, life(r), upto(r, n), when(r, n), r.from, ps, gens, j),
{
    reveal(pkt_fine);
    lemma_keyed(r, n, ps[j]);
    lemma_newer(r, n, ps[j]);
    lemma_to_client(r, n);
    lemma_params(r);
    lemma_len_ok(r, n, ps[j]);
    lemma_packet_is(hist(r), r.cfg, life(r), upto(r, n), when(r, n), r.from, ps, gens, j);
}

// ---------------------------------------------------------------------------------------------------------------------
// The frames
// ---------------------------------------------------------------------------------------------------------------------

/// The packet each datagram of ours acknowledges was opened in the same turn.
proof fn lemma_acks(r: Run, n: nat)
    requires
        n == 2 || n == 13,
        roomy_run(r),
        !r.short,
    ensures
        n == 2 ==> was_opened(upto(r, n), PacketKind::Initial, r.p.pn) && opened_time(hist(r), upto(r, n), PacketKind::Initial, r.p.pn) == when(r, n),
        n == 13 ==> was_opened(upto(r, n), PacketKind::OneRtt, 0) && opened_time(hist(r), upto(r, n), PacketKind::OneRtt, 0) == when(r, n),
{
    // the act that opened it
    let k: nat = if n == 2 { 0 } else { 8 };
    let (q, pn) = if n == 2 { (PacketKind::Initial, r.p.pn) } else { (PacketKind::OneRtt, 0) };
    let b = (k + 1) as nat;
    lemma_upto(r, k);
    lemma_when(r, b);
    lemma_upto(r, b);
    assert(opened_time(hist(r), upto(r, b), q, pn) == when(r, b)) by {
        assert(upto(r, b).last() == act(r, k as int));
    }
    if n == 13 {
        lemma_upto(r, 10);
        lemma_upto(r, 11);
        assert(opened_time(hist(r), upto(r, 10), q, pn) == when(r, b));
        assert(opened_time(hist(r), upto(r, 11), q, pn) == when(r, b));
        lemma_upto(r, 12);
        assert(opened_time(hist(r), upto(r, 12), q, pn) == when(r, b));
    }
    assert(upto(r, n)[k as int] == act(r, k as int));
}

/// An acknowledgment of a packet opened just now may be sent.
proof fn lemma_ack_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, n: u64)
    requires
        was_opened(a, k, n),
        opened_time(h, a, k, n) == time_of(h, a),
    ensures
        frame_fine(h, cfg, l, a, s, k, pn, to, one(n)),
{
    reveal(frame_fine);
    lemma_one(n);
}

#[verifier::spinoff_prover]
proof fn lemma_crypto_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, data: Seq<u8>)
    requires
        data == tls_messages(tls(h, cfg, l, a).1, level_of(k)),
    ensures
        frame_fine(h, cfg, l, a, s, k, pn, to, SpecFrame::Crypto { offset: 0, data }),
{
    hide(frame_ok);
    lemma_whole_piece(data);
    reveal(frame_fine);
    lemma_crypto_is(h, cfg, l, a, s, k, pn, to, data);
}

/// What `frame_ok` asks of a CRYPTO frame.
#[verifier::spinoff_prover]
proof fn lemma_crypto_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, data: Seq<u8>)
    requires
        is_piece(data, tls_messages(tls(h, cfg, l, a).1, level_of(k)), 0),
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Crypto { offset: 0, data }),
{
}

/// All of the bytes are a piece of them.
proof fn lemma_whole_piece(data: Seq<u8>)
    ensures
        is_piece(data, data, 0),
{
    assert(data =~= data.subrange(0, data.len() as int));
}

/// `frame_ok`, opaque.
#[verifier::opaque]
pub open spec fn frame_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame) -> bool {
    frame_ok(h, cfg, l, a, s, k, pn, to, f)
}

/// The frames sent before frame `i` of packet `j`.
#[verifier::opaque]
pub open spec fn sent_before(h: Seq<Ev>, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, i: int) -> Seq<Fr> {
    frames_out(h, a) + frames_of(now, to, ps.take(j)) + frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i))
}

/// A packet of up to three frames.
#[verifier::spinoff_prover]
pub proof fn lemma_few_frames(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int)
    requires
        1 <= ps[j].frames.len() <= 3,
        frame_fine(h, cfg, l, a, sent_before(h, a, now, to, ps, j, 0), ps[j].kind, ps[j].pn, to, ps[j].frames[0]),
        ps[j].frames.len() >= 2 ==> frame_fine(h, cfg, l, a, sent_before(h, a, now, to, ps, j, 1), ps[j].kind, ps[j].pn, to, ps[j].frames[1]),
        ps[j].frames.len() == 3 ==> frame_fine(h, cfg, l, a, sent_before(h, a, now, to, ps, j, 2), ps[j].kind, ps[j].pn, to, ps[j].frames[2]),
    ensures
        frames_fine(h, cfg, l, a, now, to, ps, j),
{
    hide(frame_ok);
    reveal(frame_fine);
    reveal(frames_fine);
    reveal(sent_before);
}

proof fn lemma_hello_ack(r: Run, s: Seq<Fr>)
    requires
        good_run(r),
    ensures
        frame_fine(hist(r), r.cfg, life(r), upto(r, 2), s, PacketKind::Initial, 0, r.from, one(r.p.pn)),
{
    lemma_acks(r, 2);
    lemma_when(r, 2);
    lemma_ack_frame(hist(r), r.cfg, life(r), upto(r, 2), s, PacketKind::Initial, 0, r.from, r.p.pn);
}

proof fn lemma_hello_crypto(r: Run, s: Seq<Fr>)
    requires
        good_run(r),
    ensures
        frame_fine(hist(r), r.cfg, life(r), upto(r, 2), s, PacketKind::Initial, 0, r.from, SpecFrame::Crypto { offset: 0, data: r.sh }),
        frame_fine(hist(r), r.cfg, life(r), upto(r, 2), s, PacketKind::Handshake, 0, r.from, SpecFrame::Crypto { offset: 0, data: r.fl }),
{
    lemma_tls(r, 2);
    lemma_messages(r);
    lemma_crypto_frame(hist(r), r.cfg, life(r), upto(r, 2), s, PacketKind::Initial, 0, r.from, r.sh);
    lemma_crypto_frame(hist(r), r.cfg, life(r), upto(r, 2), s, PacketKind::Handshake, 0, r.from, r.fl);
}

proof fn lemma_frames_hello(r: Run, ps: Seq<SpecOutPacket>)
    requires
        good_run(r),
        ps == two(o_hello(r), o_flight(r)),
    ensures
        frames_fine(hist(r), r.cfg, life(r), upto(r, 2), when(r, 2), r.from, ps, 0),
        frames_fine(hist(r), r.cfg, life(r), upto(r, 2), when(r, 2), r.from, ps, 1),
{
    let (h, l, a, t) = (hist(r), life(r), upto(r, 2), when(r, 2));
    lemma_hello_ack(r, sent_before(h, a, t, r.from, ps, 0, 0));
    lemma_hello_crypto(r, sent_before(h, a, t, r.from, ps, 0, 1));
    lemma_hello_crypto(r, sent_before(h, a, t, r.from, ps, 1, 0));
    lemma_few_frames(h, r.cfg, l, a, t, r.from, ps, 0);
    lemma_few_frames(h, r.cfg, l, a, t, r.from, ps, 1);
}

proof fn lemma_messages(r: Run)
    requires
        events_good(r),
    ensures
        tls_messages(r.e1, Level::Initial) == r.sh,
        tls_messages(r.e1, Level::Handshake) == r.fl,
{
    reveal(events_good);
}

/// The stream frames sent: our SETTINGS, then the response.
proof fn lemma_control(r: Run)
    ensures
        said(hist(r), r.cfg, life(r), upto(r, 6), 3),
{
    reveal(said);
    let gs = Seq::<u64>::empty();
    assert(nonincreasing(gs));
    assert(ctrl_preamble() + goaway_frames(gs) =~= ctrl_preamble());
}

proof fn lemma_response(r: Run)
    requires
        good_run(r),
    ensures
        said(hist(r), r.cfg, life(r), upto(r, 13), 0),
{
    reveal(said);
    lemma_read(r, 13);
    assert(upto(r, 13)[11] == act(r, 11));
    reveal(http_good);
}

/// What our streams have carried once each STREAM frame is out.
pub proof fn lemma_highs(r: Run, x: Fr)
    ensures
        x.f == o_done(r).frames[1] ==> high_all(sent(r, 10).take(4).push(x)) == ctrl_preamble().len(),
        x.f == o_resp(r).frames[1] ==> high_all(sent(r, 14).take(7).push(x)) == ctrl_preamble().len() + r.resp.len(),
{
    let s = sent(r, 14);
    let (s4, s5, s6, s7) = (s.take(4), s.take(5), s.take(6), s.take(7));
    assert(sent(r, 10).take(4) =~= s4);
    lemma_quiet(s4);
    lemma_quiet_push(s5, s[5]);
    lemma_quiet_push(s6, s[6]);
    assert(s5 =~= s4.push(s[4]) && s6 =~= s5.push(s[5]) && s7 =~= s6.push(s[6]));
    lemma_carried(s4, s[4], 3, ctrl_preamble().len());
    if x.f == o_done(r).frames[1] {
        lemma_carried(s4, x, 3, ctrl_preamble().len());
    }
    if x.f == o_resp(r).frames[1] {
        lemma_high_step(s4, s[4], 0);
        lemma_high_step(s5, s[5], 0);
        lemma_high_step(s6, s[6], 0);
        lemma_carried(s7, x, 0, r.resp.len());
    }
}

/// A frame that carries nothing changes no total.
proof fn lemma_quiet_push(fs: Seq<Fr>, x: Fr)
    requires
        !(x.f is Stream) && !(x.f is ResetStream),
    ensures
        high_all(fs.push(x)) == high_all(fs),
{
    assert(fs.push(x).drop_last() =~= fs);
}

/// Another stream's frame, or none, leaves this stream where it was.
proof fn lemma_high_step(fs: Seq<Fr>, x: Fr, id: u64)
    requires
        end_on(x.f, id) == 0,
    ensures
        high(fs.push(x), id) == high(fs, id),
{
    assert(fs.push(x).drop_last() =~= fs);
}

/// The first data of a stream.
proof fn lemma_carried(fs: Seq<Fr>, x: Fr, id: u64, n: nat)
    requires
        high(fs, id) == 0,
        x.f matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id == id && offset == 0 && data.len() == n,
    ensures
        high_all(fs.push(x)) == high_all(fs) + n,
{
    assert(fs.push(x).drop_last() =~= fs);
}

/// The client raised no limit.
proof fn lemma_unraised(fs: Seq<Fr>, id: u64, m: u64)
    ensures
        max_data(fs, m) >= m,
        max_stream_data(fs, id, m) >= m,
        max_streams(fs, false, m) >= m,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_unraised(fs.drop_last(), id, m);
    }
}

/// `answered`, opaque: opened, it brings HTTP/3 in.
#[verifier::opaque]
pub open spec fn said(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    answered(h, cfg, l, a, id)
}

/// The client's limits have room for `n` bytes on stream `id` and `all` in total.
pub open spec fn roomy_for(t: SpecTp, g: Seq<Fr>, id: u64, n: nat, all: nat) -> bool {
    &&& id == 3 ==> 0 < max_streams(g, false, t.initial_max_streams_uni)
    &&& n <= max_stream_data(g, id, if id == 0 { t.initial_max_stream_data_bidi_local } else { t.initial_max_stream_data_uni })
    &&& all <= max_data(g, t.initial_max_data)
}

pub proof fn lemma_roomy_for(t: SpecTp, g: Seq<Fr>, id: u64, n: nat, all: nat)
    requires
        t.initial_max_streams_uni >= 1,
        n <= if id == 0 { t.initial_max_stream_data_bidi_local } else { t.initial_max_stream_data_uni },
        all <= t.initial_max_data,
    ensures
        roomy_for(t, g, id, n, all),
{
    lemma_unraised(g, id, t.initial_max_streams_uni);
    lemma_unraised(g, id, t.initial_max_data);
    lemma_unraised(g, id, if id == 0 { t.initial_max_stream_data_bidi_local } else { t.initial_max_stream_data_uni });
}

/// A stream of which nothing went is not through.
proof fn lemma_not_through(h: Seq<Ev>, a: Seq<Act>, id: u64)
    requires
        forall|i: int| 0 <= i < frames_out(h, a).len() ==> !((#[trigger] frames_out(h, a)[i]).f is ResetStream) && (frames_out(h, a)[i].f matches
            SpecFrame::Stream { stream_id, .. } ==> stream_id != id),
    ensures
        !all_through(h, a, id),
{
}

/// Neither our control stream before the packet that begins it, nor the response before its own.
proof fn lemma_unbegun(r: Run, n: nat, id: u64)
    requires
        good_run(r),
        n == 6 && id == 3 || n == 13 && id == 0,
    ensures
        !all_through(hist(r), upto(r, n), id),
{
    lemma_sent(r, n);
    let s = sent(r, n);
    assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]).f is ResetStream) && (s[i].f matches SpecFrame::Stream { stream_id, .. }
        ==> stream_id != id) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5);
    }
    lemma_not_through(hist(r), upto(r, n), id);
}

/// The client's limits have room for the frame `x`, for whatever TLS gave (`ev`) and the client sent (`g`).
#[verifier::spinoff_prover]
proof fn lemma_in_limits(ev: Seq<tls::flight::SpecTlsEvent>, g: Seq<Fr>, s: Seq<Fr>, x: Fr, id: u64, data: Seq<u8>, all: nat)
    requires
        id == 0 || id == 3,
        x.f == (SpecFrame::Stream { stream_id: id, offset: 0, data, fin: id == 0 }),
        roomy_for(their_tp(ev), g, id, data.len(), all),
        high_all(s.push(x)) == all,
    ensures
        frame_within(ev, g, s, x),
{
}

/// `frame_ok` of a STREAM frame that begins its stream, part by part: the one place that opens it.
#[verifier::spinoff_prover]
proof fn lemma_stream_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, id: u64, data: Seq<u8>, fin: bool)
    requires
        answered(h, cfg, l, a, id),
        !reset_by(s, id) && !all_through(h, a, id),
        is_piece(data, l.out[id], 0),
        fin ==> id % 4 == 0 && data.len() == l.out[id].len(),
        id == 3 ==> data.len() <= ctrl_preamble().len(),
        frame_within(
            tls(h, cfg, l, a).1,
            frames_in(h, a),
            s,
            Fr { k: PacketKind::OneRtt, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id: id, offset: 0, data, fin } },
        ),
    ensures
        frame_fine(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::Stream { stream_id: id, offset: 0, data, fin }),
{
    reveal(frame_fine);
}

/// A whole stream, from its start, within the client's limits.
#[verifier::spinoff_prover]
pub proof fn lemma_reply_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, data: Seq<u8>, all: nat)
    requires
        said(h, cfg, l, a, 0),
        l.out[0] == data,
        !reset_by(s, 0) && !all_through(h, a, 0),
        roomy_for(their_tp(tls(h, cfg, l, a).1), frames_in(h, a), 0, data.len(), all),
        high_all(s.push(Fr { k: PacketKind::OneRtt, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id: 0, offset: 0, data, fin: true } }))
            == all,
    ensures
        frame_fine(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::Stream { stream_id: 0, offset: 0, data, fin: true }),
{
    let x = Fr { k: PacketKind::OneRtt, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id: 0, offset: 0, data, fin: true } };
    lemma_in_limits(tls(h, cfg, l, a).1, frames_in(h, a), s, x, 0, data, all);
    assert(is_piece(data, data, 0)) by {
        assert(data =~= data.subrange(0, data.len() as int));
    }
    reveal(said);
    lemma_stream_arm(h, cfg, l, a, s, pn, to, 0, data, true);
}

#[verifier::spinoff_prover]
proof fn lemma_control_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, data: Seq<u8>, all: nat)
    requires
        said(h, cfg, l, a, 3),
        l.out[3] == data,
        data.len() <= ctrl_preamble().len(),
        !reset_by(s, 3) && !all_through(h, a, 3),
        roomy_for(their_tp(tls(h, cfg, l, a).1), frames_in(h, a), 3, data.len(), all),
        high_all(s.push(Fr { k: PacketKind::OneRtt, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id: 3, offset: 0, data, fin: false } }))
            == all,
    ensures
        frame_fine(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::Stream { stream_id: 3, offset: 0, data, fin: false }),
{
    let x = Fr { k: PacketKind::OneRtt, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id: 3, offset: 0, data, fin: false } };
    lemma_in_limits(tls(h, cfg, l, a).1, frames_in(h, a), s, x, 3, data, all);
    assert(is_piece(data, data, 0)) by {
        assert(data =~= data.subrange(0, data.len() as int));
    }
    reveal(said);
    lemma_stream_arm(h, cfg, l, a, s, pn, to, 3, data, false);
}

pub proof fn lemma_limits_theirs(r: Run, n: nat)
    requires
        good_run(r),
        2 <= n && within(r, n),
    ensures
        their_tp(tls(hist(r), r.cfg, life(r), upto(r, n)).1) == r.tp,
{
    lemma_tls(r, n);
    reveal(events_good);
}

/// What went before the STREAM frame of the one packet `q` sent after act `n`.
proof fn lemma_second(r: Run, n: nat, q: SpecOutPacket)
    requires
        n == 6 && q == o_done(r) || n == 13 && q == o_resp(r),
    ensures
        n == 6 ==> sent_before(hist(r), upto(r, n), when(r, n), r.from, just(q), 0, 1) == sent(r, 10).take(4),
        n == 13 ==> sent_before(hist(r), upto(r, n), when(r, n), r.from, just(q), 0, 1) == sent(r, 14).take(7),
{
    reveal(sent_before);
    lemma_sent(r, n);
    let (h, t) = (hist(r), when(r, n));
    let ps = just(q);
    assert(ps.take(0) =~= Seq::<SpecOutPacket>::empty());
    assert(frames_of(t, r.from, ps.take(0)) =~= Seq::<Fr>::empty());
    let one_f = q.frames.take(1);
    assert(frs(q.kind, q.pn, t, r.from, one_f) =~= Seq::empty().push(fr(q.kind, q.pn, t, r, q.frames[0])));
    let b = sent_before(h, upto(r, n), t, r.from, ps, 0, 1);
    if n == 6 {
        assert(b =~= sent(r, 10).take(4));
    } else {
        assert(b =~= sent(r, 14).take(7));
    }
}

proof fn lemma_unreset(r: Run, id: u64)
    ensures
        !reset_by(sent(r, 10).take(4), id),
        !reset_by(sent(r, 14).take(7), id),
{
    let s = sent(r, 14).take(7);
    assert(sent(r, 10).take(4) =~= s.take(4));
    assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]).f is ResetStream) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_done_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, to: Addr)
    requires
        hs_complete(h, cfg, l, a),
    ensures
        frame_fine(h, cfg, l, a, s, PacketKind::OneRtt, 0, to, SpecFrame::HandshakeDone),
{
    reveal(frame_fine);
}

/// The STREAM frame of the one packet sent after act `n`.
#[verifier::spinoff_prover]
proof fn lemma_second_control(r: Run, n: nat, q: SpecOutPacket, id: u64, data: Seq<u8>)
    requires
        good_run(r),
        n == 6 && q == o_done(r) && id == 3 && data == ctrl_preamble(),
    ensures
        frame_fine(
            hist(r),
            r.cfg,
            life(r),
            upto(r, n),
            sent_before(hist(r), upto(r, n), when(r, n), r.from, just(q), 0, 1),
            PacketKind::OneRtt,
            q.pn,
            r.from,
            SpecFrame::Stream { stream_id: id, offset: 0, data, fin: id == 0 },
        ),
{
    let s = sent_before(hist(r), upto(r, n), when(r, n), r.from, just(q), 0, 1);
    let all = ctrl_preamble().len();
    lemma_second(r, n, q);
    lemma_unreset(r, id);
    lemma_highs(r, Fr { k: PacketKind::OneRtt, pn: q.pn, now: 0, peer: arbitrary(), f: q.frames[1] });
    lemma_limits_theirs(r, n);
    lemma_roomy_for(r.tp, frames_in(hist(r), upto(r, n)), id, data.len(), all);
    lemma_control(r);
    lemma_unbegun(r, n, id);
    lemma_control_frame(hist(r), r.cfg, life(r), upto(r, n), s, q.pn, r.from, data, all);
}

/// The response's stream carries the response.
proof fn lemma_reply_out(r: Run)
    ensures
        life(r).out[0] == r.resp,
{
}

/// What the frame that holds the response needs of the frames before it.
#[verifier::spinoff_prover]
proof fn lemma_second_reply_needs(r: Run, n: nat, q: SpecOutPacket, data: Seq<u8>, s: Seq<Fr>, all: nat)
    requires
        good_run(r),
        n == 13 && q == o_resp(r) && data == r.resp,
        s == sent_before(hist(r), upto(r, n), when(r, n), r.from, just(q), 0, 1),
        all == ctrl_preamble().len() + r.resp.len(),
    ensures
        !reset_by(s, 0),
        !all_through(hist(r), upto(r, n), 0),
        roomy_for(their_tp(tls(hist(r), r.cfg, life(r), upto(r, n)).1), frames_in(hist(r), upto(r, n)), 0, data.len(), all),
{
    lemma_second(r, n, q);
    lemma_unreset(r, 0);
    lemma_limits_theirs(r, n);
    lemma_roomy_for(r.tp, frames_in(hist(r), upto(r, n)), 0, data.len(), all);
    lemma_unbegun(r, n, 0);
}

#[verifier::spinoff_prover]
proof fn lemma_second_reply(r: Run, n: nat, q: SpecOutPacket, id: u64, data: Seq<u8>)
    requires
        good_run(r),
        n == 13 && q == o_resp(r) && id == 0 && data == r.resp,
    ensures
        frame_fine(
            hist(r),
            r.cfg,
            life(r),
            upto(r, n),
            sent_before(hist(r), upto(r, n), when(r, n), r.from, just(q), 0, 1),
            PacketKind::OneRtt,
            q.pn,
            r.from,
            SpecFrame::Stream { stream_id: id, offset: 0, data, fin: id == 0 },
        ),
{
    let s = sent_before(hist(r), upto(r, n), when(r, n), r.from, just(q), 0, 1);
    let all = ctrl_preamble().len() + r.resp.len();
    lemma_second(r, n, q);
    lemma_highs(r, Fr { k: PacketKind::OneRtt, pn: q.pn, now: 0, peer: arbitrary(), f: q.frames[1] });
    lemma_second_reply_needs(r, n, q, data, s, all);
    lemma_response(r);
    lemma_reply_out(r);
    lemma_reply_frame(hist(r), r.cfg, life(r), upto(r, n), s, q.pn, r.from, data, all);
}

proof fn lemma_second_frame(r: Run, n: nat, q: SpecOutPacket, id: u64, data: Seq<u8>)
    requires
        good_run(r),
        n == 6 && q == o_done(r) && id == 3 && data == ctrl_preamble() || n == 13 && q == o_resp(r) && id == 0 && data == r.resp,
    ensures
        frame_fine(
            hist(r),
            r.cfg,
            life(r),
            upto(r, n),
            sent_before(hist(r), upto(r, n), when(r, n), r.from, just(q), 0, 1),
            PacketKind::OneRtt,
            q.pn,
            r.from,
            SpecFrame::Stream { stream_id: id, offset: 0, data, fin: id == 0 },
        ),
{
    if n == 6 {
        lemma_second_control(r, n, q, id, data);
    } else {
        lemma_second_reply(r, n, q, id, data);
    }
}

/// Until the spare ID went, number 0 was all we issued.
pub proof fn lemma_none_issued(s: Seq<Fr>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is NewConnectionId),
    ensures
        seqs_issued(s) == set![0u64],
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        assert forall|i: int| 0 <= i < s.drop_last().len() implies !((#[trigger] s.drop_last()[i]).f is NewConnectionId) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_none_issued(s.drop_last());
    }
}

/// The first ID issued after number 0, to a client that allows two.
proof fn lemma_new_id_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, to: Addr, f: SpecFrame)
    requires
        f matches SpecFrame::NewConnectionId { seq, retire_prior_to, cid, .. } && seq == 1 && retire_prior_to == 0 && !our_id(h, a, 0, cid),
        !(rfc_transport_params(l.tp, false) matches Ok(t) && t.initial_source_connection_id == Some(f->NewConnectionId_cid)),
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is NewConnectionId),
        their_tp(tls(h, cfg, l, a).1).active_connection_id_limit == 2,
    ensures
        frame_fine(h, cfg, l, a, s, PacketKind::OneRtt, 0, to, f),
{
    lemma_none_issued(s);
    let x = our_seqs(s, frames_in(h, a)).insert(1).filter(|q: u64| q >= f->NewConnectionId_retire_prior_to);
    assert(x.subset_of(set![0u64, 1]));
    assert(set![0u64, 1].len() == 2);
    vstd::set_lib::lemma_len_subset(x, set![0u64, 1]);
    reveal(frame_fine);
}

/// The spare ID may go, after HANDSHAKE_DONE and the SETTINGS.
proof fn lemma_third_frame(r: Run)
    requires
        good_run(r),
    ensures
        frame_fine(
            hist(r),
            r.cfg,
            life(r),
            upto(r, 6),
            sent_before(hist(r), upto(r, 6), when(r, 6), r.from, just(o_done(r)), 0, 2),
            PacketKind::OneRtt,
            0,
            r.from,
            spare(r),
        ),
{
    let (h, a, q) = (hist(r), upto(r, 6), o_done(r));
    let s = sent_before(h, a, when(r, 6), r.from, just(q), 0, 2);
    let e = sent(r, 6);
    lemma_sent(r, 6);
    assert(s.len() == 5 && s[0] == e[0] && s[1] == e[1] && s[2] == e[2] && s[3].f == q.frames[0] && s[4].f == q.frames[1]) by {
        reveal(sent_before);
        assert(just(q).take(0) =~= Seq::<SpecOutPacket>::empty());
        assert(frames_of(when(r, 6), r.from, just(q).take(0)) =~= Seq::<Fr>::empty());
        assert(q.frames.take(2)[0] == q.frames[0] && q.frames.take(2)[1] == q.frames[1]);
    }
    assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]).f is NewConnectionId) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    assert(!our_id(h, a, 0, spare_cid(r))) by {
        assert forall|i: int| 0 <= i < e.len() implies !((#[trigger] e[i]).f is NewConnectionId) by {
            assert(i == 0 || i == 1 || i == 2);
        }
        assert forall|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() implies a[i]->Sent_ps[j].scid == our_cid(r) by {
            lemma_each(i);
            assert(a[i] == act(r, i));
            assert(j == 0 || j == 1);
        }
    }
    lemma_limits_theirs(r, 6);
    lemma_params_say(r);
    lemma_new_id_frame(h, r.cfg, life(r), a, s, r.from, spare(r));
}

proof fn lemma_frames_done(r: Run)
    requires
        good_run(r),
    ensures
        frames_fine(hist(r), r.cfg, life(r), upto(r, 6), when(r, 6), r.from, just(o_done(r)), 0),
{
    let (h, a, ps) = (hist(r), upto(r, 6), just(o_done(r)));
    lemma_complete(r, 6);
    lemma_done_frame(h, r.cfg, life(r), a, sent_before(h, a, when(r, 6), r.from, ps, 0, 0), r.from);
    lemma_second_frame(r, 6, o_done(r), 3, ctrl_preamble());
    lemma_third_frame(r);
    lemma_few_frames(h, r.cfg, life(r), a, when(r, 6), r.from, ps, 0);
}

proof fn lemma_frames_resp(r: Run)
    requires
        good_run(r),
    ensures
        frames_fine(hist(r), r.cfg, life(r), upto(r, 13), when(r, 13), r.from, just(o_resp(r)), 0),
{
    let (h, a, ps) = (hist(r), upto(r, 13), just(o_resp(r)));
    lemma_acks(r, 13);
    lemma_when(r, 13);
    lemma_ack_frame(h, r.cfg, life(r), a, sent_before(h, a, when(r, 13), r.from, ps, 0, 0), PacketKind::OneRtt, 1, r.from, 0);
    lemma_second_frame(r, 13, o_resp(r), 0, r.resp);
    lemma_few_frames(h, r.cfg, life(r), a, when(r, 13), r.from, ps, 0);
}

// ---------------------------------------------------------------------------------------------------------------------
// The datagrams
// ---------------------------------------------------------------------------------------------------------------------

proof fn lemma_fresh(r: Run)
    requires
        !r.short,
        r.pool1.len() == crate::io::RAND_POOL,
    ensures
        fresh_fine(hist(r), r.cfg, life(r), 4 + z(r), o_hello(r)),
        fresh_fine(hist(r), r.cfg, life(r), 4 + z(r), o_flight(r)),
        fresh_fine(hist(r), r.cfg, life(r), 8 + z(r), o_done(r)),
        fresh_fine(hist(r), r.cfg, life(r), 12 + z(r), o_resp(r)),
{
    reveal(fresh_fine);
    lemma_event(r);
    lemma_turns(r);
    assert(cand_off(0) == 0);
    crate::critic::hello::lemma_drawn_two(hist(r), 4 + z(r), Use::Id, r.pool1, 2 + z(r), 0);
    assert(cand_off(1) == 24);
    crate::critic::hello::lemma_drawn_two(hist(r), 8 + z(r), Use::Id, r.pool1, 2 + z(r), 24);
}

/// The keys our packet of kind `k` is protected with.
pub open spec fn tx_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, g: nat, x: quic::aead::SpecKeys) -> bool {
    keys_of(h, cfg, l, a, k, g) matches Some(y) && y.tx == x
}

/// `rfc_protect_g`, opaque.
#[verifier::opaque]
pub open spec fn shut(p: SpecOutPacket, x: quic::aead::SpecKeys, kp: bool) -> Seq<u8> {
    rfc_protect_g(p, x, kp)
}

/// One more packet, `wire`'s own step.
proof fn lemma_wire_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, qs: Seq<SpecOutPacket>, gs: Seq<nat>, w: Seq<u8>, x: quic::aead::SpecKeys)
    requires
        qs.len() > 0 && qs.len() == gs.len(),
        wired(h, cfg, l, a, qs.drop_last(), gs.drop_last(), w),
        tx_of(h, cfg, l, a, qs.last().kind, gs.last(), x),
    ensures
        wired(h, cfg, l, a, qs, gs, w + shut(qs.last(), x, gs.last() % 2 == 1)),
{
    reveal(wired);
    reveal(shut);
}

pub proof fn lemma_wire_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>, w: Seq<u8>, p: SpecOutPacket,
    g: nat, x: quic::aead::SpecKeys)
    requires
        ps.len() == gens.len(),
        wired(h, cfg, l, a, ps, gens, w),
        tx_of(h, cfg, l, a, p.kind, g, x),
    ensures
        wired(h, cfg, l, a, ps.push(p), gens.push(g), w + shut(p, x, g % 2 == 1)),
{
    assert(ps.push(p).drop_last() =~= ps);
    assert(gens.push(g).drop_last() =~= gens);
    lemma_wire_last(h, cfg, l, a, ps.push(p), gens.push(g), w, x);
}

pub proof fn lemma_wire_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        wired(h, cfg, l, a, Seq::empty(), Seq::empty(), Seq::empty()),
{
    reveal(wired);
}

pub proof fn lemma_none_first(w: Seq<u8>)
    ensures
        Seq::<u8>::empty() + w == w,
{
    assert(Seq::<u8>::empty() + w =~= w);
}

pub proof fn lemma_len_g(p: SpecOutPacket, k: quic::aead::SpecKeys, kp: bool)
    requires
        protect_ok(p),
    ensures
        shut(p, k, kp).len() == out_packet_len(p),
{
    reveal(shut);
    quic::protect::lemma_rfc_protect_g_len(p, k, kp);
}

#[verifier::spinoff_prover]
proof fn lemma_tx_handshake(r: Run)
    requires
        good_run(r),
    ensures
        tx_of(hist(r), r.cfg, life(r), upto(r, 2), PacketKind::Handshake, 0, r.hk.tx),
{
    hide(keys_of);
    lemma_keys(r, 2);
}

#[verifier::spinoff_prover]
proof fn lemma_tx(r: Run, n: nat)
    requires
        good_run(r),
        n == 6 || n == 13,
    ensures
        tx_of(hist(r), r.cfg, life(r), upto(r, n), PacketKind::OneRtt, gen_out(r, n), if n == 6 { r.ak.tx } else { late_keys(r).tx }),
{
    hide(keys_of);
    lemma_keys(r, n);
}

proof fn lemma_tx_initial(r: Run)
    requires
        good_run(r),
    ensures
        tx_of(hist(r), r.cfg, life(r), upto(r, 2), PacketKind::Initial, 0, rfc_initial_keys(r.p.dcid).tx),
{
    lemma_keys(r, 2);
}

/// The keys of the packets sent.
proof fn lemma_txs(r: Run)
    requires
        good_run(r),
    ensures
        tx_of(hist(r), r.cfg, life(r), upto(r, 2), PacketKind::Initial, 0, rfc_initial_keys(r.p.dcid).tx),
        tx_of(hist(r), r.cfg, life(r), upto(r, 2), PacketKind::Handshake, 0, r.hk.tx),
        tx_of(hist(r), r.cfg, life(r), upto(r, 6), PacketKind::OneRtt, 0, r.ak.tx),
        tx_of(hist(r), r.cfg, life(r), upto(r, 13), PacketKind::OneRtt, late_gen(r), late_keys(r).tx),
{
    lemma_tx_initial(r);
    lemma_tx_handshake(r);
    lemma_tx(r, 6);
    lemma_tx(r, 13);
}

proof fn lemma_shut(r: Run)
    requires
        sends_good(r),
    ensures
        r.w1 == shut(o_hello(r), rfc_initial_keys(r.p.dcid).tx, false) + shut(o_flight(r), r.hk.tx, false),
        r.w2 == shut(o_done(r), r.ak.tx, false),
        r.w3 == shut(o_resp(r), late_keys(r).tx, r.upd),
{
    reveal(sends_good);
    reveal(shut);
}

/// The bytes sent after act `n`.
proof fn lemma_wires(r: Run)
    requires
        good_run(r),
        shapes_good(r),
        sends_good(r),
    ensures
        wired(hist(r), r.cfg, life(r), upto(r, 2), two(o_hello(r), o_flight(r)), Seq::empty().push(0nat).push(0nat), r.w1),
        wired(hist(r), r.cfg, life(r), upto(r, 6), just(o_done(r)), Seq::empty().push(0nat), r.w2),
        wired(hist(r), r.cfg, life(r), upto(r, 13), just(o_resp(r)), Seq::empty().push(late_gen(r)), r.w3),
        r.w1.len() == 1200 && r.w2.len() <= 1200 && r.w3.len() <= 1200,
{
    let (h, l) = (hist(r), life(r));
    let e = Seq::<SpecOutPacket>::empty();
    let g = Seq::<nat>::empty();
    let ik = rfc_initial_keys(r.p.dcid).tx;
    reveal(shapes_good);
    lemma_txs(r);
    lemma_shut(r);
    lemma_none_first(shut(o_hello(r), ik, false));
    lemma_none_first(r.w2);
    lemma_none_first(r.w3);
    lemma_wire_none(h, r.cfg, l, upto(r, 2));
    lemma_wire_none(h, r.cfg, l, upto(r, 6));
    lemma_wire_none(h, r.cfg, l, upto(r, 13));
    lemma_wire_step(h, r.cfg, l, upto(r, 2), e, g, Seq::empty(), o_hello(r), 0, ik);
    lemma_wire_step(h, r.cfg, l, upto(r, 2), just(o_hello(r)), g.push(0), shut(o_hello(r), ik, false), o_flight(r), 0, r.hk.tx);
    lemma_wire_step(h, r.cfg, l, upto(r, 6), e, g, Seq::empty(), o_done(r), 0, r.ak.tx);
    lemma_wire_step(h, r.cfg, l, upto(r, 13), e, g, Seq::empty(), o_resp(r), late_gen(r), late_keys(r).tx);
    lemma_len_g(o_hello(r), ik, false);
    lemma_len_g(o_flight(r), r.hk.tx, false);
    lemma_len_g(o_done(r), r.ak.tx, false);
    lemma_len_g(o_resp(r), late_keys(r).tx, r.upd);
}

/// Everything before act `n` happened before its datagram went.
proof fn lemma_past(r: Run, n: nat)
    requires
        sending(n),
    ensures
        forall|i: int| 0 <= i < n ==> before(#[trigger] upto(r, n)[i], out_at(r, n)),
{
    assert forall|i: int| 0 <= i < n implies before(#[trigger] upto(r, n)[i], out_at(r, n)) by {
        lemma_each(i);
        assert(upto(r, n)[i] == act(r, i));
    }
}

proof fn lemma_path_open(r: Run, n: nat)
    requires
        sending(n),
        good_run(r),
        bytes_good(r),
        shapes_good(r),
    ensures
        path_open(hist(r), r.cfg, life(r), upto(r, n), out_at(r, n), r.from),
{
    lemma_event(r);
    lemma_path(r, n);
    lemma_validated(r, n);
    if n == 2 {
        lemma_first_room(r);
    }
    lemma_room(r, n);
    lemma_no_burst(r, n);
    lemma_opened(r, n);
    lemma_none_lost(hist(r), r.cfg, life(r), upto(r, n));
    assert(upto(r, n)[0] == act(r, 0));
    assert(ev_peer(hist(r)[3 + z(r)]) == r.from);
    reveal(path_open);
}

/// `sent_allowed` from the packets' own clauses.
proof fn lemma_datagram(r: Run, n: nat, ps: Seq<SpecOutPacket>, gens: Seq<nat>, w: Seq<u8>)
    requires
        sending(n),
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        hist(r)[out_at(r, n)] == (Ev::Sent { now: when(r, n), to: r.from, bytes: w, ok: true }),
        wired(hist(r), r.cfg, life(r), upto(r, n), ps, gens, w),
        w.len() <= 1200,
        ps_flight(ps) <= 1200,
        ps.len() > 0 && gens.len() == ps.len(),
        ps[0].kind is Initial ==> w.len() == 1200,
        forall|i: int| 0 < i < ps.len() ==> !((#[trigger] ps[i]).kind is Initial),
        fits(hist(r), r.cfg, life(r), upto(r, n), when(r, n), r.from, ps, gens),
        forall|j: int| 0 <= j < ps.len() ==> fresh_fine(hist(r), r.cfg, life(r), out_at(r, n), #[trigger] ps[j]),
        pathless(ps),
        eliciting(ps[0].frames),
    ensures
        sendable(hist(r), r.cfg, life(r), upto(r, n), out_at(r, n), ps, gens),
{
    lemma_event(r);
    lemma_when(r, n);
    lemma_limits_theirs(r, n);
    lemma_past(r, n);
    lemma_path_open(r, n);
    lemma_calm(r, n);
    lemma_still_open(r, n);
    lemma_sent_from(hist(r), r.cfg, life(r), upto(r, n), out_at(r, n), ps, gens);
}

pub proof fn lemma_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        1 <= ps.len() <= 2,
        pkt_fine(h, cfg, l, a, now, to, ps, gens, 0),
        ps.len() == 2 ==> pkt_fine(h, cfg, l, a, now, to, ps, gens, 1),
    ensures
        fits(h, cfg, l, a, now, to, ps, gens),
{
    reveal(pkt_fine);
    reveal(fits);
    assert forall|j: int| 0 <= j < ps.len() implies packet_allowed(h, cfg, l, a, now, to, ps, #[trigger] gens_at(gens, j), j) by {
        assert(j == 0 || j == 1);
    }
}

pub proof fn lemma_asks(fs: Seq<SpecFrame>, i: int)
    requires
        0 <= i < fs.len(),
        fs[i] is Crypto || fs[i] is Stream || fs[i] is HandshakeDone,
    ensures
        eliciting(fs),
{
    let t = spec_frame_type(fs[i]);
    assert(0x08u64 | 0u64 | 0x02u64 | 0u64 == 0x0a && 0x08u64 | 0u64 | 0x02u64 | 0x01u64 == 0x0b && 0x08u64 | 0x04u64 | 0x02u64 | 0u64
        == 0x0e && 0x08u64 | 0x04u64 | 0x02u64 | 0x01u64 == 0x0f) by (bit_vector);
    assert(ack_eliciting(t));
}

proof fn lemma_protectable(r: Run)
    requires
        shapes_good(r),
    ensures
        protect_ok(o_hello(r)) && protect_ok(o_flight(r)) && protect_ok(o_done(r)) && protect_ok(o_resp(r)),
{
    reveal(shapes_good);
}

proof fn lemma_fits_hello(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
    ensures
        fits(hist(r), r.cfg, life(r), upto(r, 2), when(r, 2), r.from, act(r, 2)->Sent_ps, act(r, 2)->Sent_gens),
{
    let gens = act(r, 2)->Sent_gens;
    let ps = act(r, 2)->Sent_ps;
    lemma_protectable(r);
    lemma_frames_hello(r, ps);
    lemma_may_send(r, 2, ps, gens, 0);
    lemma_may_send(r, 2, ps, gens, 1);
    lemma_fits(hist(r), r.cfg, life(r), upto(r, 2), when(r, 2), r.from, ps, gens);
}

proof fn lemma_sent_hello(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 2), act(r, 2)),
{
    let gens = act(r, 2)->Sent_gens;
    let ps = act(r, 2)->Sent_ps;
    lemma_event(r);
    lemma_wires(r);
    lemma_fresh(r);
    lemma_fits_hello(r);
    lemma_asks(ps[0].frames, 1);
    assert(ps_flight(ps) <= 1200) by {
        reveal(shapes_good);
        lemma_ps_flight(o_hello(r), o_flight(r));
    }
    lemma_datagram(r, 2, ps, gens, r.w1);
    lemma_is_sent(r, 2);
}

proof fn lemma_packet_done(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
    ensures
        pkt_fine(hist(r), r.cfg, life(r), upto(r, 6), when(r, 6), r.from, just(o_done(r)), act(r, 6)->Sent_gens, 0),
{
    let (q, gens) = (o_done(r), act(r, 6)->Sent_gens);
    lemma_protectable(r);
    lemma_frames_done(r);
    lemma_done_shape(r);
    lemma_one_packet(r, 6, q, gens);
}

/// `lemma_may_send` for a datagram of one 1-RTT packet.
proof fn lemma_one_packet(r: Run, n: nat, q: SpecOutPacket, gens: Seq<nat>)
    requires
        sending(n),
        good_run(r),
        bytes_good(r),
        gens.len() == 1 && gens[0] == gen_out(r, n),
        protect_ok(q),
        q.kind is OneRtt,
        q.dcid == Seq::<u8>::empty(),
        q.pn_len == 4 && forall|i: int| 0 <= i < q.frames.len() ==> !((#[trigger] q.frames[i]) is RetireConnectionId),
        numbered(n, q),
        frames_fine(hist(r), r.cfg, life(r), upto(r, n), when(r, n), r.from, just(q), 0),
    ensures
        pkt_fine(hist(r), r.cfg, life(r), upto(r, n), when(r, n), r.from, just(q), gens, 0),
{
    assert(just(q)[0] == q);
    lemma_may_send(r, n, just(q), gens, 0);
}

/// What `lemma_one_packet` asks of the packet itself.
proof fn lemma_done_shape(r: Run)
    ensures
        ({
            let (q, gens) = (o_done(r), act(r, 6)->Sent_gens);
            &&& gens.len() == 1 && gens[0] == 0
            &&& q.kind is OneRtt
            &&& q.dcid == Seq::<u8>::empty()
            &&& q.pn_len == 4 && forall|i: int| 0 <= i < q.frames.len() ==> !((#[trigger] q.frames[i]) is RetireConnectionId)
            &&& numbered(6, q)
        }),
{
    let fs = o_done(r).frames;
    assert forall|i: int| 0 <= i < fs.len() implies !((#[trigger] fs[i]) is RetireConnectionId) by {
        assert(i == 0 || i == 1 || i == 2);
    }
}

proof fn lemma_fits_done(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
    ensures
        fits(hist(r), r.cfg, life(r), upto(r, 6), when(r, 6), r.from, act(r, 6)->Sent_ps, act(r, 6)->Sent_gens),
{
    lemma_packet_done(r);
    lemma_fits(hist(r), r.cfg, life(r), upto(r, 6), when(r, 6), r.from, act(r, 6)->Sent_ps, act(r, 6)->Sent_gens);
}

proof fn lemma_sent_done(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 6), act(r, 6)),
{
    let gens = act(r, 6)->Sent_gens;
    let ps = act(r, 6)->Sent_ps;
    lemma_event(r);
    lemma_wires(r);
    lemma_fresh(r);
    lemma_fits_done(r);
    lemma_asks(ps[0].frames, 1);
    assert(ps_flight(ps) <= 1200) by {
        reveal(shapes_good);
        lemma_ps_flight(o_done(r), o_done(r));
    }
    lemma_datagram(r, 6, ps, gens, r.w2);
    lemma_is_sent(r, 6);
}

proof fn lemma_packet_resp(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
    ensures
        pkt_fine(hist(r), r.cfg, life(r), upto(r, 13), when(r, 13), r.from, just(o_resp(r)), act(r, 13)->Sent_gens, 0),
{
    lemma_protectable(r);
    lemma_frames_resp(r);
    lemma_resp_shape(r);
    lemma_one_packet(r, 13, o_resp(r), act(r, 13)->Sent_gens);
}

/// What `lemma_one_packet` asks of the response's packet itself.
proof fn lemma_resp_shape(r: Run)
    ensures
        ({
            let (q, gens) = (o_resp(r), act(r, 13)->Sent_gens);
            &&& gens.len() == 1 && gens[0] == late_gen(r)
            &&& q.kind is OneRtt
            &&& q.dcid == Seq::<u8>::empty()
            &&& q.pn_len == 4 && forall|i: int| 0 <= i < q.frames.len() ==> !((#[trigger] q.frames[i]) is RetireConnectionId)
            &&& numbered(13, q)
        }),
{
    let fs = o_resp(r).frames;
    assert forall|i: int| 0 <= i < fs.len() implies !((#[trigger] fs[i]) is RetireConnectionId) by {
        assert(i == 0 || i == 1);
    }
}

proof fn lemma_fits_resp(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
    ensures
        fits(hist(r), r.cfg, life(r), upto(r, 13), when(r, 13), r.from, act(r, 13)->Sent_ps, act(r, 13)->Sent_gens),
{
    lemma_packet_resp(r);
    lemma_fits(hist(r), r.cfg, life(r), upto(r, 13), when(r, 13), r.from, act(r, 13)->Sent_ps, act(r, 13)->Sent_gens);
}

proof fn lemma_sent_resp(r: Run)
    requires
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 13), act(r, 13)),
{
    let gens = act(r, 13)->Sent_gens;
    let ps = act(r, 13)->Sent_ps;
    lemma_event(r);
    lemma_wires(r);
    lemma_fresh(r);
    lemma_fits_resp(r);
    lemma_asks(ps[0].frames, 1);
    assert(ps_flight(ps) <= 1200) by {
        reveal(shapes_good);
        lemma_ps_flight(o_resp(r), o_resp(r));
    }
    lemma_datagram(r, 13, ps, gens, r.w3);
    lemma_is_sent(r, 13);
}

pub proof fn lemma_sent_act(r: Run, n: nat)
    requires
        sending(n),
        good_run(r),
        bytes_good(r),
        shapes_good(r),
        sends_good(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, n), act(r, n as int)),
{
    if n == 2 {
        lemma_sent_hello(r);
    } else if n == 6 {
        lemma_sent_done(r);
    } else {
        lemma_sent_resp(r);
    }
}

proof fn lemma_sendable_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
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
    lemma_allowed_act(h, cfg, l, a, at, ps, gens);
}

pub proof fn lemma_allowed_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() > 0 && !(a.last() is Gone),
        settled(h, cfg, l, a),
        sent_allowed(h, cfg, l, a, at, ps, gens),
    ensures
        act_fine(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    hide(sent_allowed);
    reveal(act_fine);
}

proof fn lemma_is_sent(r: Run, n: nat)
    requires
        sending(n),
        good_run(r),
        sendable(hist(r), r.cfg, life(r), upto(r, n), out_at(r, n), act(r, n as int)->Sent_ps, act(r, n as int)->Sent_gens),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, n), act(r, n as int)),
{
    assert(!(upto(r, n).last() is Gone)) by {
        assert(upto(r, n)[n - 1] == act(r, n - 1));
    }
    crate::critic::get::settles::lemma_settled(r, n);
    lemma_sendable_act(hist(r), r.cfg, life(r), upto(r, n), out_at(r, n), act(r, n as int)->Sent_ps, act(r, n as int)->Sent_gens);
}

proof fn lemma_high_zero(fs: Seq<Fr>, id: u64)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is Stream) && !(fs[i].f is ResetStream),
    ensures
        high(fs, id) == 0,
        high_all(fs) == 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last() == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[i]).f is Stream) && !(fs.drop_last()[i].f is ResetStream) by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_high_zero(fs.drop_last(), id);
    }
}

proof fn lemma_quiet(fs: Seq<Fr>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is Stream) && !(fs[i].f is ResetStream),
    ensures
        forall|id: u64| #[trigger] high(fs, id) == 0,
        high_all(fs) == 0,
{
    lemma_high_zero(fs, 0);
    assert forall|id: u64| #[trigger] high(fs, id) == 0 by {
        lemma_high_zero(fs, id);
    }
}

} // verus!
