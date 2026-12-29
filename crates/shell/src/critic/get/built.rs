//! The good run with its bytes built: every datagram is the protection of its packets, so what is left to assume is what TLS and
//! HTTP/3 make of the client's messages, and that the limits have room.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::lemma_a_plain_header;
#[cfg(verus_keep_ghost)]
use crate::critic::get::bytes::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::opens::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::http;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::sends::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::whole::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::token;
#[cfg(verus_keep_ghost)]
use crate::critic::hello::{a_datagram, a_plain, lemma_a_facts, lemma_a_opens_to, lemma_a_size, opens_to};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::ctrl_preamble;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::critic::{is_plain, lemma_plain_len, lemma_preamble_len, plain_len};
#[cfg(verus_keep_ghost)]
use quic::datagram::{out_packet_len, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use quic::frame::{spec_frame_bytes, spec_frame_type, SpecFrame};
#[cfg(verus_keep_ghost)]
use quic::payload::{frame_permitted, spec_frames_bytes, PacketKind};
#[cfg(verus_keep_ghost)]
use quic::protect::{protect_ok, rfc_protect_g};
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;

verus! {

/// The messages have the sizes of a usual handshake: a ClientHello as long as Appendix A.2's, a flight that fits the first
/// datagram, and a request and a response of one packet.
pub open spec fn sized(r: Run) -> bool {
    &&& r.ch.len() == 241
    &&& r.sh.len() <= 200 && r.fl.len() <= 800 && r.fin.len() <= 100
    &&& r.req.len() <= 1000 && r.resp.len() <= 1000
    &&& r.pad == padding_for(r)
}

/// The PADDING that makes the first datagram 1200 bytes (RFC 9000 §14.1): 38 bytes are the Initial's header and tag.
pub open spec fn padding_for(r: Run) -> nat {
    (1200 - 38 - 5 - plain_len(o_hello(r).frames[1]) - out_packet_len(o_flight(r))) as nat
}

/// The connection's first datagram: Appendix A.2's, or after a Retry the client's second, in time and with the Retry's token.
pub open spec fn began(r: Run) -> bool {
    match r.asked {
        Some(x) => {
            &&& x.pool.len() == crate::io::RAND_POOL && crate::critic::retry_run::first_initial(x.d, x.pool)
            &&& x.t <= r.t1 < crate::critic::retried::ends_at(x.t) && r.t1 < crate::io::CLOCK_END
            &&& r.p == token::answer_plain(r.cfg, x.t, x.pool, r.from, x.d, r.ch)
            &&& r.d1 == token::answer_to(r.cfg, x.t, x.pool, r.from, x.d, r.ch)
        },
        None => r.p == a_plain(r.ch) && r.d1 == a_datagram(r.ch),
    }
}

/// Every datagram is the protection of its packets.
#[verifier::opaque]
pub open spec fn wired_up(r: Run) -> bool {
    &&& began(r)
    &&& r.w1 == rfc_protect_g(o_hello(r), rfc_initial_keys(r.p.dcid).tx, false) + rfc_protect_g(o_flight(r), r.hk.tx, false)
    &&& r.d2 == rfc_protect_g(c_fin(r), r.hk.rx, false)
    &&& r.w2 == rfc_protect_g(o_done(r), r.ak.tx, false)
    &&& r.d3 == rfc_protect_g(c_get(r), late_keys(r).rx, r.upd)
    &&& r.w3 == rfc_protect_g(o_resp(r), late_keys(r).tx, r.upd)
    &&& r.d4 == rfc_protect_g(c_close(r), late_keys(r).rx, r.upd)
}

proof fn lemma_two_len(q: SpecOutPacket)
    requires
        1 <= q.frames.len() <= 2,
        forall|i: int| 0 <= i < q.frames.len() ==> is_plain(#[trigger] q.frames[i]) && frame_permitted(spec_frame_type(q.frames[i]), q.kind),
    ensures
        spec_frames_bytes(q.frames).len() == plain_len(q.frames[0]) + if q.frames.len() == 2 { plain_len(q.frames[1]) } else { 0 },
        quic::payload::frames_sendable(q.frames, q.kind),
{
    let fs = q.frames;
    let t = fs.skip(1);
    lemma_plain_len(fs[0]);
    if fs.len() == 2 {
        lemma_plain_len(fs[1]);
        assert(t[0] == fs[1]);
        assert(spec_frames_bytes(t.skip(1)).len() == 0);
        assert(spec_frames_bytes(t) == spec_frame_bytes(t[0]) + spec_frames_bytes(t.skip(1)));
    } else {
        assert(spec_frames_bytes(t).len() == 0);
    }
    assert forall|i: int| 0 <= i < fs.len() implies quic::frame::frame_wf(#[trigger] fs[i]) by {
        lemma_plain_len(fs[i]);
    }
}

/// A packet of the run may be protected.
pub proof fn lemma_shape(q: SpecOutPacket)
    requires
        1 <= q.frames.len() <= 2,
        forall|i: int| 0 <= i < q.frames.len() ==> is_plain(#[trigger] q.frames[i]) && frame_permitted(spec_frame_type(q.frames[i]), q.kind),
        q.pn_len == 4 && q.pn < 10,
        q.dcid.len() <= 8 && q.scid.len() <= 8,
        q.kind is OneRtt ==> q.scid.len() == 0,
        q.padding <= 1200,
        forall|i: int| 0 <= i < q.frames.len() ==> plain_len(#[trigger] q.frames[i]) <= 1100,
    ensures
        protect_ok(q),
        quic::datagram::frames_len(q) == plain_len(q.frames[0]) + if q.frames.len() == 2 { plain_len(q.frames[1]) } else { 0 },
{
    lemma_two_len(q);
    lemma_plain_len(q.frames[0]);
}

/// A 1-RTT packet of three frames.
proof fn lemma_shape_three(q: SpecOutPacket)
    requires
        q.frames.len() == 3 && q.kind is OneRtt,
        q.pn_len == 4 && q.pn < 10 && q.dcid.len() <= 8 && q.scid.len() == 0 && q.padding == 0,
        forall|i: int| 0 <= i < 3 ==> is_plain(#[trigger] q.frames[i]) && frame_permitted(spec_frame_type(q.frames[i]), PacketKind::OneRtt),
        plain_len(q.frames[0]) + plain_len(q.frames[1]) + plain_len(q.frames[2]) <= 1100,
    ensures
        protect_ok(q),
        out_packet_len(q) <= 1200,
{
    let fs = q.frames;
    let t = SpecOutPacket { frames: fs.skip(1), ..q };
    assert(t.frames[0] == fs[1] && t.frames[1] == fs[2]);
    assert forall|i: int| 0 <= i < 2 implies is_plain(#[trigger] t.frames[i]) && frame_permitted(spec_frame_type(t.frames[i]), q.kind) by {
        assert(t.frames[i] == fs[i + 1]);
    }
    lemma_two_len(t);
    lemma_plain_len(fs[0]);
    assert(spec_frames_bytes(fs) == spec_frame_bytes(fs[0]) + spec_frames_bytes(fs.skip(1)));
    assert forall|i: int| 0 <= i < 3 implies quic::frame::frame_wf(#[trigger] fs[i]) by {
        lemma_plain_len(fs[i]);
    }
    assert(quic::payload::frames_sendable(fs, q.kind));
}

/// The frame types of the run, where they stand.
pub proof fn lemma_permitted(k: PacketKind, f: SpecFrame)
    requires
        is_plain(f),
        k is OneRtt || f is Ack || f is Crypto,
    ensures
        frame_permitted(spec_frame_type(f), k),
{
    quic::frame::lemma_frame_type_small(f);
}

proof fn lemma_client_shapes(r: Run)
    requires
        roomy_run(r),
        !r.short,
        sized(r),
    ensures
        protect_ok(c_fin(r)) && protect_ok(c_get(r)) && protect_ok(c_close(r)),
        out_packet_len(c_fin(r)) <= 1200 && out_packet_len(c_get(r)) <= 1200 && out_packet_len(c_close(r)) <= 1200,
{
    lemma_preamble_len();
    lemma_all_plain(r);
    lemma_shape(c_fin(r));
    lemma_shape_three(c_get(r));
    lemma_shape(c_close(r));
}

proof fn lemma_late_shapes(r: Run)
    requires
        roomy_run(r),
        !r.short,
        sized(r),
    ensures
        protect_ok(o_done(r)) && protect_ok(o_resp(r)),
        out_packet_len(o_done(r)) <= 1200 && out_packet_len(o_resp(r)) <= 1200,
{
    lemma_preamble_len();
    lemma_all_plain(r);
    lemma_shape_three(o_done(r));
    lemma_shape(o_resp(r));
}

proof fn lemma_flight_shapes(r: Run)
    requires
        roomy_run(r),
        !r.short,
        sized(r),
    ensures
        protect_ok(o_hello(r)) && protect_ok(o_flight(r)),
        out_packet_len(o_hello(r)) + out_packet_len(o_flight(r)) == 1200,
{
    lemma_preamble_len();
    lemma_all_plain(r);
    lemma_shape(o_flight(r));
    lemma_shape(o_hello(r));
}

proof fn lemma_all_plain(r: Run)
    requires
        roomy_run(r),
        !r.short,
        sized(r),
        ctrl_preamble().len() <= 100,
    ensures
        forall|q: SpecOutPacket, i: int| #![trigger q.frames[i]]
            (q == o_hello(r) || q == o_flight(r) || q == o_done(r) || q == o_resp(r) || q == c_fin(r) || q == c_get(r) || q == c_close(r)) && 0 <= i
                < q.frames.len() ==> is_plain(q.frames[i]) && frame_permitted(spec_frame_type(q.frames[i]), q.kind) && plain_len(q.frames[i]) <= 1100,
{
    assert forall|q: SpecOutPacket, i: int| #![trigger q.frames[i]]
        (q == o_hello(r) || q == o_flight(r) || q == o_done(r) || q == o_resp(r) || q == c_fin(r) || q == c_get(r) || q == c_close(r)) && 0 <= i
            < q.frames.len() implies is_plain(q.frames[i]) && frame_permitted(spec_frame_type(q.frames[i]), q.kind) && plain_len(q.frames[i]) <= 1100 by {
        assert(i == 0 || i == 1 || i == 2);
        quic::stateless::lemma_reset_token_len(r.cfg.reset_key, spare_cid(r));
        assert(is_plain(q.frames[i]));
        lemma_permitted(q.kind, q.frames[i]);
    }
}

proof fn lemma_first(r: Run)
    requires
        r.ch.len() == 241,
        began(r),
    ensures
        r.d1.len() == 1200,
        crate::critic::hello::opens_to(r.d1, r.p.dcid, r.p, 1200),
        led(r),
{
    reveal(led);
    if let Some(x) = r.asked {
        token::lemma_comes_back(r.cfg, x.t, x.pool, r.from, x.d, r.t1, r.ch);
        reveal(opens_to);
    } else {
        lemma_a_facts(r.ch);
        lemma_a_size(r.ch);
        lemma_a_opens_to(r.ch);
        lemma_a_plain_header(r.ch);
    }
}

proof fn lemma_shapes(r: Run)
    requires
        roomy_run(r),
        !r.short,
        sized(r),
    ensures
        shapes_good(r),
{
    lemma_late_shapes(r);
    lemma_flight_shapes(r);
    reveal(shapes_good);
}

/// `d` is packet `q` protected with `key` under Key Phase bit `kp`.
#[verifier::opaque]
pub open spec fn shut_as(d: Seq<u8>, q: SpecOutPacket, key: quic::aead::SpecKeyPair, kp: bool) -> bool {
    d == rfc_protect_g(q, key.rx, kp)
}

proof fn lemma_shut_as(r: Run)
    requires
        wired_up(r),
    ensures
        shut_as(r.d2, c_fin(r), r.hk, false),
        shut_as(r.d3, c_get(r), late_keys(r), r.upd),
        shut_as(r.d4, c_close(r), late_keys(r), r.upd),
{
    reveal(wired_up);
    reveal(shut_as);
}

proof fn lemma_holds_as(d: Seq<u8>, q: SpecOutPacket, key: quic::aead::SpecKeyPair, kp: bool)
    requires
        shut_as(d, q, key, kp),
        protect_ok(q),
        q.pn < 10 && q.pn_len == 4,
        2 <= q.frames.len() <= 3,
        forall|i: int| 0 <= i < q.frames.len() ==> !((#[trigger] q.frames[i]) is Padding) && !(q.frames[i] is HandshakeDone),
        q.kind is OneRtt ==> q.dcid.len() == quic::cid::LOCAL_CID_LEN,
        out_packet_len(q) <= 1200,
    ensures
        holds(d, key, kp, plain(q)),
{
    reveal(shut_as);
    lemma_holds(q, key, kp);
}

/// One of the client's datagrams.
proof fn lemma_one_datagram(r: Run, d: Seq<u8>, q: SpecOutPacket, key: quic::aead::SpecKeyPair, kp: bool)
    requires
        q == c_fin(r) || q == c_get(r) || q == c_close(r),
        r.pool1.len() == crate::io::RAND_POOL,
        shut_as(d, q, key, kp),
        protect_ok(q),
        out_packet_len(q) <= 1200,
    ensures
        holds(d, key, kp, plain(q)),
{
    lemma_client_small(r, q);
    lemma_holds_as(d, q, key, kp);
}

/// The frames of the client's packets: few, and none that `lemma_holds_as` leaves out.
proof fn lemma_client_small(r: Run, q: SpecOutPacket)
    requires
        q == c_fin(r) || q == c_get(r) || q == c_close(r),
        r.pool1.len() == crate::io::RAND_POOL,
    ensures
        q.pn < 10 && q.pn_len == 4,
        2 <= q.frames.len() <= 3,
        forall|i: int| 0 <= i < q.frames.len() ==> !((#[trigger] q.frames[i]) is Padding) && !(q.frames[i] is HandshakeDone),
        q.dcid.len() == quic::cid::LOCAL_CID_LEN,
{
}

/// The client's datagrams open to its packets.
proof fn lemma_client_bytes(r: Run)
    requires
        roomy_run(r),
        !r.short,
        sized(r),
        wired_up(r),
    ensures
        holds(r.d2, r.hk, false, plain(c_fin(r))),
        holds(r.d3, late_keys(r), r.upd, plain(c_get(r))),
        holds(r.d4, late_keys(r), r.upd, plain(c_close(r))),
{
    lemma_client_shapes(r);
    lemma_shut_as(r);
    lemma_one_datagram(r, r.d2, c_fin(r), r.hk, false);
    lemma_one_datagram(r, r.d3, c_get(r), late_keys(r), r.upd);
    lemma_one_datagram(r, r.d4, c_close(r), late_keys(r), r.upd);
}

proof fn lemma_first_bytes(r: Run)
    requires
        sized(r),
        wired_up(r),
    ensures
        began(r),
        sends_good(r),
{
    reveal(wired_up);
    reveal(sends_good);
}

proof fn lemma_bytes_are(r: Run)
    requires
        r.d1.len() == 1200,
        crate::critic::hello::opens_to(r.d1, r.p.dcid, r.p, 1200),
        led(r),
        holds(r.d2, r.hk, false, plain(c_fin(r))),
        holds(r.d3, late_keys(r), r.upd, plain(c_get(r))),
        holds(r.d4, late_keys(r), r.upd, plain(c_close(r))),
    ensures
        bytes_good(r),
{
    reveal(bytes_good);
}

/// The master's account accepts a whole connection on the wire: Appendix A.2's Initial with a ClientHello TLS takes, the
/// server's flight, the client's Finished, HANDSHAKE_DONE with the SETTINGS, a request, its response, and the client's close, or its
/// silence until the idle timeout (`idle`).
pub proof fn lemma_good_get_wire(r: Run)
    requires
        good_run(r),
        sized(r),
        wired_up(r),
        crate::critic::get::lost::waited(r),
    ensures
        accounts(hist(r), r.cfg, Seq::empty().push(life(r))),
{
    lemma_first_bytes(r);
    lemma_first(r);
    lemma_shapes(r);
    lemma_client_bytes(r);
    lemma_bytes_are(r);
    lemma_good_get(r);
}

/// The good run with this GET: what is left to assume is TLS, the sizes, and the certificate's name.
pub proof fn lemma_good_get_page(r: Run)
    requires
        roomy_run(r) && tls_good(r) && events_good(r) && !r.short,
        r.req == http::get_bytes(),
        r.resp == http::page_bytes(),
        loader::load::names::covers(crate::theorem::cert_names(r.cfg), seq![0x61u8]),
        sized(r),
        wired_up(r),
        crate::critic::get::lost::waited(r),
        lossy(r) ==> r.est == rtt(hist(r), r.cfg, life(r), upto(r, 17), r.from),
        lossy(r) ==> r.mad == their_mad(tls(hist(r), r.cfg, life(r), upto(r, 17)).1),
    ensures
        accounts(hist(r), r.cfg, Seq::empty().push(life(r))),
{
    http::lemma_http_good(r);
    lemma_good_get_wire(r);
}

/// W2: a key update (RFC 9001 §6). The client's request is the first packet of generation 1, and the server's response is of the
/// same generation: the account takes that history too.
pub proof fn lemma_good_get_updated(r: Run)
    requires
        good_run(r),
        sized(r),
        wired_up(r),
        crate::critic::get::lost::waited(r),
        r.upd,
    ensures
        accounts(hist(r), r.cfg, Seq::empty().push(life(r))),
        gen_got(life(r).acts) == 1 && gen_sent(life(r).acts) == 1,
{
    lemma_good_get_wire(r);
    if lossy(r) {
        crate::critic::get::lost::lemma_all_gens(r);
    } else {
        lemma_gens(r, 17);
    }
}

/// The Retry is one, and the client brings its token.
#[verifier::spinoff_prover]
proof fn lemma_asked_token(r: Run)
    requires
        r.asked is Some,
        led(r),
    ensures
        hist(r)[4] is Sent && retry_made(hist(r), r.cfg, 4),
        token_in(hist(r), r.cfg, born(life(r))) is Valid,
{
    let x = r.asked->0;
    lemma_event(r);
    assert(life(r).acts[0] == act(r, 0));
    reveal(led);
    crate::critic::retried::lemma_token_back(hist(r), r.cfg, 7, x.t, r.from, x.d);
    crate::critic::retry_run::lemma_retry_is_made(hist(r), r.cfg, x.t, x.pool, r.from, x.d);
}

/// W1: a connection after a Retry (RFC 9000 §8.1.2), from the client's first Initial to its close: the account takes that history too, with
/// the transport parameters that name both IDs (§7.3).
pub proof fn lemma_good_get_retried(r: Run)
    requires
        good_run(r),
        sized(r),
        wired_up(r),
        crate::critic::get::lost::waited(r),
        r.asked is Some,
    ensures
        accounts(hist(r), r.cfg, Seq::empty().push(life(r))),
        hist(r)[4] is Sent && retry_made(hist(r), r.cfg, 4),
        token_in(hist(r), r.cfg, born(life(r))) is Valid,
{
    lemma_good_get_wire(r);
    lemma_first_bytes(r);
    lemma_first(r);
    lemma_asked_token(r);
}

/// The response may be sent again as it stands, in a packet of its own.
proof fn lemma_again_shape(r: Run)
    requires
        roomy_run(r),
        sized(r),
    ensures
        protect_ok(o_again(r)),
        out_packet_len(o_again(r)) <= 1200,
{
    let q = o_again(r);
    assert(is_plain(q.frames[0]));
    lemma_permitted(q.kind, q.frames[0]);
    lemma_shape(q);
}

/// W3: a loss and a retransmission (RFC 9002 §6.2.4, RFC 9000 §13.3). The response is lost, its probe timeout expires, the server declares
/// the packet lost in place of a probe, and sends the response again under a new number: the account takes that history too.
#[verifier::spinoff_prover]
pub proof fn lemma_good_get_resent(r: Run)
    requires
        good_run(r),
        sized(r),
        wired_up(r),
        lossy(r),
        r.t3 + 5 * crate::critic::get::idle::slowest(r) + quic::api::recovery::K_GRANULARITY_US + r.tp.max_ack_delay * 1000 <= r.t4,
        r.w4 == rfc_protect_g(o_again(r), late_keys(r).tx, r.upd),
    ensures
        accounts(hist(r), r.cfg, Seq::empty().push(life(r))),
        is_lost(life(r).acts, PacketKind::OneRtt, 1) && is_counted(life(r).acts, PacketKind::OneRtt, 1),
        life(r).acts[13]->Sent_ps[0].frames[1] == life(r).acts[19]->Sent_ps[0].frames[0],
{
    lemma_again_shape(r);
    lemma_good_get_wire(r);
    lemma_resent_picks(r);
}

/// What W3's history says of the lost response and of its second sending, read off its acts alone.
#[verifier::spinoff_prover]
proof fn lemma_resent_picks(r: Run)
    requires
        lossy(r),
    ensures
        is_lost(life(r).acts, PacketKind::OneRtt, 1) && is_counted(life(r).acts, PacketKind::OneRtt, 1),
        life(r).acts[13]->Sent_ps[0].frames[1] == life(r).acts[19]->Sent_ps[0].frames[0],
{
    let a = life(r).acts;
    assert(a[13] == act(r, 13) && a[17] == act(r, 17) && a[18] == act(r, 18) && a[19] == act(r, 19));
}

} // verus!
