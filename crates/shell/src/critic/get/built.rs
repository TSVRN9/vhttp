//! The good run with its bytes built: every datagram is the protection of its packets, so what is left to assume is what TLS and
//! HTTP/3 make of the client's messages, and that the limits have room.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::{lemma_a_plain_header, plain_header};
#[cfg(verus_keep_ghost)]
use crate::critic::get::bytes::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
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
use crate::critic::hello::{a_datagram, a_plain, lemma_a_facts, lemma_a_opens_to, lemma_a_size};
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
use quic::protect::{protect_ok, rfc_protect, rfc_protect_g};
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

/// Every datagram is the protection of its packets.
#[verifier::opaque]
pub open spec fn wired_up(r: Run) -> bool {
    &&& r.p == a_plain(r.ch) && r.d1 == a_datagram(r.ch)
    &&& r.w1 == rfc_protect_g(o_hello(r), rfc_initial_keys(r.p.dcid).tx, false) + rfc_protect_g(o_flight(r), r.hk.tx, false)
    &&& r.d2 == rfc_protect(c_fin(r), r.hk.rx)
    &&& r.w2 == rfc_protect_g(o_done(r), r.ak.tx, false)
    &&& r.d3 == rfc_protect(c_get(r), r.ak.rx)
    &&& r.w3 == rfc_protect_g(o_resp(r), r.ak.tx, false)
    &&& r.d4 == rfc_protect(c_close(r), r.ak.rx)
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
proof fn lemma_shape(q: SpecOutPacket)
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

/// The packet with the request, of three frames.
proof fn lemma_shape_get(r: Run)
    requires
        roomy_run(r),
        sized(r),
        forall|i: int| 0 <= i < 3 ==> is_plain(#[trigger] c_get(r).frames[i]) && frame_permitted(spec_frame_type(c_get(r).frames[i]), PacketKind::OneRtt),
    ensures
        protect_ok(c_get(r)),
        out_packet_len(c_get(r)) <= 1200,
{
    let q = c_get(r);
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
proof fn lemma_permitted(k: PacketKind, f: SpecFrame)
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
    lemma_shape_get(r);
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
    lemma_shape(o_done(r));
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
        assert(is_plain(q.frames[i]));
        lemma_permitted(q.kind, q.frames[i]);
    }
}

proof fn lemma_first(r: Run)
    requires
        r.ch.len() == 241,
        r.p == a_plain(r.ch) && r.d1 == a_datagram(r.ch),
    ensures
        r.d1.len() == 1200,
        crate::critic::hello::opens_to(r.d1, r.p.dcid, r.p, 1200),
        plain_header(r.d1, r.p),
{
    lemma_a_facts(r.ch);
    lemma_a_size(r.ch);
    lemma_a_opens_to(r.ch);
    lemma_a_plain_header(r.ch);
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

/// `d` is packet `q` protected with `key`.
#[verifier::opaque]
pub open spec fn shut_as(d: Seq<u8>, q: SpecOutPacket, key: quic::aead::SpecKeyPair) -> bool {
    d == rfc_protect(q, key.rx)
}

proof fn lemma_shut_as(r: Run)
    requires
        wired_up(r),
    ensures
        shut_as(r.d2, c_fin(r), r.hk),
        shut_as(r.d3, c_get(r), r.ak),
        shut_as(r.d4, c_close(r), r.ak),
{
    reveal(wired_up);
    reveal(shut_as);
}

proof fn lemma_holds_as(d: Seq<u8>, q: SpecOutPacket, key: quic::aead::SpecKeyPair)
    requires
        shut_as(d, q, key),
        protect_ok(q),
        q.pn < 10 && q.pn_len == 4,
        2 <= q.frames.len() <= 3,
        forall|i: int| 0 <= i < q.frames.len() ==> !((#[trigger] q.frames[i]) is Padding) && !(q.frames[i] is HandshakeDone),
        q.kind is OneRtt ==> q.dcid.len() == quic::cid::LOCAL_CID_LEN,
        out_packet_len(q) <= 1200,
    ensures
        holds(d, key, plain(q)),
{
    reveal(shut_as);
    lemma_holds(q, key);
}

/// One of the client's datagrams.
proof fn lemma_one_datagram(r: Run, d: Seq<u8>, q: SpecOutPacket, key: quic::aead::SpecKeyPair)
    requires
        q == c_fin(r) || q == c_get(r) || q == c_close(r),
        r.pool1.len() == crate::io::RAND_POOL,
        shut_as(d, q, key),
        protect_ok(q),
        out_packet_len(q) <= 1200,
    ensures
        holds(d, key, plain(q)),
{
    lemma_holds_as(d, q, key);
}

/// The client's datagrams open to its packets.
proof fn lemma_client_bytes(r: Run)
    requires
        roomy_run(r),
        !r.short,
        sized(r),
        wired_up(r),
    ensures
        holds(r.d2, r.hk, plain(c_fin(r))),
        holds(r.d3, r.ak, plain(c_get(r))),
        holds(r.d4, r.ak, plain(c_close(r))),
{
    lemma_client_shapes(r);
    lemma_shut_as(r);
    lemma_one_datagram(r, r.d2, c_fin(r), r.hk);
    lemma_one_datagram(r, r.d3, c_get(r), r.ak);
    lemma_one_datagram(r, r.d4, c_close(r), r.ak);
}

proof fn lemma_first_bytes(r: Run)
    requires
        sized(r),
        wired_up(r),
    ensures
        r.p == a_plain(r.ch) && r.d1 == a_datagram(r.ch),
        sends_good(r),
{
    reveal(wired_up);
    reveal(sends_good);
}

proof fn lemma_bytes_are(r: Run)
    requires
        r.d1.len() == 1200,
        crate::critic::hello::opens_to(r.d1, r.p.dcid, r.p, 1200),
        plain_header(r.d1, r.p),
        holds(r.d2, r.hk, plain(c_fin(r))),
        holds(r.d3, r.ak, plain(c_get(r))),
        holds(r.d4, r.ak, plain(c_close(r))),
    ensures
        bytes_good(r),
{
    reveal(bytes_good);
}

/// The master's account accepts a whole connection on the wire: Appendix A.2's Initial with a ClientHello TLS takes, the
/// server's flight, the client's Finished, HANDSHAKE_DONE with the SETTINGS, a request, its response, and the client's close.
pub proof fn lemma_good_get_wire(r: Run)
    requires
        good_run(r),
        sized(r),
        wired_up(r),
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An endpoint SHOULD ensure that its peer has a sufficient number of
//# available and unused connection IDs.
/// MM-79: the good run is one where the client never gets a second connection ID, so that it can go to no other address with an ID
/// it has not used, and the statement accepts it: no `Duty` is to issue one, or to send one again that was lost (§13.3).
pub proof fn lemma_no_spare_id(r: Run)
    requires
        good_run(r),
        sized(r),
        wired_up(r),
    ensures
        accounts(hist(r), r.cfg, Seq::empty().push(life(r))),
        !r.short ==> forall|i: int| 0 <= i < frames_out(hist(r), life(r).acts).len() ==> !((#[trigger] frames_out(hist(r), life(r).acts)[i]).f is NewConnectionId),
{
    lemma_good_get_wire(r);
    if !r.short {
        crate::critic::get::folds::lemma_sent(r, 16);
        let s = crate::critic::get::folds::sent(r, 16);
        assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]).f is NewConnectionId) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6);
        }
    }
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
    ensures
        accounts(hist(r), r.cfg, Seq::empty().push(life(r))),
{
    http::lemma_http_good(r);
    lemma_good_get_wire(r);
}

} // verus!
