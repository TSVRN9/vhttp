//! What TLS was handed is what arrived: `qsg_rx_ok` ties TLS's record of the bytes received to the connection's CRYPTO
//! streams, across the connection's steps (`lemma_rx_kept`), a read (`lemma_rx_read`) and TLS's step (`lemma_rx_tls`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::inv::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use crate::glue::level_kind;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_crypto_read;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::crypto_stream::arrived_kept;
use quic::payload::PacketKind;
use tls::api_spec::SpecTls;
#[cfg(verus_keep_ghost)]
use tls::api_spec::tls_next;
use tls::flight::Level;
use tls::rfc8446::*;
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::lemma_next_rx;

verus! {

/// `v_tls_fed` over its parts; and all that was read was handed over: the fed counts are the record's lengths, and the
/// 1-RTT stream, whose reads are not counted, has been read as far as the record goes.
#[verifier::opaque]
pub open spec fn qsg_rx_ok(c: SpecConn, w: SpecHsWire, fed_i: u64, fed_h: u64) -> bool {
    &&& v_crypto_starts(c, PacketKind::Initial, w.rx_i)
    &&& v_crypto_starts(c, PacketKind::Handshake, w.rx_h)
    &&& v_crypto_starts(c, PacketKind::OneRtt, w.rx_1)
    &&& w.rx_i.len() == fed_i
    &&& w.rx_h.len() == fed_h
    &&& c.v_phase_spec() is Open ==> c.v_crypto_base_spec(PacketKind::OneRtt) == w.rx_1.len()
}

/// The record once the bytes `data`, read at `l`, are handed over.
pub open spec fn rx_owed(w: SpecHsWire, l: Level, data: Seq<u8>) -> SpecHsWire {
    SpecHsWire {
        rx_i: if l is Initial { w.rx_i + data } else { w.rx_i },
        rx_h: if l is Handshake { w.rx_h + data } else { w.rx_h },
        rx_1: if l is OneRtt { w.rx_1 + data } else { w.rx_1 },
        ..w
    }
}

/// A step that keeps what arrived, at every level, and the 1-RTT read offset while open.
pub open spec fn rx_kept(c: SpecConn, o: SpecConn) -> bool {
    &&& forall|k: PacketKind| arrived_kept(#[trigger] c.v_crx_spec(k), o.v_crx_spec(k))
    &&& c.v_phase_spec() is Open ==> o.v_phase_spec() is Open && c.v_crypto_base_spec(PacketKind::OneRtt)
        == o.v_crypto_base_spec(PacketKind::OneRtt)
}

/// `rx_kept` from the connection's own frame, and what a read of another level keeps of it.
pub proof fn lemma_rx_kept_recv(c: SpecConn, o: SpecConn, skip: Option<PacketKind>, g: nat)
    requires
        c.v_crypto_recv_kept(o, skip, g),
    ensures
        forall|k: PacketKind| arrived_kept(#[trigger] c.v_crx_spec(k), o.v_crx_spec(k)),
        skip != Some(PacketKind::OneRtt) ==> rx_kept(c, o),
{
    lemma_unfold_v_crypto_recv_kept(c, o, skip, g);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::OneRtt);
    lemma_unfold_v_crypto_base_spec(o, PacketKind::OneRtt);
    assert forall|k: PacketKind| arrived_kept(#[trigger] c.v_crx_spec(k), o.v_crx_spec(k)) by {
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crx_spec(o, k);
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
}

pub proof fn lemma_rx_kept_bg(c: SpecConn, o: SpecConn, skip: Option<PacketKind>, g: nat)
    requires
        c.v_crypto_kept_bg(o, skip, g),
    ensures
        forall|k: PacketKind| arrived_kept(#[trigger] c.v_crx_spec(k), o.v_crx_spec(k)),
        skip != Some(PacketKind::OneRtt) ==> rx_kept(c, o),
{
    lemma_unfold_v_crypto_kept_bg(c, o, skip, g);
    lemma_rx_kept_recv(c, o, skip, g);
}

/// `rx_kept` from a CRYPTO write's frame.
pub proof fn lemma_rx_kept_sent(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept_sent(o),
    ensures
        rx_kept(c, o),
{
    lemma_unfold_v_crypto_kept_sent(c, o);
    lemma_rx_kept_recv(c, o, None, 0);
}

pub proof fn lemma_rx_kept_g(c: SpecConn, o: SpecConn, g: nat)
    requires
        c.v_crypto_kept_g(o, g),
    ensures
        rx_kept(c, o),
{
    lemma_unfold_v_crypto_kept_g(c, o, g);
    lemma_rx_kept_bg(c, o, None, g);
}

pub proof fn lemma_rx_kept_base(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept_base(o),
    ensures
        rx_kept(c, o),
{
    lemma_unfold_v_crypto_kept_base(c, o);
    lemma_unfold_v_crypto_kept_but(c, o, None);
    lemma_rx_kept_bg(c, o, None, 0);
}

pub proof fn lemma_rx_kept_of(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept(o),
    ensures
        rx_kept(c, o),
{
    lemma_kept_base_of(c, o);
    lemma_rx_kept_base(c, o);
}

proof fn lemma_starts_kept(c: SpecConn, o: SpecConn, k: PacketKind, b: Seq<u8>)
    requires
        arrived_kept(c.v_crx_spec(k), o.v_crx_spec(k)),
        v_crypto_starts(o, k, b),
    ensures
        v_crypto_starts(c, k, b),
{
    assert forall|p: nat| p < b.len() implies #[trigger] c.v_crx_spec(k).arrived().contains_key(p)
        && c.v_crx_spec(k).arrived()[p] == b[p as int] by {
        assert(o.v_crx_spec(k).arrived().contains_key(p));
    }
}

/// A connection step that keeps what arrived keeps the tie.
pub proof fn lemma_rx_kept(c: SpecConn, o: SpecConn, w: SpecHsWire, fed_i: u64, fed_h: u64)
    requires
        qsg_rx_ok(o, w, fed_i, fed_h),
        rx_kept(c, o),
    ensures
        qsg_rx_ok(c, w, fed_i, fed_h),
{
    reveal(qsg_rx_ok);
    lemma_starts_kept(c, o, PacketKind::Initial, w.rx_i);
    lemma_starts_kept(c, o, PacketKind::Handshake, w.rx_h);
    lemma_starts_kept(c, o, PacketKind::OneRtt, w.rx_1);
}

/// The bytes read at the end of what `b` holds of the stream are the ones that arrived next.
#[verifier::spinoff_prover]
proof fn lemma_starts_read(c: SpecConn, o: SpecConn, k: PacketKind, b: Seq<u8>, data: Seq<u8>)
    requires
        arrived_kept(c.v_crx_spec(k), o.v_crx_spec(k)),
        v_crypto_starts(o, k, b),
        o.v_crx_spec(k).wf(),
        data == v_crypto_read_bytes(o, k, data.len()),
        data.len() > 0 ==> o.v_crypto_base_spec(k) == b.len(),
        o.v_crypto_base_spec(k) + data.len() <= o.v_crypto_contiguous_spec(k),
    ensures
        v_crypto_starts(c, k, b + data),
{
    lemma_unfold_v_crypto_base_spec(o, k);
    lemma_unfold_v_crypto_contiguous_spec(o, k);
    lemma_unfold_v_crx_spec(o, k);
    lemma_unfold_v_crypto_frames(o, k);
    let s = o.v_crx_spec(k);
    let t = b + data;
    s.lemma_read_arrived(data.len());
    assert(v_crypto_starts(o, k, t)) by {
        assert forall|p: nat| p < t.len() implies #[trigger] o.v_crx_spec(k).arrived().contains_key(p)
            && o.v_crx_spec(k).arrived()[p] == t[p as int] by {
            if p < b.len() {
                assert(t[p as int] == b[p as int]);
            } else {
                assert(s.base_spec() <= p < s.base_spec() + data.len());
                assert(s.arrived().contains_key(p));
                assert(data[p - b.len()] == v_crypto_read_bytes(o, k, data.len())[p - s.base_spec()]);
                assert(t[p as int] == data[p - b.len()]);
            }
        }
    }
    lemma_starts_kept(c, o, k, t);
}

/// A CRYPTO read of `data` at `l`: the tie holds of the record once TLS is handed it.
#[verifier::spinoff_prover]
pub proof fn lemma_rx_read(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, max: u64, data: Seq<u8>)
    requires
        qsg_rx_ok(v0.h3s.conn, v0.tls.wire, v0.fed_i, v0.fed_h),
        qsg_fed_ok(v0.h3s.conn, v0.fed_i, v0.fed_h),
        conn_inv(v0.h3s.conn),
        conn_step_crypto_read(v0.h3s.conn, v1.h3s.conn, level_kind(l), max, Seq::empty(), data),
        v1.h3s.conn.v_crypto_kept_but(v0.h3s.conn, Some(level_kind(l))),
        v1.h3s.conn.v_phase_spec() == v0.h3s.conn.v_phase_spec(),
        !(v0.h3s.conn.v_phase_spec() is Open) ==> data.len() == 0,
        v1.fed_i == v0.fed_i + (if l is Initial { data.len() } else { 0 }),
        v1.fed_h == v0.fed_h + (if l is Handshake { data.len() } else { 0 }),
    ensures
        qsg_rx_ok(v1.h3s.conn, rx_owed(v0.tls.wire, l, data), v1.fed_i, v1.fed_h),
{
    let c = v1.h3s.conn;
    let o = v0.h3s.conn;
    let k = level_kind(l);
    let w = v0.tls.wire;
    reveal(qsg_rx_ok);
    reveal(qsg_fed_ok);
    lemma_unfold_v_crypto_kept_but(c, o, Some(k));
    lemma_rx_kept_bg(c, o, Some(k), 0);
    assert(o.v_crypto_base_spec(k) <= o.v_crypto_contiguous_spec(k));
    if o.v_phase_spec() is Open && !o.v_live(k) {
        assert(!(l is OneRtt) ==> v_crypto_drained(o, k));
    }
    let b = if l is Initial { w.rx_i } else if l is Handshake { w.rx_h } else { w.rx_1 };
    assert(o.v_crx_spec(k).wf());
    lemma_starts_read(c, o, k, b, data);
    if !(l is Initial) {
        lemma_starts_kept(c, o, PacketKind::Initial, w.rx_i);
    }
    if !(l is Handshake) {
        lemma_starts_kept(c, o, PacketKind::Handshake, w.rx_h);
    }
    if !(l is OneRtt) {
        lemma_starts_kept(c, o, PacketKind::OneRtt, w.rx_1);
    }
}

/// TLS's step on the bytes owed to it pays them.
pub proof fn lemma_rx_tls(c: SpecConn, t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>, fed_i: u64, fed_h: u64)
    requires
        qsg_rx_ok(c, rx_owed(t.wire, l, data), fed_i, fed_h),
        !(t.wire.out is Alert),
    ensures
        qsg_rx_ok(c, tls_next(t, l, data, rand).wire, fed_i, fed_h),
{
    reveal(qsg_rx_ok);
    lemma_next_rx(t, l, data, rand);
}

/// Nothing read, nothing owed.
pub proof fn lemma_rx_none(c: SpecConn, w: SpecHsWire, l: Level, data: Seq<u8>, fed_i: u64, fed_h: u64)
    requires
        qsg_rx_ok(c, rx_owed(w, l, data), fed_i, fed_h),
        data.len() == 0,
    ensures
        qsg_rx_ok(c, w, fed_i, fed_h),
{
    reveal(qsg_rx_ok);
    assert(w.rx_i + data =~= w.rx_i);
    assert(w.rx_h + data =~= w.rx_h);
    assert(w.rx_1 + data =~= w.rx_1);
}

} // verus!
