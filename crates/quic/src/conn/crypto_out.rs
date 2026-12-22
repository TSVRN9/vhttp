//! What CRYPTO frames carry (RFC 9001 §4.1.3, RFC 9000 §19.6): a packet of a level holds bytes TLS wrote for that level, at
//! their offsets in its stream, and nothing else. `transmit_ok` states it of every datagram.
use super::*;
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;

verus! {

/// Every CRYPTO frame of `sf` is a piece of `w`, the bytes its level's stream was written.
pub open spec fn crypto_in(sf: Seq<SpecFrame>, w: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < sf.len() ==> (#[trigger] sf[i] matches SpecFrame::Crypto { offset, data } ==> {
        &&& offset + data.len() <= w.len()
        &&& data == w.subrange(offset as int, offset + data.len())
    })
}

/// The bytes level `k`'s CRYPTO stream was written, of `wi` and `wh`; 1-RTT's none.
pub open spec fn written_at(wi: Seq<u8>, wh: Seq<u8>, k: PacketKind) -> Seq<u8> {
    match k {
        PacketKind::Initial => wi,
        PacketKind::Handshake => wh,
        PacketKind::OneRtt => Seq::empty(),
    }
}

/// Every CRYPTO frame of every datagram of `log` is a piece of its packet's own level.
#[verifier::opaque]
pub open spec fn crypto_log_ok(log: Seq<SpecOutDatagram>, wi: Seq<u8>, wh: Seq<u8>) -> bool {
    forall|i: int, j: int| 0 <= i < log.len() && 0 <= j < log[i].packets.len() ==> crypto_in(
        (#[trigger] log[i].packets[j]).frames,
        written_at(wi, wh, log[i].packets[j].kind),
    )
}

/// Every CRYPTO frame the connection ever sent carries bytes TLS wrote for the packet's own level, at their offsets: data
/// of an earlier level is retransmitted at that level only (RFC 9001 §4, §4.9), whatever keys TLS has given since.
pub open spec fn crypto_carried(v: SpecConn) -> bool {
    crypto_log_ok(v.v_out_log(), v.crypto.ctx_i.all_written(), v.crypto.ctx_h.all_written())
}

/// `crypto_carried` over a step. Transitive by its form.
pub open spec fn crypto_step(o: SpecConn, n: SpecConn) -> bool {
    crypto_carried(o) ==> crypto_carried(n)
}

pub proof fn lemma_crypto_log_empty(wi: Seq<u8>, wh: Seq<u8>)
    ensures
        crypto_log_ok(Seq::empty(), wi, wh),
{
    reveal(crypto_log_ok);
}

/// TLS writes more: what was sent stays a piece of it.
pub(super) proof fn lemma_crypto_log_written(log: Seq<SpecOutDatagram>, wi: Seq<u8>, wh: Seq<u8>, xi: Seq<u8>, xh: Seq<u8>)
    requires
        crypto_log_ok(log, wi, wh),
    ensures
        crypto_log_ok(log, wi + xi, wh + xh),
{
    reveal(crypto_log_ok);
    assert forall|i: int, j: int| 0 <= i < log.len() && 0 <= j < log[i].packets.len() implies crypto_in(
        (#[trigger] log[i].packets[j]).frames, written_at(wi + xi, wh + xh, log[i].packets[j].kind)) by {
        let p = log[i].packets[j];
        let (w, w2) = (written_at(wi, wh, p.kind), written_at(wi + xi, wh + xh, p.kind));
        assert(crypto_in(p.frames, w));
        assert forall|m: int| 0 <= m < p.frames.len() implies (#[trigger] p.frames[m] matches SpecFrame::Crypto { offset, data }
            ==> offset + data.len() <= w2.len() && data == w2.subrange(offset as int, offset + data.len())) by {
            if let SpecFrame::Crypto { offset, data } = p.frames[m] {
                assert(w2.subrange(offset as int, offset + data.len()) =~= w.subrange(offset as int, offset + data.len()));
            }
        }
    }
}

/// One datagram more.
pub(super) proof fn lemma_crypto_log_push(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, wi: Seq<u8>, wh: Seq<u8>)
    requires
        crypto_log_ok(log, wi, wh),
        forall|j: int| 0 <= j < d.packets.len() ==> crypto_in((#[trigger] d.packets[j]).frames, written_at(wi, wh, d.packets[j].kind)),
    ensures
        crypto_log_ok(log.push(d), wi, wh),
{
    reveal(crypto_log_ok);
    let l2 = log.push(d);
    assert forall|i: int, j: int| 0 <= i < l2.len() && 0 <= j < l2[i].packets.len() implies crypto_in(
        (#[trigger] l2[i].packets[j]).frames, written_at(wi, wh, l2[i].packets[j].kind)) by {
        if i < log.len() {
            assert(l2[i] == log[i]);
            assert(crypto_in(log[i].packets[j].frames, written_at(wi, wh, log[i].packets[j].kind)));
        }
    }
}

impl Connection {
    /// The log and TLS's bytes as they were.
    pub(super) proof fn lemma_crypto_step_same(o: Connection, c: Connection)
        requires
            c.written_same(o),
            c.out_log() == o.out_log(),
        ensures
            crypto_step(o.view_spec(), c.view_spec()),
    {
        super::bridge::lemma_bridge_out_log();
    }

    /// `crypto_write`.
    pub(super) proof fn lemma_crypto_step_write(o: Connection, c: Connection, level: PacketKind, data: &[u8])
        requires
            Connection::crypto_write_ensures(o, c, level, data),
        ensures
            crypto_step(o.view_spec(), c.view_spec()),
    {
        super::bridge::lemma_bridge_out_log();
        let (wi, wh) = (o.ctx_i.all_written(), o.ctx_h.all_written());
        assert(o.crypto_written_spec(PacketKind::Initial) == wi && o.crypto_written_spec(PacketKind::Handshake) == wh);
        assert(c.crypto_written_spec(PacketKind::Initial) == c.ctx_i.all_written());
        assert(c.crypto_written_spec(PacketKind::Handshake) == c.ctx_h.all_written());
        if crypto_carried(o.view_spec()) {
            let e = Seq::<u8>::empty();
            assert(wi + e =~= wi && wh + e =~= wh);
            lemma_crypto_log_written(o.out_log(), wi, wh, data@, e);
            lemma_crypto_log_written(o.out_log(), wi, wh, e, data@);
        }
    }

    /// `poll_transmit`.
    pub(super) proof fn lemma_crypto_step_transmit(o: Connection, c: Connection, now: u64, r: Option<OutDatagram>)
        requires
            Connection::poll_transmit_ensures(o, c, now, r),
            c.written_same(o),
        ensures
            crypto_step(o.view_spec(), c.view_spec()),
    {
        super::bridge::lemma_bridge_out_log();
        let (wi, wh) = (o.ctx_i.all_written(), o.ctx_h.all_written());
        if crypto_carried(o.view_spec()) && r is Some {
            let d = r->Some_0@;
            assert forall|j: int| 0 <= j < d.packets.len() implies crypto_in((#[trigger] d.packets[j]).frames,
                written_at(wi, wh, d.packets[j].kind)) by {
                assert(crypto_in(d.packets[j].frames, o.crypto_written_spec(d.packets[j].kind)));
            }
            lemma_crypto_log_push(o.out_log(), d, wi, wh);
        }
    }

    /// TLS wrote nothing between `o` and `self`.
    pub(super) open(super) spec fn written_same(&self, o: Connection) -> bool {
        &&& self.ctx_i.all_written() == o.ctx_i.all_written()
        &&& self.ctx_h.all_written() == o.ctx_h.all_written()
    }

    /// `sf` in a packet of space `k`: the CRYPTO frames are that level's bytes.
    pub(super) open(super) spec fn crypto_sent_ok(&self, sf: Seq<SpecFrame>, k: PacketKind) -> bool {
        crypto_in(sf, self.crypto_written_spec(k))
    }

    pub(super) proof fn lemma_written_same(&self, o: Connection)
        requires
            self.written_same(o),
        ensures
            forall|k: PacketKind| #[trigger] self.crypto_written_spec(k) == o.crypto_written_spec(k),
    {
    }
}

/// Frames after `a` that are no CRYPTO frame.
pub(super) proof fn lemma_crypto_in_extends(a: Seq<SpecFrame>, b: Seq<SpecFrame>, w: Seq<u8>)
    requires
        crypto_in(a, w),
        extends(a, b),
        forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Crypto),
    ensures
        crypto_in(b, w),
{
    assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i] matches SpecFrame::Crypto { offset, data } ==> offset
        + data.len() <= w.len() && data == w.subrange(offset as int, offset + data.len())) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        }
    }
}

} // verus!
