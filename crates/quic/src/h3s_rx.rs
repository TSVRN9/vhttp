//! `H3ServerG`'s pipeline calls (`receive`, `refeed`) and `transmit`: each is `ConnApi` calls under the datagram's
//! opening (`pipeline::receive_b`, `refeed_one_rtt_b` over any `ConnApi`), with G1 carried by `lemma_g1_step` and the
//! ghost streams `es` (rulings H34F-R5, H34F-R10). The datagram's opening is not charged (Q22-Q25, as `pipeline::receive_b`).
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

use crate::aead::KeyPair;
use crate::api::conn::ConnApi;
use crate::api::cost::*;
use crate::api_spec::conn_step::*;
#[allow(unused_imports)]
use crate::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::trans::{v_crypto_room, lemma_v_room_mono};
use crate::api_spec::h3s_compose::*;
use crate::cid::{eq_bytes, LOCAL_CID_LEN};
use crate::aead::SpecKeyPair;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::header::SpecHeader;
use crate::datagram::{OutDatagram, PathId, PlainPacket, MAX_DATAGRAM};
#[cfg(verus_keep_ghost)]
use crate::datagram::{plain_wf, SpecPlain};
use wire::varint::VARINT_MAX;
use crate::h3_server_api::*;
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use crate::h3_server_compose::{lemma_h3s_composes_receive, lemma_h3s_composes_refeed, lemma_h3s_composes_transmit};
use crate::h3s_g1::*;
use crate::h3s_pend::*;
use crate::h3s_glue::*;
use crate::header::*;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;
use crate::pipeline::{gate_keys, one_rtt_only};
use crate::protect::*;
use crate::conn::RAND_LEN;
use byteq::budget::{tick, Budget};
use h3::api::H3Api;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p4d_pipe::{lemma_pipe_rx, pipe_receive_rx};
#[cfg(verus_keep_ghost)]
use crate::api_spec::pipe_step::*;
#[cfg(verus_keep_ghost)]
use crate::crypto_count::*;
#[cfg(verus_keep_ghost)]
use crate::pipeline::rx_keys;

verus! {

/// Whether every packet of `rx`, and its error's header, has Destination Connection ID `dcid`.
fn all_to_g(rx: &Rx, dcid: &[u8]) -> (r: bool)
    ensures
        r == all_to_spec(rx@, dcid@),
{
    let mut i: usize = 0;
    while i < rx.packets.len()
        invariant
            i <= rx.packets.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] rx.packets@[j]).dcid@ == dcid@,
        decreases rx.packets.len() - i,
    {
        if !eq_bytes(rx.packets[i].dcid.as_slice(), dcid) {
            proof {
                assert(rx@.packets[i as int].dcid == rx.packets@[i as int].dcid@);
            }
            return false;
        }
        i += 1;
    }
    let r = match &rx.error {
        Some((_, h)) => eq_bytes(h.dcid.as_slice(), dcid),
        None => true,
    };
    proof {
        assert forall|j: int| 0 <= j < rx@.packets.len() implies (#[trigger] rx@.packets[j]).dcid == dcid@ by {
            assert(rx@.packets[j].dcid == rx.packets@[j].dcid@);
        }
    }
    r
}

/// The refeed that does nothing: the connection is not complete or not open, or the datagram has no header, or a
/// packet belongs to another connection ID.
proof fn lemma_refeed_skip(c: SpecConn, keys: Seq<Option<SpecKeyPair>>, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>)
    requires
        !c.v_live(PacketKind::OneRtt) || !(c.v_phase_spec() is Open) || rfc_header(d, LOCAL_CID_LEN as nat) is None
            || (rfc_header(d, LOCAL_CID_LEN as nat) matches Some(h) && !all_to_spec(
                rx_of(c, seq![None, None, keys[2]], d),
                header_dcid(h),
            )),
    ensures
        refeed_step(c, keys, d, path, now, rand, c),
{
    reveal(refeed_step);
}

/// The refeed that runs: `c` to `n` by `on_datagram` on the 1-RTT packets.
proof fn lemma_refeed_run(
    c: SpecConn,
    n: SpecConn,
    keys: Seq<Option<SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    h: SpecHeader,
)
    requires
        c.v_live(PacketKind::OneRtt),
        c.v_phase_spec() is Open,
        rfc_header(d, LOCAL_CID_LEN as nat) == Some(h),
        all_to_spec(rx_of(c, seq![None, None, keys[2]], d), header_dcid(h)),
        conn_step_on_datagram(
            c,
            n,
            path,
            again_len(c, path, d),
            rx_of(c, seq![None, None, keys[2]], d).packets,
            rx_of(c, seq![None, None, keys[2]], d).error,
            now,
            rand,
        ),
    ensures
        refeed_step(c, keys, d, path, now, rand, n),
{
    reveal(refeed_step);
}

/// `refeed_one_rtt`'s gate: a header only for a complete, open connection and a datagram that has one; and the cost of its
/// parse, which the caller pays.
pub(crate) fn refeed_gate<C: ConnApi>(conn: &C, d: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: (Option<Header>, Ghost<nat>))
    requires
        conn.wf(),
        old(b).n() >= 2 * x_conn(0),
    ensures
        final(b).asked() <= old(b).asked() + d@.len(),
        match r.0 {
            Some(h) => conn.view().v_live(PacketKind::OneRtt) && conn.view().v_phase_spec() is Open
                && rfc_header(d@, LOCAL_CID_LEN as nat) == Some(h@),
            None => !conn.view().v_live(PacketKind::OneRtt) || !(conn.view().v_phase_spec() is Open)
                || rfc_header(d@, LOCAL_CID_LEN as nat) is None,
        },
        old(b).n() - final(b).n() <= 2 * x_conn(0),
        r.1@ <= c_header(d@.len()),
{
    if !conn.handshake_complete(Tracked(b)) {
        return (None, Ghost(0));
    }
    let ph = conn.phase(Tracked(b));
    if !matches!(ph, Phase::Open) {
        return (None, Ghost(0));
    }
    proof {
        lemma_header_bounds(d@);
    }
    let r = parse_header(d, LOCAL_CID_LEN);
    proof {
        b.ask(header_used(d@, r.0));
    }
    r
}

/// The datagram opened for a refeed: only the 1-RTT key (`refeed_one_rtt`'s `k1`).
fn open_one_rtt<C: ConnApi>(conn: &C, d: &[u8], keys: &[Option<KeyPair>; 3], Tracked(b): Tracked<&mut Budget>) -> (rx: Rx)
    requires
        conn.wf(),
        // five conn reads, and the datagram's opening (AEAD-COST)
        old(b).n() >= 5 * x_conn(0) + x_open_datagram(d@.len()),
    ensures
        sized() ==> final(b).asked() <= old(b).asked() + m_open(d@.len()),
        rx@ == rx_of(conn.view(), seq![None, None, keys.deep_view()[2]], d@),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        old(b).n() - final(b).n() <= 5 * x_conn(0) + x_open_datagram(d@.len()),
{
    let k1 = one_rtt_only(keys);
    open_gen(conn, d, &k1, Tracked(b))
}

/// `pipeline::open_for` over `ConnApi`: the datagram opened for the connection, its 1-RTT keys gated on `gate`.
fn open_gen<C: ConnApi>(conn: &C, d: &[u8], keys: &[Option<&KeyPair>; 3], Tracked(b): Tracked<&mut Budget>) -> (rx: Rx)
    requires
        conn.wf(),
        // five conn reads, and the datagram's opening (AEAD-COST)
        old(b).n() >= 5 * x_conn(0) + x_open_datagram(d@.len()),
    ensures
        sized() ==> final(b).asked() <= old(b).asked() + m_open(d@.len()),
        rx@ == rx_of(conn.view(), keys.deep_view(), d@),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        old(b).n() - final(b).n() <= 5 * x_conn(0) + x_open_datagram(d@.len()),
{
    hide(rfc_open_datagram);
    let largest = [
        conn.largest_pn(PacketKind::Initial, Tracked(b)),
        conn.largest_pn(PacketKind::Handshake, Tracked(b)),
        conn.largest_pn(PacketKind::OneRtt, Tracked(b)),
    ];
    let complete = conn.handshake_complete(Tracked(b));
    let ph = conn.phase(Tracked(b));
    let open = matches!(ph, Phase::Open);
    let gk = gate_keys(keys, complete && open);
    let rx = open_datagram_b(d, &gk, &largest, Tracked(b));
    proof {
        assert(largest@ =~= largest3(conn.view()));
    }
    rx
}

/// The opened packets fit the connection's CRYPTO room and `on_datagram`'s cost for a `d`-byte datagram.
pub(crate) proof fn lemma_rx_fits(c: SpecConn, ps: Seq<SpecPlain>, d: nat)
    requires
        plains_load(ps) <= d,
        plains_crypto(ps) <= d,
        d > crate::aead::MAX_UDP_PAYLOAD ==> plains_crypto(ps) == 0,
        v_crypto_room(c, crate::aead::MAX_UDP_PAYLOAD as nat),
    ensures
        v_crypto_room(c, plains_crypto(ps)),
        x_conn(plains_load(ps)) <= x_conn(d),
{
    lemma_conn_cost_values();
    lemma_v_room_mono(c, crate::aead::MAX_UDP_PAYLOAD as nat, plains_crypto(ps));
    assert(0x4_0000 * plains_load(ps) <= 0x4_0000 * d) by (nonlinear_arith)
        requires
            plains_load(ps) <= d,
    ;
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    /// The packets of a datagram of `len` bytes to the connection.
    #[verifier::spinoff_prover]
    fn rx_packets(
        &mut self,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            forall|i: int| 0 <= i < packets.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
            v_crypto_room(old(self).view().conn, plains_crypto(plains_view(packets@))),
            old(b).n() >= x_conn(plains_load(plains_view(packets@))),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_datagram(plains_load(plains_view(packets@))),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_on_datagram(old(self).view().conn, final(self).view().conn, path, len, plains_view(packets@), error_view(error), now, rand@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(plains_load(plains_view(packets@))),
    {
        let ghost c0 = self.conn.view();
        self.conn.on_datagram(path, len, packets, error, now, rand, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    /// A datagram's reset tail to `on_reset_candidate` (`receive_rx`'s second step, apart for the rlimit).
    fn reset_rx(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_conn(0),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_small(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            conn_step_on_reset_candidate(old(self).view().conn, final(self).view().conn, tail@, now),
            conn_reset_at(old(self).view().conn, final(self).view().conn, tail@, path),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(0),
    {
        let ghost c0 = self.conn.view();
        self.conn.on_reset_candidate(tail, path, now, Tracked(b));
        proof {
            self.conn.lemma_wf();
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
    }

    /// `receive` after the opening: the opened datagram `rx` to `on_datagram`, its reset tail to `on_reset_candidate`.
    pub(crate) fn receive_rx(
        &mut self,
        rx: Rx,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
            rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
            v_crypto_room(old(self).view().conn, plains_crypto(rx@.packets)),
            old(b).n() >= x_conn(plains_load(rx@.packets)) + x_conn(0),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_datagram(plains_load(rx@.packets)) + m_c_small(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            pipe_receive_rx(old(self).view().conn, rx@, d@, path, now, rand@, final(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(plains_load(rx@.packets)) + x_conn(0),
    {
        let ghost c0 = self.conn.view();
        let ghost rxv = rx@;
        let Rx { packets, error, reset_tail } = rx;
        proof {
            assert(plains_view(packets@) == rxv.packets);
        }
        self.rx_packets(packets, error, d.len(), path, now, rand, Tracked(b));
        let ghost c1 = self.conn.view();
        if let Some(tail) = reset_tail {
            self.reset_rx(&tail, path, now, Tracked(b));
        }
        proof {
            assert(pipe_mid(c0, rxv, d@, path, now, rand@, c1, self.conn.view()));
        }
    }

    /// `refeed` after the opening: the opened 1-RTT packets to `on_datagram` when all are to `first`, `len` bytes counted.
    pub(crate) fn refeed_rx(
        &mut self,
        rx: Rx,
        first: &[u8],
        len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
            rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
            v_crypto_room(old(self).view().conn, plains_crypto(rx@.packets)),
            old(b).n() >= x_conn(plains_load(rx@.packets)),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_datagram(plains_load(rx@.packets)),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            all_to_spec(rx@, first@) ==> conn_step_on_datagram(
                old(self).view().conn,
                final(self).view().conn,
                path,
                len,
                rx@.packets,
                rx@.error,
                now,
                rand@,
            ),
            !all_to_spec(rx@, first@) ==> final(self).view().conn == old(self).view().conn,
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(plains_load(rx@.packets)),
    {
        if all_to_g(&rx, first) {
            let ghost rxv = rx@;
            let Rx { packets, error, .. } = rx;
            proof {
                assert(plains_view(packets@) == rxv.packets);
            }
            self.rx_packets(packets, error, len, path, now, rand, Tracked(b));
        }
    }

    pub fn receive(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            v_crypto_room(old(self).view().conn, crate::aead::MAX_UDP_PAYLOAD as nat),
            old(b).n() >= x_h3s_bytes(d@.len() as nat, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len()),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            h3s_step_receive(old(self).view(), keys.deep_view(), d@, path, now, rand@, final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(d@.len() as nat, old(self).mem_len()),
    {
        proof {
            lemma_conn_cost_values();
            lemma_h3s_cost_values();
        }
        let ghost v0 = self.view();
        let rx = open_gen(&self.conn, d, &lend_keys(keys), Tracked(b));
        let ghost c0 = self.conn.view();
        proof {
            let ks = rx_keys(keys.deep_view(), opens_1rtt(c0));
            lemma_open_datagram_load(d@, ks, largest3(c0));
            lemma_open_datagram_crypto(d@, ks, largest3(c0));
            reveal(rx_of);
            lemma_load_le(plains_load(rx@.packets), d@.len());
            lemma_rx_fits(c0, rx@.packets, d@.len() as nat);
        }
        self.receive_rx(rx, d, path, now, rand, Tracked(b));
        proof {
            lemma_pipe_rx(c0, keys.deep_view(), d@, path, now, rand@, self.conn.view());
            lemma_h3s_composes_receive(v0, keys.deep_view(), d@, path, now, rand@, self.view());
        }
    }

    pub fn transmit(&mut self, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<OutDatagram>)
        requires
            old(self).wf(),
            old(b).n() >= x_h3s_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_transmit(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            h3s_step_transmit(old(self).view(), final(self).view(), now, h3s_out_view(r)),
            old(b).n() - final(b).n() <= x_h3s_bytes(MAX_DATAGRAM as nat, old(self).mem_len()),
            r matches Some(d) ==> d@.packets.len() <= 3,
    {
        proof {
            lemma_conn_le_glue(MAX_DATAGRAM as nat, old(self).mem_len());
        }
        let ghost v0 = self.view();
        let ghost c0 = self.conn.view();
        let r = self.conn.poll_transmit(now, Tracked(b));
        proof {
            self.conn.lemma_wf();
            crate::h3s_resets::lemma_resets_sent(c0, self.conn.view(), now, h3s_out_view(r));
            lemma_rx_step_of(c0, self.conn.view());
            lemma_g_step(c0, self.conn.view(), self.h3.view(), self.es@, self.pend.view());
            crate::h3s_rejects::lemma_rejects_held(c0, self.h3.view(), self.emitted@.to, self.heard@, self.turned@);
            lemma_h3s_composes_transmit(v0, self.view(), now, h3s_out_view(r));
        }
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
        r
    }

    /// The bytes that a second reading of `d` counts on `path` (`again_len`).
    pub(crate) fn again_len_b(&self, d: &[u8], path: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: usize)
        requires
            self.wf(),
            old(b).n() >= x_conn(0),
        ensures
            final(b).asked() <= old(b).asked(),
            r == again_len(self.view().conn, path, d@),
            old(b).n() - final(b).n() <= x_conn(0),
    {
        proof {
            lemma_again_len(self.view().conn, path, d@);
        }
        if self.conn.path_state(path, Tracked(b)).is_some() {
            0
        } else {
            d.len()
        }
    }

    #[verifier::spinoff_prover]
    pub fn refeed(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            v_crypto_room(old(self).view().conn, crate::aead::MAX_UDP_PAYLOAD as nat),
            old(b).n() >= x_h3s_bytes(d@.len() as nat, old(self).mem_len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len()),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            h3s_step_refeed(old(self).view(), keys.deep_view(), d@, path, now, rand@, final(self).view()),
            old(b).n() - final(b).n() <= x_h3s_bytes(d@.len() as nat, old(self).mem_len()),
    {
        proof {
            lemma_conn_cost_values();
            lemma_h3s_cost_values();
            assert(c_h3s_byte() * (d@.len() as nat + 1) == 0x10_0000 * d@.len() + 0x10_0000) by (nonlinear_arith)
                requires
                    c_h3s_byte() == 0x10_0000,
            ;
        }
        let ghost v0 = self.view();
        let (hdr, Ghost(w)) = refeed_gate(&self.conn, d, Tracked(b));
        // the header's parse, `c_header(d)`
        tick(Tracked(b), 24);
        if d.len() > 0 {
            tick(Tracked(b), d.len() as u64);
        }
        assert(w <= d.len() + 24);
        let hdr = match hdr {
            Some(h) => h,
            None => {
                proof {
                    lemma_refeed_skip(v0.conn, keys.deep_view(), d@, path, now, rand@);
                    lemma_h3s_composes_refeed(v0, keys.deep_view(), d@, path, now, rand@, self.view());
                }
                return;
            },
        };
        let first = match &hdr {
            Header::Long { dcid, .. } => dcid,
            Header::Short { dcid, .. } => dcid,
            Header::UnsupportedVersion { dcid, .. } => dcid,
        };
        let ghost h = hdr@;
        proof {
            assert(first@ == header_dcid(h));
        }
        let rx = open_one_rtt(&self.conn, d, keys, Tracked(b));
        let ghost c0 = self.conn.view();
        let ghost rxv = rx@;
        proof {
            let ks = rx_keys(seq![None, None, keys.deep_view()[2]], opens_1rtt(c0));
            lemma_open_datagram_load(d@, ks, largest3(c0));
            lemma_open_datagram_crypto(d@, ks, largest3(c0));
            reveal(rx_of);
            lemma_load_le(plains_load(rxv.packets), d@.len());
            lemma_rx_fits(c0, rxv.packets, d@.len() as nat);
        }
        let len = self.again_len_b(d, path, Tracked(b));
        self.refeed_rx(rx, first.as_slice(), len, path, now, rand, Tracked(b));
        proof {
            if all_to_spec(rxv, header_dcid(h)) {
                lemma_refeed_run(c0, self.conn.view(), keys.deep_view(), d@, path, now, rand@, h);
            } else {
                lemma_refeed_skip(c0, keys.deep_view(), d@, path, now, rand@);
            }
            lemma_h3s_composes_refeed(v0, keys.deep_view(), d@, path, now, rand@, self.view());
        }
    }
}

} // verus!
