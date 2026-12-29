//! `impl H3sKpApi for H3ServerG<C, H>` (fill P4D-H3SKP): the glue's pipeline with the 1-RTT key phase (RFC 9001 §6).
//! `receive_kp` and `refeed_kp` are h3s_rx.rs's `receive` and `refeed` with the datagram opened by
//! `protect_kp::open_datagram_kp_b`; the connection's half (`receive_rx`, `refeed_rx`) is shared.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::aead::SpecKeyPair;
use crate::aead::{KeyPair, PacketKeys};
use crate::api::conn::ConnApi;
use crate::api::cost::*;
use crate::api::p4d::*;
use crate::api_spec::conn_step::*;
use crate::api_spec::conn_vocab::*;
use crate::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::SpecH3Server;
use crate::api_spec::p4d::*;
use crate::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]
use crate::cid::LOCAL_CID_LEN;
use crate::conn::RAND_LEN;
#[cfg(verus_keep_ghost)]
use crate::crypto_count::{plains_crypto, plains_load};
#[cfg(verus_keep_ghost)]
use crate::datagram::plain_wf;
use crate::datagram::{OutDatagram, PathId};
use crate::h3_server_api::*;
use crate::h3s_glue::*;
#[cfg(verus_keep_ghost)]
use crate::h3s_rx::lemma_rx_fits;
use crate::h3s_rx::refeed_gate;
use crate::header::*;
use crate::key_phase::KeyPhase;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::api_spec::pipe_step::*;
use crate::pipeline::{gate_keys, one_rtt_only};
#[cfg(verus_keep_ghost)]
use crate::pipeline::rx_keys;
use crate::protect::*;
use crate::protect_kp::{open_datagram_kp_b, protect_datagram_kp_b};
use crate::tp::TransportParams;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use h3::api::H3Api;
use wire::varint::VARINT_MAX;

verus! {

/// `h3s_rx::open_gen` with the key phase: the datagram opened for the connection (`rx_of_kp`).
fn open_gen_kp<C: ConnKpApi>(
    conn: &C,
    d: &[u8],
    keys: &[Option<&KeyPair>; 3],
    kp: &mut Option<KeyPhase>,
    f: &mut u64,
    nn: &KeyPair,
    now: u64,
    Tracked(b): Tracked<&mut Budget>,
) -> (rx: Rx)
    requires
        conn.wf(),
        opt_kp_wf(*old(kp)),
        opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, nn@),
        // six conn reads, and the datagram's opening (AEAD-COST)
        old(b).n() >= 6 * x_conn(0) + x_open_datagram(d@.len()),
    ensures
        sized() ==> final(b).asked() <= old(b).asked() + m_open(d@.len()),
        opt_kp_wf(*final(kp)),
        (rx@, opt_kp_view(*final(kp)), *final(f) as nat) == rx_of_kp(
            conn.view(),
            keys.deep_view(),
            opt_kp_view(*old(kp)),
            *old(f) as nat,
            nn@,
            d@,
            now,
        ),
        plains_load(rx@.packets) <= d@.len(),
        plains_crypto(rx@.packets) <= d@.len(),
        d@.len() > crate::aead::MAX_UDP_PAYLOAD ==> plains_crypto(rx@.packets) == 0,
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        old(b).n() - final(b).n() <= 6 * x_conn(0) + x_open_datagram(d@.len()),
{
    hide(rfc_open_datagram_kp);
    let ghost kp0 = opt_kp_view(*kp);
    let ghost f0 = *f as nat;
    let largest = [
        conn.largest_pn(PacketKind::Initial, Tracked(b)),
        conn.largest_pn(PacketKind::Handshake, Tracked(b)),
        conn.largest_pn(PacketKind::OneRtt, Tracked(b)),
    ];
    let complete = conn.handshake_complete(Tracked(b));
    let ph = conn.phase(Tracked(b));
    let open = matches!(ph, Phase::Open);
    let pto = conn.pto(Tracked(b));
    let gk = gate_keys(keys, complete && open);
    let rx = open_datagram_kp_b(d, &gk, kp, f, &largest, nn, now, pto, Tracked(b));
    proof {
        assert(largest@ =~= largest3(conn.view()));
        lemma_open_datagram_kp_load(d@, gk.deep_view(), kp0, f0, largest@, nn@, now, pto);
        lemma_open_datagram_kp_crypto(d@, gk.deep_view(), kp0, f0, largest@, nn@, now, pto);
    }
    rx
}

/// `refeed_kp`'s step, from the gate, the opening and `refeed_rx`.
#[verifier::spinoff_prover]
proof fn lemma_refed(
    v0: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    kp: Option<SpecKeyPhase>,
    f: nat,
    nn: SpecKeyPair,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    v1: SpecH3Server,
    kp1: Option<SpecKeyPhase>,
    f1: nat,
    rx: SpecRx,
    h: SpecHeader,
)
    requires
        rfc_header(d, LOCAL_CID_LEN as nat) == Some(h),
        v0.conn.v_live(PacketKind::OneRtt) && v0.conn.v_phase_spec() is Open,
        (rx, kp1, f1) == rx_of_kp(v0.conn, seq![None, None, keys[2]], kp, f, nn, d, now),
        all_to_spec(rx, header_dcid(h)) ==> conn_step_on_datagram(v0.conn, v1.conn, path, crate::api_spec::pipe_step::again_len(v0.conn, path, d), rx.packets, rx.error, now, rand),
        !all_to_spec(rx, header_dcid(h)) ==> v1.conn == v0.conn,
        h3s_conn_only(v0, v1),
    ensures
        h3s_step_refeed_kp(v0, keys, kp, f, nn, d, path, now, rand, v1, kp1, f1),
{
    reveal(h3s_step_refeed_kp);
}

/// The accepting datagram opened once (Initial keys only, nothing received before) with its authentication failures
/// (`accept_failed`): the walk with no key phase, which reads neither `nn` nor the times
/// (`lemma_open_datagram_kp_none_eq`).
#[verifier::spinoff_prover]
pub(crate) fn open_accept(d: &[u8], keys: &[Option<KeyPair>; 3], Tracked(b): Tracked<&mut Budget>) -> (r: (Rx, u64))
    requires
        d@.len() <= crate::aead::MAX_UDP_PAYLOAD,
        old(b).n() >= x_open_work(d@.len()),
    ensures
        sized() ==> final(b).asked() <= old(b).asked() + m_open(d@.len()),
        r.0@ == rfc_open_datagram(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]),
        r.1 as nat == accept_failed(d@, keys.deep_view()),
        forall|i: int| 0 <= i < r.0.packets.len() ==> plain_wf(#[trigger] r.0.packets@[i]@),
        r.0.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        old(b).n() - final(b).n() <= x_open_datagram(d@.len()),
        old(b).n() - final(b).n() <= x_open_work(d@.len()),
{
    hide(rfc_open_datagram_kp);
    hide(rfc_open_datagram);
    let z = PacketKeys { key: [0; 16], iv: [0; 12], hp: [0; 16] };
    let nn = KeyPair { rx: z, tx: z };
    let gk = gate_keys(&lend_keys(keys), false);
    let largest: [Option<u64>; 3] = [None, None, None];
    let mut kp: Option<KeyPhase> = None;
    let mut f: u64 = 0;
    let rx = open_datagram_kp_b(d, &gk, &mut kp, &mut f, &largest, &nn, 0, 0, Tracked(b));
    proof {
        reveal(accept_failed);
        assert(largest@ =~= seq![None, None, None]);
        lemma_open_datagram_kp_none(d@, gk.deep_view(), 0, largest@, nn@, 0, 0);
        lemma_open_datagram_kp_none_eq(d@, gk.deep_view(), 0, largest@, nn@, 0, 0, keys.deep_view()[0]->Some_0, 0, 0);
    }
    (rx, f)
}

impl<C: ConnKpApi, H: H3Api> H3sKpApi for H3ServerG<C, H> {
    fn accept_kp(
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        tp: &TransportParams,
        keys: &[Option<KeyPair>; 3],
        Tracked(b): Tracked<&mut Budget>,
    ) -> (r: Option<(Self, u64)>) {
        H3ServerG::<C, H>::accept(d, path, now, rand, tp, keys, Tracked(b))
    }

    fn receive_kp(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        kp: &mut Option<KeyPhase>,
        f: &mut u64,
        nn: &KeyPair,
        Tracked(b): Tracked<&mut Budget>,
    ) {
        proof {
            lemma_conn_cost_values();
            lemma_h3s_cost_values();
        }
        let ghost c0 = self.conn.view();
        let rx = open_gen_kp(&self.conn, d, &lend_keys(keys), kp, f, nn, now, Tracked(b));
        proof {
            lemma_load_le(plains_load(rx@.packets), d@.len());
            lemma_rx_fits(c0, rx@.packets, d@.len() as nat);
        }
        self.receive_rx(rx, d, path, now, rand, Tracked(b));
        proof {
            reveal(h3s_step_receive_kp);
        }
    }

    fn refeed_kp(
        &mut self,
        d: &[u8],
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        keys: &[Option<KeyPair>; 3],
        kp: &mut Option<KeyPhase>,
        f: &mut u64,
        nn: &KeyPair,
        Tracked(b): Tracked<&mut Budget>,
    ) {
        proof {
            lemma_conn_cost_values();
            lemma_h3s_cost_values();
            assert(c_h3s_byte() * (d@.len() as nat + 1) == 0x10_0000 * d@.len() + 0x10_0000) by (nonlinear_arith)
                requires
                    c_h3s_byte() == 0x10_0000,
            ;
        }
        let ghost c0 = self.conn.view();
        let ghost v0 = self.view();
        let ghost (kp0, f0) = (opt_kp_view(*kp), *f as nat);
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
                    reveal(h3s_step_refeed_kp);
                }
                return;
            },
        };
        let first = match &hdr {
            Header::Long { dcid, .. } => dcid,
            Header::Short { dcid, .. } => dcid,
            Header::UnsupportedVersion { dcid, .. } => dcid,
        };
        proof {
            assert(first@ == header_dcid(hdr@));
        }
        let k1 = one_rtt_only(keys);
        let rx = open_gen_kp(&self.conn, d, &k1, kp, f, nn, now, Tracked(b));
        proof {
            lemma_load_le(plains_load(rx@.packets), d@.len());
            lemma_rx_fits(c0, rx@.packets, d@.len() as nat);
        }
        let len = self.again_len_b(d, path, Tracked(b));
        let ghost rxv = rx@;
        self.refeed_rx(rx, first.as_slice(), len, path, now, rand, Tracked(b));
        proof {
            assert(k1.deep_view() == seq![None, None, keys.deep_view()[2]]);
            lemma_refed(v0, keys.deep_view(), kp0, f0, nn@, d@, path, now, rand@, self.view(), opt_kp_view(*kp), *f as nat, rxv, hdr@);
        }
    }

    fn protect_kp(
        d: &OutDatagram,
        keys: &[Option<KeyPair>; 3],
        kp: &mut Option<KeyPhase>,
        out: &mut CapVec<u8>,
        Tracked(b): Tracked<&mut Budget>,
    ) {
        protect_datagram_kp_b(d, keys, kp, out, Tracked(b))
    }

    fn table_stuck(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        proof {
            lemma_conn_cost_values();
            lemma_h3s_cost_values();
        }
        self.conn.table_stuck(Tracked(b))
    }

    fn kp_inputs(&self, Tracked(b): Tracked<&mut Budget>) -> (r: (bool, Option<u64>, u64)) {
        proof {
            lemma_conn_cost_values();
            lemma_h3s_cost_values();
        }
        let live = self.conn.handshake_complete(Tracked(b));
        let acked = self.conn.largest_acked_1rtt(Tracked(b));
        (live, acked, self.conn.pto(Tracked(b)))
    }
}

} // verus!
