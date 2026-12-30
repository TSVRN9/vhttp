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
use crate::api_spec::p4d_pipe::*;
use crate::api_spec::p4d::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::passes::*;
#[cfg(verus_keep_ghost)]
use crate::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use crate::api::p4d::*;
use crate::aead::PacketKeys;
use crate::key_phase::KeyPhase;
use crate::passes::*;
use crate::protect_kp::{open_datagram_kp_b, RxArgs};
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
    open_gen(conn, d, &k1, Tracked(b)).0
}

/// `open_datagram_b`, asking only for what it walks, so that the further passes over the datagram may ask for the rest.
#[verifier::spinoff_prover]
pub(crate) fn open_none(d: &[u8], gk: &[Option<&KeyPair>; 3], largest: &[Option<u64>; 3], Tracked(b): Tracked<&mut Budget>) -> (rx: Rx)
    requires
        old(b).n() >= x_open_datagram(d@.len()),
    ensures
        sized() ==> final(b).asked() + 250 * (d@.len() - rx.end) <= old(b).asked() + m_open(d@.len()),
        first_ok(d@, rx@),
        rx@ == rfc_open_datagram(d@, gk.deep_view(), largest@),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        old(b).n() - final(b).n() <= x_open_datagram(d@.len()),
        old(b).n() - final(b).n() <= crate::protect::x_open_work(d@.len()),
{
    hide(rfc_open_datagram);
    hide(rfc_open_datagram_kp);
    hide(first_ok);
    proof {
        lemma_first_none(d@, gk.deep_view(), largest@);
    }
    if d.len() > crate::aead::MAX_UDP_PAYLOAD {
        let rx = open_datagram_b(d, gk, largest, Tracked(b));
        proof {
            reveal(first_ok);
        }
        return rx;
    }
    let z = PacketKeys { key: [0; 16], iv: [0; 12], hp: [0; 16] };
    // Not read: there is no key phase.
    let nn = KeyPair { rx: z, tx: z };
    let mut kp: Option<KeyPhase> = None;
    let mut f: u64 = 0;
    let rx = open_datagram_kp_b(d, gk, &mut kp, &mut f, largest, &nn, 0, 0, Tracked(b));
    proof {
        crate::api_spec::p4d_pipe::lemma_open_datagram_kp_none(d@, gk.deep_view(), 0, largest@, nn@, 0, 0);
    }
    rx
}

/// `pipeline::open_for` over `ConnApi`: the datagram opened for the connection, its 1-RTT keys gated on `opens_1rtt`; and those keys and the packet
/// numbers it was opened with.
#[verifier::spinoff_prover]
fn open_gen<'a, C: ConnApi>(conn: &C, d: &[u8], keys: &[Option<&'a KeyPair>; 3], Tracked(b): Tracked<&mut Budget>) -> (r: (Rx, [Option<&'a KeyPair>; 3], [Option<u64>; 3]))
    requires
        conn.wf(),
        // five conn reads, and the datagram's opening (AEAD-COST)
        old(b).n() >= 5 * x_conn(0) + x_open_datagram(d@.len()),
    ensures
        // What is left is for the further passes over the datagram.
        sized() ==> final(b).asked() + 250 * (d@.len() - r.0.end) <= old(b).asked() + m_open(d@.len()),
        first_ok(d@, r.0@),
        r.0@ == rx_of(conn.view(), keys.deep_view(), d@),
        r.1.deep_view() == rx_keys(keys.deep_view(), opens_1rtt(conn.view())),
        r.2@ == largest3(conn.view()),
        forall|i: int| 0 <= i < r.0.packets.len() ==> plain_wf(#[trigger] r.0.packets@[i]@),
        r.0.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        old(b).n() - final(b).n() <= 5 * x_conn(0) + x_open_datagram(d@.len()),
{
    hide(rfc_open_datagram);
    hide(first_ok);
    let largest = largest_gen(conn, Tracked(b));
    let complete = conn.handshake_complete(Tracked(b));
    let ph = conn.phase(Tracked(b));
    let open = matches!(ph, Phase::Open);
    let gk = gate_keys(keys, complete && open);
    let rx = open_none(d, &gk, &largest, Tracked(b));
    (rx, gk, largest)
}

/// The largest packet number received in each space (apart for the rlimit).
fn largest_gen<C: ConnApi>(conn: &C, Tracked(b): Tracked<&mut Budget>) -> (r: [Option<u64>; 3])
    requires
        conn.wf(),
        old(b).n() >= 3 * x_conn(0),
    ensures
        r@ == largest3(conn.view()),
        final(b).asked() <= old(b).asked(),
        old(b).n() - final(b).n() <= 3 * x_conn(0),
{
    let largest = [
        conn.largest_pn(PacketKind::Initial, Tracked(b)),
        conn.largest_pn(PacketKind::Handshake, Tracked(b)),
        conn.largest_pn(PacketKind::OneRtt, Tracked(b)),
    ];
    assert(largest@ =~= largest3(conn.view()));
    largest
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

/// No key phase is well formed, and views as none. Its own query: in a caller's it costs millions.
proof fn lemma_no_phase(kp: Option<KeyPhase>)
    requires
        kp is None,
    ensures
        opt_kp_wf(kp),
        opt_kp_view(kp) is None,
{
}

/// What `lemma_rx_step_of` says of the passes over a datagram, less its grounds.
pub open spec fn walked(c0: SpecConn, c1: SpecConn) -> bool {
    &&& crate::conn::conn_peer_inv(c1)
    &&& h3s_rx_step(c0, c1)
    &&& crate::h3s_live::resets_new(c0, c1, None)
    &&& forall|p: Seq<crate::api_spec::h3s_view::SpecPending>| crate::api_spec::h3s_view::pend_live(c0, p) ==> #[trigger] crate::api_spec::h3s_view::pend_live(c1, p)
    &&& crate::h3s_tx::conn_tx_kept(c0, c1)
    &&& crate::h3s_resets::resets_ok(c0) ==> crate::h3s_resets::resets_ok(c1)
    &&& forall|gs: crate::h3s_why::Grounds| crate::h3s_why::h3s_why(c0, gs) ==> #[trigger] crate::h3s_why::h3s_why(c1, gs)
}

/// `H3ServerG::rx_passes` on the connection: the first pass and those behind it, as one step (apart for the rlimit).
#[verifier::spinoff_prover]
fn walk_gen<C: ConnApi>(
    conn: &mut C,
    w: &RxArgs,
    packets: Vec<PlainPacket>,
    error: Option<(u64, PlainPacket)>,
    end: usize,
    kp: &mut Option<KeyPhase>,
    f: &mut u64,
    Ghost(rx): Ghost<SpecRx>,
    Tracked(b): Tracked<&mut Budget>,
) -> (m: Ghost<SpecConn>)
    requires
        old(conn).wf(),
        forall|i: int| 0 <= i < packets.len() ==> plain_wf(#[trigger] packets@[i]@),
        error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        rx.packets == plains_view(packets@) && rx.error == error_view(error) && rx.end == end,
        first_ok(w.d@, rx),
        v_crypto_room(old(conn).view(), crate::aead::MAX_UDP_PAYLOAD as nat),
        opt_kp_wf(*old(kp)),
        end < w.d.len() ==> (opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, w.nn@)),
        old(b).n() >= x_conn(plains_load(rx.packets)) + x_passes((w.d@.len() - end) as nat),
    ensures
        sized() && C::capped() ==> final(b).asked() + final(conn).mem_due() <= old(b).asked() + m_c_datagram(plains_load(rx.packets)) + m_passes((w.d@.len() - end) as nat),
        final(conn).wf(),
        opt_kp_wf(*final(kp)),
        conn_step_on_datagram(old(conn).view(), m@, w.path, w.d@.len() as usize, rx.packets, rx.error, w.now, w.rand@),
        conn_inv(m@),
        conn_inv(final(conn).view()),
        passes(w.cx(), m@, end as nat, opt_kp_view(*old(kp)), *old(f) as nat, final(conn).view(), opt_kp_view(*final(kp)), *final(f) as nat),
        walked(old(conn).view(), final(conn).view()),
        old(b).n() - final(b).n() <= x_conn(plains_load(rx.packets)) + x_passes((w.d@.len() - end) as nat),
{
    hide(passes);
    let ghost c0 = conn.view();
    proof {
        lemma_first_fits(c0, w.d@, rx);
    }
    conn.on_datagram(w.path, w.d.len(), packets, error, w.now, w.rand, Tracked(b));
    let ghost m = conn.view();
    proof {
        conn.lemma_wf();
        lemma_pass_room(c0, m, w.path, w.d@.len() as usize, rx.packets, rx.error, w.now, w.rand@, true, (w.d@.len() - end) as nat);
    }
    if end < w.d.len() {
        run_passes(conn, w, end, kp, f, Tracked(b));
    } else {
        proof {
            lemma_passes_over(w.cx(), m, end as nat, opt_kp_view(*kp), *f as nat);
        }
    }
    proof {
        conn.lemma_wf();
        lemma_pass_moved(c0, m, w.path, w.d@.len() as usize, rx.packets, rx.error, w.now, w.rand@, true);
        lemma_passes_moved(c0, w.cx(), m, end as nat, opt_kp_view(*old(kp)), *old(f) as nat, conn.view(), opt_kp_view(*kp), *f as nat);
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(c0);
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(conn.view());
        lemma_rx_step_of(c0, conn.view());
    }
    Ghost(m)
}

impl<C: ConnApi, H: H3Api> H3ServerG<C, H> {
    pub(crate) proof fn lemma_conn_wf(&self)
        requires
            self.wf(),
        ensures
            self.conn.wf(),
    {
    }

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

    /// The last bytes of a datagram that may be a stateless reset, to the connection, by the path it came on.
    #[verifier::spinoff_prover]
    fn rx_tail(&mut self, tail: &[u8; 16], path: PathId, now: u64, Tracked(b): Tracked<&mut Budget>)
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

    /// The glue whole again past a step of its connection (`walked`), its streams' table moved with it (apart for the rlimit).
    proof fn lemma_walked_wf(&self, o: Self)
        requires
            o.wf(),
            *self == (H3ServerG { conn: self.conn, es: Ghost(h3s_es_next(o.conn.view(), self.conn.view(), o.es@)), ..o }),
            self.conn.wf(),
            walked(o.conn.view(), self.conn.view()),
        ensures
            self.wf(),
            o.live() ==> self.live(),
            h3s_conn_only(o.view(), self.view()),
    {
        lemma_g_step(o.conn.view(), self.conn.view(), self.h3.view(), o.es@, self.pend.view());
    }

    /// The opened packets of a datagram to the connection, and those behind one in error by the passes behind (`passes::run_passes`).
    #[verifier::spinoff_prover]
    fn rx_passes(
        &mut self,
        w: &RxArgs,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        end: usize,
        kp: &mut Option<KeyPhase>,
        f: &mut u64,
        Ghost(rx): Ghost<SpecRx>,
        Tracked(b): Tracked<&mut Budget>,
    ) -> (m: Ghost<SpecConn>)
        requires
            old(self).wf(),
            forall|i: int| 0 <= i < packets.len() ==> plain_wf(#[trigger] packets@[i]@),
            error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
            rx.packets == plains_view(packets@) && rx.error == error_view(error) && rx.end == end,
            first_ok(w.d@, rx),
            v_crypto_room(old(self).view().conn, crate::aead::MAX_UDP_PAYLOAD as nat),
            opt_kp_wf(*old(kp)),
            end < w.d.len() ==> (opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, w.nn@)),
            old(b).n() >= x_conn(plains_load(rx.packets)) + x_passes((w.d@.len() - end) as nat),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_datagram(plains_load(rx.packets)) + m_passes((w.d@.len() - end) as nat),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            opt_kp_wf(*final(kp)),
            conn_step_on_datagram(old(self).view().conn, m@, w.path, w.d@.len() as usize, rx.packets, rx.error, w.now, w.rand@),
            conn_inv(m@),
            conn_inv(final(self).view().conn),
            passes(w.cx(), m@, end as nat, opt_kp_view(*old(kp)), *old(f) as nat, final(self).view().conn, opt_kp_view(*final(kp)), *final(f) as nat),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_conn(plains_load(rx.packets)) + x_passes((w.d@.len() - end) as nat),
    {
        hide(passes);
        let ghost s0 = *self;
        let ghost c0 = self.conn.view();
        let m = walk_gen(&mut self.conn, w, packets, error, end, kp, f, Ghost(rx), Tracked(b));
        self.es = Ghost(h3s_es_next(c0, self.conn.view(), self.es@));
        proof {
            self.lemma_walked_wf(s0);
        }
        m
    }

    /// `receive` after the opening: the opened datagram `rx` to `on_datagram`, the packets behind one in error by a pass each, its reset tail to
    /// `on_reset_candidate`.
    pub(crate) fn receive_rx(&mut self, w: &RxArgs, rx: Rx, kp: &mut Option<KeyPhase>, f: &mut u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
            rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
            first_ok(w.d@, rx@),
            v_crypto_room(old(self).view().conn, crate::aead::MAX_UDP_PAYLOAD as nat),
            opt_kp_wf(*old(kp)),
            rx.end < w.d.len() ==> (opt_kp_view(*old(kp)) matches Some(k) ==> hp_same(k.next, w.nn@)),
            old(b).n() >= x_received(w.d@.len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_datagram(w.d@.len()) + 250 * (w.d@.len() - rx.end) + m_c_small(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            opt_kp_wf(*final(kp)),
            pipe_receive_rx(w.cx(), old(self).view().conn, rx@, opt_kp_view(*old(kp)), *old(f) as nat, final(self).view().conn, opt_kp_view(*final(kp)), *final(f) as nat),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_received(w.d@.len()),
    {
        hide(passes);
        let ghost c0 = self.conn.view();
        let ghost rxv = rx@;
        let ghost (k0, f0) = (opt_kp_view(*kp), *f as nat);
        let Rx { packets, error, reset_tail, end } = rx;
        proof {
            assert(plains_view(packets@) == rxv.packets);
            lemma_received_cost(w.d@.len(), end as nat, plains_load(rxv.packets));
        }
        let m = self.rx_passes(w, packets, error, end, kp, f, Ghost(rxv), Tracked(b));
        let ghost c1 = self.conn.view();
        if let Some(tail) = reset_tail {
            self.rx_tail(&tail, w.path, w.now, Tracked(b));
        }
        proof {
            assert(pipe_mid(w.cx(), c0, rxv, k0, f0, m@, c1, self.conn.view(), opt_kp_view(*kp), *f as nat));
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
        self.receive_none(d, path, now, rand, keys, Tracked(b));
        proof {
            lemma_h3s_composes_receive(v0, keys.deep_view(), d@, path, now, rand@, self.view());
        }
    }

    /// `receive_rx` with no key phase: the failures and the phase it ends with. Its own query, without what the caller knows of the opening.
    #[verifier::spinoff_prover]
    fn receive_walked_none(&mut self, w: &RxArgs, rx: Rx, Tracked(b): Tracked<&mut Budget>) -> (r: (Ghost<Option<SpecKeyPhase>>, Ghost<nat>))
        requires
            old(self).wf(),
            v_crypto_room(old(self).view().conn, crate::aead::MAX_UDP_PAYLOAD as nat),
            first_ok(w.d@, rx@),
            forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
            rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
            old(b).n() >= x_received(w.d@.len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_c_datagram(w.d@.len()) + 250 * (w.d@.len() - rx.end) + m_c_small(),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            pipe_receive_rx(w.cx(), old(self).view().conn, rx@, None, 0, final(self).view().conn, r.0@, r.1@),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_received(w.d@.len()),
    {
        let mut kp: Option<KeyPhase> = None;
        let mut f: u64 = 0;
        proof {
            lemma_no_phase(kp);
        }
        self.receive_rx(w, rx, &mut kp, &mut f, Tracked(b));
        (Ghost(opt_kp_view(kp)), Ghost(f as nat))
    }

    /// `receive` on the connection: `receive_kp` with no key phase.
    #[verifier::spinoff_prover]
    fn receive_none(&mut self, d: &[u8], path: PathId, now: u64, rand: &[u8; RAND_LEN], keys: &[Option<KeyPair>; 3], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            v_crypto_room(old(self).view().conn, crate::aead::MAX_UDP_PAYLOAD as nat),
            old(b).n() >= x_opened_received(d@.len()),
        ensures
            sized() && C::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_receive(d@.len()),
            final(self).wf(),
            old(self).live() ==> final(self).live(),
            pipe_receive_step(old(self).view().conn, keys.deep_view(), d@, path, now, rand@, final(self).view().conn),
            h3s_conn_only(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_opened_received(d@.len()),
    {
        proof {
            self.lemma_conn_wf();
            lemma_conn_cost_values();
            lemma_received_cost(d@.len(), d@.len(), 0);
        }
        let ghost c0 = self.conn.view();
        let (rx, gk, largest) = open_gen(&self.conn, d, &lend_keys(keys), Tracked(b));
        let z = PacketKeys { key: [0; 16], iv: [0; 12], hp: [0; 16] };
        // With no key phase neither these nor the probe timeout is read (`lemma_pipe_none`).
        let nn = KeyPair { rx: z, tx: z };
        let w = RxArgs { d, path, keys: gk, largest, nn: &nn, now, pto: 0, rand };
        let (Ghost(kp1), Ghost(f1)) = self.receive_walked_none(&w, rx, Tracked(b));
        proof {
            lemma_pipe_none(w.cx(), c0, keys.deep_view(), self.conn.view(), kp1, f1);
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
