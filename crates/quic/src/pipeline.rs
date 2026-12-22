//! The receive and send pipelines between the wire and `Connection` (3e): `accept_datagram`
//! and `receive` open a datagram (`open_datagram`) and hand its packets to the connection,
//! closing it on a connection error; `transmit` protects what `poll_transmit` returns
//! (`protect_datagram`). Verified glue, so `plain_wf`, `close`'s code bound and `protect`'s
//! precondition are discharged here and the shell calls only fns whose `requires` is `wf()`.
//! The 1-RTT keys are masked until the handshake completes (RFC 9001 §5.7); `refeed_one_rtt`
//! then opens the 1-RTT packet of the datagram that completed it.
use vstd::prelude::*;

use crate::aead::*;
use crate::cid::{eq_bytes, LOCAL_CID_LEN};
#[cfg(verus_keep_ghost)]  // read by specs only: erased in a plain build
use crate::codes::MAX_CID_LEN;
use crate::conn::*;
#[allow(unused_imports)]
use crate::crypto_count::*;
use crate::datagram::*;
use crate::header::*;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;
use crate::protect::*;
use crate::protect_b::*;
use crate::route::CidUpdate;
use crate::tp::TransportParams;
use byteq::budget::Budget;
use byteq::capvec::CapVec;
use crate::h3s_rx::all_to_g;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::h3s_rx::c_all_to;
#[allow(unused_imports)]
use wire::varint::*;

verus! {

/// The receive keys `open_datagram` gets: no 1-RTT keys before the handshake completes.
pub open spec fn rx_keys(keys: Seq<Option<SpecKeyPair>>, complete: bool) -> Seq<Option<SpecKeyPair>> {
    if complete {
        keys
    } else {
        keys.update(2, None)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
//# Endpoints in either role MUST NOT decrypt 1-RTT packets from
//# their peer prior to completing the handshake.
/// `keys` with the 1-RTT slot emptied unless `complete`, whatever keys the caller holds.
pub(crate) fn gate_keys(keys: &[Option<KeyPair>; 3], complete: bool) -> (r: [Option<KeyPair>; 3])
    ensures
        r.deep_view() == rx_keys(keys.deep_view(), complete),
{
    let r = if complete {
        [keys[0], keys[1], keys[2]]
    } else {
        [keys[0], keys[1], None]
    };
    assert(r.deep_view() =~= rx_keys(keys.deep_view(), complete));
    r
}

/// `open_for` on the budget: the datagram's opening, `x_open_datagram(d)`, nothing past a UDP payload (AEAD-COST).
#[verifier::spinoff_prover]
fn open_for_b(c: &Connection, d: &[u8], keys: &[Option<KeyPair>; 3], Tracked(bud): Tracked<&mut Budget>) -> (rx: Rx)
    requires
        old(bud).n() >= x_open_datagram(d@.len()),
    ensures
        rx@ == rfc_open_datagram(
            d@,
            rx_keys(keys.deep_view(), c.live(PacketKind::OneRtt)),
            seq![
                c.recv(PacketKind::Initial).largest_spec(),
                c.recv(PacketKind::Handshake).largest_spec(),
                c.recv(PacketKind::OneRtt).largest_spec(),
            ],
        ),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && err_wf(h@),
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()),
        d@.len() > MAX_UDP_PAYLOAD ==> final(bud).n() == old(bud).n(),
{
    hide(rfc_open_datagram);
    let largest = [
        c.largest_pn(PacketKind::Initial),
        c.largest_pn(PacketKind::Handshake),
        c.largest_pn(PacketKind::OneRtt),
    ];
    let gk = gate_keys(keys, c.handshake_complete());
    let rx = open_datagram_b(d, &gk, &largest, Tracked(bud));
    assert(largest@ =~= seq![
        c.recv(PacketKind::Initial).largest_spec(),
        c.recv(PacketKind::Handshake).largest_spec(),
        c.recv(PacketKind::OneRtt).largest_spec(),
    ]);
    rx
}

/// `open_first` on the budget: the datagram's opening, `x_open_datagram(d)` (AEAD-COST).
#[verifier::spinoff_prover]
pub(crate) fn open_first_b(d: &[u8], keys: &[Option<KeyPair>; 3], Tracked(bud): Tracked<&mut Budget>) -> (rx: Rx)
    requires
        old(bud).n() >= x_open_datagram(d@.len()),
    ensures
        rx@ == rfc_open_datagram(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && err_wf(h@),
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()),
{
    hide(rfc_open_datagram);
    let none = [None, None, None];
    let gk = gate_keys(keys, false);
    let rx = open_datagram_b(d, &gk, &none, Tracked(bud));
    assert(none@ =~= seq![None::<u64>, None, None]);
    rx
}

/// The Destination Connection ID of a client Initial: what the shell looks keys up by for
/// `Route::NewInitial`.
pub fn initial_dcid(d: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Option<Vec<u8>>)
    requires
        old(b).n() >= x_parse(d@.len()),
    ensures
        old(b).n() - final(b).n() <= x_parse(d@.len()),
        match r {
            Some(c) => rfc_long_header(d@) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. })
                && dcid == c@,
            None => !(rfc_long_header(d@) matches Some(SpecHeader::Long { ty: LongType::Initial, .. })),
        },
{
    match parse_long_header(d, Tracked(b)) {
        Some(Header::Long { ty: LongType::Initial, dcid, .. }) => Some(dcid),
        _ => None,
    }
}

// ---- The budget forms (FD-7 lanes pipeline/quictls, L-PQ, T17-template): twins of the pipeline above, on conn's
// `_b` twins. The old fns lost their last shipped caller (`crates/server`) at the shell cutover.

/// `accept_datagram` on the budget. Its X is the old bound plus `Connection::accept_b`'s 2 (the two CRYPTO send
/// contexts' queues, ruling L-QC-3), which the old bound excluded as the construction's, and its `x_rec_new()` (the
/// budgeted chain's recovery, `RecSpaces::new_b`, QC-6a1), and the first packet's DCID compared to the datagram's.
#[verifier::spinoff_prover]
pub fn accept_datagram_b(
    d: &[u8],
    path: PathId,
    now: u64,
    rand: &[u8; RAND_LEN],
    local_tp: &TransportParams,
    keys: &[Option<KeyPair>; 3],
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Option<Connection>)
    requires
        old(bud).n() >= x_open_datagram(d@.len()) + x_parse(d@.len()) + MAX_CID_LEN + c_pipe(d.len() as nat) + 2 + crate::api::cost::x_rec_new() + crate::api::conn::c_conn_rings(),
    ensures
        r matches Some(c) ==> c.wf(),
        r matches Some(c) ==> c.settled(),
        r is Some ==> rfc_long_header(d@) matches Some(SpecHeader::Long { ty: LongType::Initial, .. }),
        r matches Some(c) ==> !c.peer_tp_known_spec(),
        r matches Some(c) ==> (c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == 0),
        r matches Some(c) ==> (c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(PacketKind::Handshake) == 0),
        // The CRYPTO positions held come from `d`'s packets: at most `d.len()`, and the datagram fits a UDP payload.
        r matches Some(c) ==> d.len() <= MAX_UDP_PAYLOAD && c.crypto_backlog() <= d.len() && (forall|k: PacketKind| #[trigger]
            c.crypto_held(k) <= d.len()) && (forall|k: PacketKind| #[trigger] c.crypto_load(k) <= d.len()),
        // The datagram's opening (`open_first_b`: AEAD and header protection, AEAD-COST), the pipeline half
        // (`Connection::on_datagram_b`): `c_pipe(d)`, and the connection's two send queues and its recovery
        // (`Connection::accept_b`). Excluded: the opened packets' parse and collection (Q22-Q25) and the rest of the
        // construction (`Connection::accept`'s tables): the cost sweep's sites (docs/rca/2026-11-12-cost-sweep.md, 9b4).
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()) + x_parse(d@.len()) + MAX_CID_LEN + c_pipe(d.len() as nat) + 2 + crate::api::cost::x_rec_new() + crate::api::conn::c_conn_rings(),
{
    hide(rfc_open_datagram);
    let dcid = match initial_dcid(d, Tracked(bud)) {
        Some(x) => x,
        None => return None,
    };
    let rx = open_first_b(d, keys, Tracked(bud));
    proof {
        lemma_open_datagram_crypto(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]);
        lemma_open_datagram_load(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]);
    }
    let p = if rx.packets.len() > 0 {
        &rx.packets[0]
    } else {
        match &rx.error {
            Some((_, h)) => h,
            None => return None,
        }
    };
    if !eq_bytes(p.dcid.as_slice(), dcid.as_slice(), Tracked(bud)) {
        return None;
    }
    let mut c = match Connection::accept_b(p, d.len(), path, now, rand, local_tp, Tracked(bud)) {
        Some(c) => c,
        None => return None,
    };
    proof {
        assert(c.odcid_spec() == dcid@);
    }
    let ghost c0 = c;
    let ghost g = plains_crypto(plains_view(rx.packets@));
    let ghost ld = plains_load(plains_view(rx.packets@));
    proof {
        lemma_pipe_le(plains_view(rx.packets@), d.len() as nat);
        // FLOOR-R3: a fresh connection holds nothing, and the datagram's CRYPTO bytes fit a UDP payload.
        Connection::lemma_held_le_backlog(c0);
        Connection::lemma_room_held(c0, g);
    }
    c.on_datagram_b(path, d.len(), rx.packets, rx.error, now, rand, Tracked(bud));
    proof {
        Connection::lemma_crypto_kept_g_elim(c, c0, g);
        Connection::lemma_held_le_backlog(c0);
        Connection::lemma_held_le_backlog(c);
    }
    Some(c)
}

/// `receive` on the budget.
#[verifier::spinoff_prover]
pub fn receive_b(
    c: &mut Connection,
    d: &[u8],
    path: PathId,
    now: u64,
    rand: &[u8; RAND_LEN],
    keys: &[Option<KeyPair>; 3],
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(c).wf(),
        old(c).settled(),
        // FLOOR-R3: room for a datagram's CRYPTO bytes (`v_crypto_held_ok` gives it).
        old(c).crypto_room(MAX_UDP_PAYLOAD as nat),
        old(bud).n() >= x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + c_reset(),
    ensures
        final(c).wf(),
        final(c).settled(),
        final(c).out_log() == old(c).out_log(),
        // §8.1: counted on a known path, whatever decrypted.
        old(c).has_path(path) && !(old(c).phase_spec() is Draining) && !(old(c).phase_spec() is Closed)
            ==> recv_counted(old(c).amp_trace(path), final(c).amp_trace(path), d.len() as nat),
        // The CRYPTO positions held grow by at most `d.len()`: none past a UDP payload (no packet opens), none
        // unless open.
        final(c).crypto_kept_g(*old(c), d.len() as nat),
        d.len() > MAX_UDP_PAYLOAD ==> final(c).crypto_kept(*old(c)),
        !(old(c).phase_spec() is Open) ==> final(c).crypto_kept(*old(c)),
        // The pipeline half (`Connection::on_datagram_b`, 9b2 Task 10d): `c_pipe(d)`, `c_unit() + 4` per byte of `d`
        // with the drops. The datagram's opening (`open_for_b`, AEAD-COST). Excluded: its packets' and frames' builders (Q22-Q25 of
        // docs/rca/2026-11-12-cost-sweep.md, 9b4).
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + c_reset(),
{
    hide(rfc_open_datagram);
    let rx = open_for_b(c, d, keys, Tracked(bud));
    let ghost g = plains_crypto(plains_view(rx.packets@));
    let ghost ld = plains_load(plains_view(rx.packets@));
    proof {
        lemma_open_datagram_crypto(
            d@,
            rx_keys(keys.deep_view(), c.live(PacketKind::OneRtt)),
            seq![
                c.recv(PacketKind::Initial).largest_spec(),
                c.recv(PacketKind::Handshake).largest_spec(),
                c.recv(PacketKind::OneRtt).largest_spec(),
            ],
        );
        lemma_open_datagram_load(
            d@,
            rx_keys(keys.deep_view(), c.live(PacketKind::OneRtt)),
            seq![
                c.recv(PacketKind::Initial).largest_spec(),
                c.recv(PacketKind::Handshake).largest_spec(),
                c.recv(PacketKind::OneRtt).largest_spec(),
            ],
        );
        lemma_pipe_le(plains_view(rx.packets@), d.len() as nat);
        Connection::lemma_crypto_kept_g_refl(*c, 0);
        Connection::lemma_room_kept(*c, *c, 0, g, MAX_UDP_PAYLOAD as nat);
    }
    c.on_datagram_b(path, d.len(), rx.packets, rx.error, now, rand, Tracked(bud));
    let ghost c1 = *c;
    proof {
        Connection::lemma_crypto_kept_refl(c1);
    }
    if let Some(tail) = rx.reset_tail {
        c.on_reset_candidate(&tail, now, Tracked(bud));
    }
    proof {
        Connection::lemma_crypto_kept_g_zero(*c, c1);
        Connection::lemma_crypto_kept_g_zero(c1, *old(c));
        Connection::lemma_crypto_kept_g_trans(*old(c), c1, *c, g, 0);
        Connection::lemma_crypto_kept_g_mono(*c, *old(c), g, d.len() as nat);
        if !(old(c).phase_spec() is Open) || d.len() > MAX_UDP_PAYLOAD {
            Connection::lemma_crypto_kept_trans(*old(c), c1, *c);
        }
    }
}

/// `refeed_one_rtt` on the budget. "Nothing past a UDP payload" is the budget's `<= 0` (ruling L-QC-4).
#[verifier::spinoff_prover]
pub fn refeed_one_rtt_b(
    c: &mut Connection,
    d: &[u8],
    path: PathId,
    now: u64,
    rand: &[u8; RAND_LEN],
    keys: &[Option<KeyPair>; 3],
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(c).wf(),
        old(c).settled(),
        // FLOOR-R3: room for a datagram's CRYPTO bytes (`v_crypto_held_ok` gives it).
        old(c).crypto_room(MAX_UDP_PAYLOAD as nat),
        old(bud).n() >= x_open_datagram(d@.len()) + x_parse(d@.len()) + c_pipe(d.len() as nat) + c_all_to(d@.len()),
    ensures
        final(c).wf(),
        final(c).settled(),
        final(c).out_log() == old(c).out_log(),
        !old(c).live(PacketKind::OneRtt) ==> *final(c) == *old(c),
        !(old(c).phase_spec() is Open) ==> *final(c) == *old(c),
        // As `receive_b`: at most `d.len()` CRYPTO positions more, none past a UDP payload.
        final(c).crypto_kept_g(*old(c), d.len() as nat),
        d.len() > MAX_UDP_PAYLOAD ==> final(c).crypto_kept(*old(c)),
        // The refeed's pipeline half (`Connection::on_datagram_b`, 9b2 Task 10d item 3): `c_pipe(d)`, `c_unit() + 4`
        // per byte of `d` with the drops, nothing past a UDP payload (no packet opens). The datagram's opening
        // (`open_for_b`, AEAD-COST). The packets' DCIDs compared to the first (`c_all_to`). Excluded: its packets' and frames' builders (Q22-Q25, 9b4).
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()) + x_parse(d@.len()) + c_pipe(d.len() as nat) + c_all_to(d@.len()),
        d.len() > MAX_UDP_PAYLOAD ==> old(bud).n() - final(bud).n() <= 0,
        Connection::rs_kept(*old(c), *final(c)),
{
    hide(rfc_open_datagram);
    proof {
        Connection::lemma_crypto_kept_refl(*c);
        Connection::lemma_crypto_kept_g_refl(*c, d.len() as nat);
        Connection::lemma_rs_kept_refl(*c);
    }
    if d.len() > MAX_UDP_PAYLOAD || !c.handshake_complete() {
        return;
    }
    // In Closing, `on_datagram` would count the datagram again as a closing-state arrival and
    // owe one more CONNECTION_CLOSE.
    if !matches!(c.phase(), Phase::Open) {
        return;
    }
    let first = match parse_header(d, LOCAL_CID_LEN, Tracked(bud)) {
        Some(Header::Long { dcid, .. }) => dcid,
        Some(Header::Short { dcid, .. }) => dcid,
        Some(Header::UnsupportedVersion { dcid, .. }) => dcid,
        None => return,
    };
    let k1 = [None, None, keys[2]];
    let rx = open_for_b(c, d, &k1, Tracked(bud));
    let ghost g = plains_crypto(plains_view(rx.packets@));
    let ghost ld = plains_load(plains_view(rx.packets@));
    proof {
        lemma_open_datagram_crypto(
            d@,
            rx_keys(k1.deep_view(), c.live(PacketKind::OneRtt)),
            seq![
                c.recv(PacketKind::Initial).largest_spec(),
                c.recv(PacketKind::Handshake).largest_spec(),
                c.recv(PacketKind::OneRtt).largest_spec(),
            ],
        );
        lemma_open_datagram_load(
            d@,
            rx_keys(k1.deep_view(), c.live(PacketKind::OneRtt)),
            seq![
                c.recv(PacketKind::Initial).largest_spec(),
                c.recv(PacketKind::Handshake).largest_spec(),
                c.recv(PacketKind::OneRtt).largest_spec(),
            ],
        );
        lemma_pipe_le(plains_view(rx.packets@), d.len() as nat);
    }
    proof {
        lemma_plains_load_len(plains_view(rx.packets@));
        assert(plains_view(rx.packets@).len() == rx.packets@.len());
    }
    if all_to_g(&rx, first.as_slice(), Tracked(bud)) {
        let ghost c0 = *c;
        proof {
            Connection::lemma_crypto_kept_g_refl(*c, 0);
            Connection::lemma_room_kept(*c, *c, 0, g, MAX_UDP_PAYLOAD as nat);
        }
        c.on_datagram_b(path, 0, rx.packets, rx.error, now, rand, Tracked(bud));
        proof {
            Connection::lemma_crypto_kept_g_mono(*c, c0, g, d.len() as nat);
            Connection::lemma_crypto_kept_g_zero(*c, c0);
        }
    }
}

/// `transmit_b`: one `poll_transmit_b` (`c_tx()`), the datagram's buffer and its protection at its largest
/// (`x_protect_datagram`), each packet its first byte and its tag at least.
pub open spec fn c_transmit() -> nat {
    c_tx() + (MAX_DATAGRAM + 1) as nat + c_protect_byte() * MAX_DATAGRAM as nat + c_dgram_pkt() * (MAX_DATAGRAM as nat / 17) + 1
}

/// `transmit` on the budget: at most `c_transmit()`.
#[verifier::spinoff_prover]
pub fn transmit_b(c: &mut Connection, now: u64, keys: &[Option<KeyPair>; 3], out: &mut Vec<u8>, Tracked(bud): Tracked<
    &mut Budget,
>) -> (r: Option<PathId>)
    requires
        // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
        old(c).wf(),
        old(c).settled(),
        old(bud).n() >= c_transmit(),
    ensures
        final(c).wf(),
        final(c).settled(),
        r matches Some(q) ==> {
            let l = final(c).out_log().last();
            &&& final(c).out_log() == old(c).out_log().push(l)
            &&& l.path == q
            &&& final(out)@ == rfc_protect_datagram(l, keys.deep_view())
            &&& final(out)@.len() <= out_datagram_len(l) <= MAX_DATAGRAM
            &&& transmit_ok(*old(c), *final(c), l)
        },
        r is None ==> final(out)@ == Seq::<u8>::empty() && final(c).out_log() == old(c).out_log()
            && final(c).acks_later(now),
        now < u64::MAX && old(c).timers_later(now) ==> final(c).timers_later(now),
        final(c).crypto_kept(*old(c)),
        drained_kept(*final(c), *old(c)),
        // The caller's loop until None ends.
        r is Some ==> final(c).poll_left() < old(c).poll_left(),
        old(bud).n() - final(bud).n() <= c_transmit(),
{
    out.clear();  // std's `Vec::clear` (cost-charge's NOT_COSTS), not `RangeSet::clear`
    let d = match c.poll_transmit_b(now, Tracked(bud)) {
        Some(d) => d,
        None => return None,
    };
    proof {
        assert forall|i: int| 0 <= i < d@.packets.len() implies protect_ok(#[trigger] d@.packets[i]) by {
            lemma_wf_protect_ok(d@.packets[i], c.sent(d@.packets[i].kind).largest_acked_spec());
        }
    }
    let mut v: CapVec<u8> = CapVec::new(MAX_DATAGRAM);
    proof {
        lemma_packets_count(d@.packets);
        assert(c_dgram_pkt() * d@.packets.len() <= c_dgram_pkt() * (MAX_DATAGRAM as nat / 17)) by (nonlinear_arith)
            requires
                d@.packets.len() <= MAX_DATAGRAM as nat / 17,
        ;
        assert(c_protect_byte() * out_datagram_len(d@) <= c_protect_byte() * MAX_DATAGRAM) by (nonlinear_arith)
            requires
                out_datagram_len(d@) <= MAX_DATAGRAM,
        ;
    }
    protect_datagram_b(&d, keys, &mut v, Tracked(bud));
    *out = v.into_vec();
    assert(out@ =~= rfc_protect_datagram(d@, keys.deep_view()));
    Some(d.path)
}

/// Each packet of a datagram takes its first byte and its tag at least.
proof fn lemma_packets_count(ps: Seq<SpecOutPacket>)
    ensures
        17 * ps.len() <= packets_len(ps),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_packets_count(ps.drop_last());
    }
}

} // verus!
