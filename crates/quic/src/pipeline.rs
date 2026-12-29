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
use crate::conn::*;
#[allow(unused_imports)]
use crate::crypto_count::*;
use crate::datagram::*;
use crate::h3s_rx::open_none;
#[cfg(verus_keep_ghost)]
use crate::api_spec::passes::first_ok;
#[cfg(verus_keep_ghost)]
use crate::protect::SpecRx;
#[cfg(verus_keep_ghost)]
use crate::passes::x_passes;
#[cfg(verus_keep_ghost)]
use crate::api_spec::path_heard::tr_grew;
#[cfg(verus_keep_ghost)]
use crate::conn::recv_counted;
#[cfg(verus_keep_ghost)]
use crate::passes::{lemma_received_cost, m_passes};
use crate::protect_kp::RxArgs;
use crate::header::*;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;
use crate::protect::*;
use crate::route::CidUpdate;
use crate::tp::TransportParams;
use byteq::budget::{tick, Budget};
#[allow(unused_imports)]
use wire::varint::*;

verus! {

/// The CRYPTO positions a datagram's passes may bring.
pub open spec fn dgram_room(len: nat, rx: SpecRx) -> nat {
    if len <= MAX_UDP_PAYLOAD {
        (plains_crypto(rx.packets) + len - rx.end) as nat
    } else {
        0
    }
}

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
/// `keys` with the 1-RTT slot emptied unless `complete`, whatever keys the caller holds. Pointers: no key is copied.
pub(crate) fn gate_keys<'a>(keys: &[Option<&'a KeyPair>; 3], complete: bool) -> (r: [Option<&'a KeyPair>; 3])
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

/// The 1-RTT keys alone, lent: what a refeed opens with.
pub(crate) fn one_rtt_only(keys: &[Option<KeyPair>; 3]) -> (k1: [Option<&KeyPair>; 3])
    ensures
        k1.deep_view() =~= seq![None, None, keys.deep_view()[2]],
{
    let k1 = [None, None, keys[2].as_ref()];
    proof {
        assert(k1.deep_view() =~= seq![None, None, keys.deep_view()[2]]);
    }
    k1
}

/// `open_for` on the budget: the datagram's opening, `x_open_datagram(d)`, nothing past a UDP payload (AEAD-COST).
fn open_for_b(c: &Connection, d: &[u8], keys: &[Option<&KeyPair>; 3], Tracked(bud): Tracked<&mut Budget>) -> (rx: Rx)
    requires
        old(bud).n() >= x_open_work(d@.len()),
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_open(d@.len()),
        rx@ == rfc_open_datagram(
            d@,
            rx_keys(keys.deep_view(), c.live(PacketKind::OneRtt) && c.phase_spec() is Open),
            seq![
                c.recv(PacketKind::Initial).largest_spec(),
                c.recv(PacketKind::Handshake).largest_spec(),
                c.recv(PacketKind::OneRtt).largest_spec(),
            ],
        ),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()),
        old(bud).n() - final(bud).n() <= x_open_work(d@.len()),
        d@.len() > MAX_UDP_PAYLOAD ==> final(bud).n() == old(bud).n(),
{
    hide(rfc_open_datagram);
    let largest = [
        c.largest_pn(PacketKind::Initial),
        c.largest_pn(PacketKind::Handshake),
        c.largest_pn(PacketKind::OneRtt),
    ];
    let gk = gate_keys(keys, c.handshake_complete() && matches!(c.phase(), Phase::Open));
    let rx = open_datagram_b(d, &gk, &largest, Tracked(bud));
    assert(largest@ =~= seq![
        c.recv(PacketKind::Initial).largest_spec(),
        c.recv(PacketKind::Handshake).largest_spec(),
        c.recv(PacketKind::OneRtt).largest_spec(),
    ]);
    rx
}

/// `open_first` on the budget: the datagram's opening, `x_open_datagram(d)` (AEAD-COST).
pub(crate) fn open_first_b(d: &[u8], keys: &[Option<KeyPair>; 3], Tracked(bud): Tracked<&mut Budget>) -> (rx: Rx)
    requires
        old(bud).n() >= x_open_work(d@.len()),
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_open(d@.len()),
        rx@ == rfc_open_datagram(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()),
        old(bud).n() - final(bud).n() <= x_open_work(d@.len()),
{
    hide(rfc_open_datagram);
    let none = [None, None, None];
    let gk = gate_keys(&lend_keys(keys), false);
    let rx = open_datagram_b(d, &gk, &none, Tracked(bud));
    assert(none@ =~= seq![None::<u64>, None, None]);
    rx
}

/// Whether every packet of `rx`, and its error's header, has Destination Connection ID `dcid`.
fn all_to(rx: &Rx, dcid: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < rx.packets.len()
        decreases rx.packets.len() - i,
    {
        if !eq_bytes(rx.packets[i].dcid.as_slice(), dcid) {
            return false;
        }
        i += 1;
    }
    match &rx.error {
        Some((_, h)) => eq_bytes(h.dcid.as_slice(), dcid),
        None => true,
    }
}

// ---- The budget forms (FD-7 lanes pipeline/quictls, L-PQ, T17-template): twins of the pipeline above, on conn's
// `_b` twins. The old fns lost their last shipped caller (`crates/server`) at the shell cutover.

/// The opened datagram to the connection: what the walk handed over, then a pass for each packet behind it (`api_spec::passes`).
#[verifier::spinoff_prover]
fn judge_opened_b(
    c: &mut Connection,
    d: &[u8],
    path: PathId,
    now: u64,
    rand: &[u8; RAND_LEN],
    gk: [Option<&KeyPair>; 3],
    largest: [Option<u64>; 3],
    rx: Rx,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(c).wf(),
        old(c).settled(),
        first_ok(d@, rx@),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
        old(c).crypto_room(dgram_room(d@.len(), rx@)),
        old(bud).n() >= c_pipe(d@.len()) + x_passes(d@.len()),
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_c_datagram(d@.len()) + 250 * (d@.len() - rx.end),
        final(c).wf(),
        final(c).settled(),
        final(c).out_log() == old(c).out_log(),
        old(c).has_path(path) && !(old(c).phase_spec() is Draining) && !(old(c).phase_spec() is Closed)
            ==> recv_counted(old(c).amp_trace(path), final(c).amp_trace(path), d@.len()),
        final(c).crypto_kept_g(*old(c), dgram_room(d@.len(), rx@)),
        !(old(c).phase_spec() is Open) ==> final(c).crypto_kept(*old(c)),
        old(bud).n() - final(bud).n() <= c_pipe(d@.len()) + x_passes(d@.len()),
{
    hide(first_ok);
    let end = rx.end;
    let ghost room = dgram_room(d@.len(), rx@);
    let ghost g = plains_crypto(plains_view(rx.packets@));
    let ghost ld = plains_load(plains_view(rx.packets@));
    proof {
        reveal(first_ok);
        lemma_pipe_le(plains_view(rx.packets@), d@.len());
        Connection::lemma_crypto_kept_g_refl(*c, 0);
        Connection::lemma_room_kept(*c, *c, 0, g, room);
        lemma_received_cost(d@.len(), end as nat, ld);
        Connection::lemma_due_cap(*c);
    }
    let ghost (pk, er) = (rx.packets, rx.error);
    c.on_datagram_b(path, d.len(), rx.packets, rx.error, now, rand, true, Tracked(bud));
    let ghost ca = *c;
    proof {
        if !(old(c).phase_spec() is Open) {
            Connection::lemma_crypto_kept_g_elim(ca, *old(c), g);
        }
        Connection::lemma_paths_grew(*old(c), ca, path, d.len(), pk, er, now, rand, true, path);
        Connection::lemma_room_kept(*old(c), ca, g, (d@.len() - end) as nat, room);
        assert(x_passes((d@.len() - end) as nat) <= x_passes(d@.len()));
    }
    let z = PacketKeys { key: [0; 16], iv: [0; 12], hp: [0; 16] };
    // Not read: there is no key phase.
    let nn = KeyPair { rx: z, tx: z };
    let w = RxArgs { d, path, keys: gk, largest, nn: &nn, now, pto: 0, rand };
    c.behind_b(&w, end, Tracked(bud));
    proof {
        Connection::lemma_crypto_kept_g_trans(*old(c), ca, *c, g, (d@.len() - end) as nat);
        Connection::lemma_crypto_kept_g_mono(*c, *old(c), (g + d@.len() - end) as nat, room);
        if old(c).has_path(path) && !(old(c).phase_spec() is Draining) && !(old(c).phase_spec() is Closed) {
            reveal(recv_counted);
            let (t0, ta, t1) = (old(c).amp_trace(path), ca.amp_trace(path), c.amp_trace(path));
            assert(t1.take(t0.len() + 1 as int) =~= ta.take(t0.len() + 1 as int));
        }
    }
}

/// `accept_datagram` on the budget. Its X is the old bound plus `Connection::accept_b`'s 2 (the two CRYPTO send
/// contexts' queues, ruling L-QC-3), which the old bound excluded as the construction's, and its reset token and `x_rec_new()` (the
/// budgeted chain's recovery, `RecSpaces::new_b`, QC-6a1).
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
        old(bud).n() >= x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + crate::conn::c_accept() + x_passes(d@.len()),
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_open(d@.len()) + crate::api_spec::mem_ask::m_c_accept(d@.len()) + crate::api_spec::mem_ask::m_c_datagram(d@.len()) + 2 * d@.len() + crate::ask::m_cid(),
        r matches Some(c) ==> c.wf(),
        r matches Some(c) ==> c.settled(),
        r is Some ==> rfc_long_header(d@) matches Some(SpecHeader::Long { ty: LongType::Initial, .. }),
        r matches Some(c) ==> !c.peer_tp_known_spec(),
        r matches Some(c) ==> (c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == 0),
        r matches Some(c) ==> (c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(PacketKind::Handshake) == 0),
        r matches Some(c) ==> (c.phase_spec() is Open ==> c.crypto_base_spec(PacketKind::OneRtt) == 0),
        // The CRYPTO positions held come from `d`'s packets: at most `d.len()`, and the datagram fits a UDP payload.
        r matches Some(c) ==> d.len() <= MAX_UDP_PAYLOAD && c.crypto_backlog() <= d.len() && (forall|k: PacketKind| #[trigger]
            c.crypto_held(k) <= d.len()) && (forall|k: PacketKind| #[trigger] c.crypto_load(k) <= d.len()),
        // The datagram's opening (`open_first_b`: AEAD and header protection, AEAD-COST), the pipeline half
        // (`Connection::on_datagram_b`): `c_pipe(d)`, and the connection's two send queues and its recovery
        // (`Connection::accept_b`). Excluded: the opened packets' parse and collection (Q22-Q25) and the rest of the
        // construction (`Connection::accept`'s tables): the cost sweep's sites (docs/rca/2026-11-12-cost-sweep.md, 9b4).
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + crate::conn::c_accept() + x_passes(d@.len()),
{
    hide(rfc_open_datagram);
    hide(first_ok);
    proof {
        lemma_open_header(d@.len());
    }
    let (dcid, Ghost(w)) = initial_dcid(d);
    proof {
        bud.ask(d@.len());
    }
    // the header's parse, `c_header(d)`: `x_open_datagram(d)` holds it with the opening
    if d.len() > 0 {
        tick(Tracked(bud), 24);
        tick(Tracked(bud), d.len() as u64);
    }
    assert(w <= d.len() + 24);
    let dcid = match dcid {
        Some(x) => x,
        None => return None,
    };
    let none = [None, None, None];
    let gk = gate_keys(&lend_keys(keys), false);
    assert(none@ =~= seq![None::<u64>, None, None]);
    let rx = open_none(d, &gk, &none, Tracked(bud));
    proof {
        reveal(first_ok);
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
    if !eq_bytes(p.dcid.as_slice(), dcid.as_slice()) {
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
    let ghost room = dgram_room(d@.len(), rx@);
    proof {
        reveal(first_ok);
        // FLOOR-R3: a fresh connection holds nothing, and the datagram's CRYPTO bytes fit a UDP payload.
        Connection::lemma_held_le_backlog(c0);
        Connection::lemma_room_held(c0, room);
    }
    judge_opened_b(&mut c, d, path, now, rand, gk, none, rx, Tracked(bud));
    proof {
        Connection::lemma_crypto_kept_g_mono(c, c0, room, d.len() as nat);
    }
    let ghost g = d.len() as nat;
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
        old(bud).n() >= x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + x_passes(d@.len()),
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_h3s_receive(d@.len()),
        final(c).wf(),
        final(c).settled(),
        final(c).out_log() == old(c).out_log(),
        // §8.1: counted on a known path, whatever decrypted.
        old(c).has_path(path) && !(old(c).phase_spec() is Draining) && !(old(c).phase_spec() is Closed)
            ==> recv_counted(old(c).amp_trace(path), final(c).amp_trace(path), d.len() as nat),
        // The CRYPTO positions held grow by at most `d.len()`: none past a UDP payload (no packet opens), none
        // unless open.
        final(c).crypto_kept_g(*old(c), d.len() as nat),
        d.len() > MAX_UDP_PAYLOAD ==> final(c).crypto_kept_g(*old(c), 0),
        !(old(c).phase_spec() is Open) ==> final(c).crypto_kept(*old(c)),
        // The pipeline half (`Connection::on_datagram_b`, 9b2 Task 10d): `c_pipe(d)`, `c_unit() + 4` per byte of `d`
        // with the drops. The datagram's opening (`open_for_b`, AEAD-COST). Excluded: its packets' and frames' builders (Q22-Q25 of
        // docs/rca/2026-11-12-cost-sweep.md, 9b4).
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + x_passes(d@.len()),
{
    hide(rfc_open_datagram);
    hide(first_ok);
    let largest = [
        c.largest_pn(PacketKind::Initial),
        c.largest_pn(PacketKind::Handshake),
        c.largest_pn(PacketKind::OneRtt),
    ];
    let gk = gate_keys(&lend_keys(keys), c.handshake_complete() && matches!(c.phase(), Phase::Open));
    let rx = open_none(d, &gk, &largest, Tracked(bud));
    proof {
        reveal(first_ok);
    }
    let ghost room = dgram_room(d@.len(), rx@);
    let ghost end = rx.end;
    proof {
        reveal(first_ok);
        Connection::lemma_crypto_kept_g_refl(*c, 0);
        Connection::lemma_room_kept(*c, *c, 0, room, MAX_UDP_PAYLOAD as nat);
    }
    let tail = rx.reset_tail;
    judge_opened_b(c, d, path, now, rand, gk, largest, rx, Tracked(bud));
    let ghost g = room;
    let ghost c1 = *c;
    proof {
        Connection::lemma_crypto_kept_refl(c1);
    }
    if let Some(tail) = tail {
        proof {
            // `PeerCids::matches_reset`: the tokens in a row, 16 bytes each, and a flag for each.
            bud.ask(17 * crate::cid::PEER_CID_CAP as nat);
        }
        c.on_reset_candidate(&tail, path, now);
    }
    proof {
        Connection::lemma_crypto_kept_g_zero(*c, c1);
        Connection::lemma_crypto_kept_g_trans(*old(c), c1, *c, g, 0);
        Connection::lemma_crypto_kept_g_mono(*c, *old(c), g, d.len() as nat);
        if !(old(c).phase_spec() is Open) {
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
        old(bud).n() >= x_open_datagram(d@.len()) + c_pipe(d.len() as nat),
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_h3s_receive(d@.len()) + d@.len(),
        final(c).wf(),
        final(c).settled(),
        final(c).out_log() == old(c).out_log(),
        !old(c).live(PacketKind::OneRtt) ==> *final(c) == *old(c),
        !(old(c).phase_spec() is Open) ==> *final(c) == *old(c),
        // As `receive_b`: at most `d.len()` CRYPTO positions more, none past a UDP payload.
        final(c).crypto_kept_g(*old(c), d.len() as nat),
        d.len() > MAX_UDP_PAYLOAD ==> final(c).crypto_kept_g(*old(c), 0),
        // The refeed's pipeline half (`Connection::on_datagram_b`, 9b2 Task 10d item 3): `c_pipe(d)`, `c_unit() + 4`
        // per byte of `d` with the drops, nothing past a UDP payload (no packet opens). The datagram's opening
        // (`open_for_b`, AEAD-COST). Excluded: its packets' and frames' builders (Q22-Q25, 9b4).
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()) + c_pipe(d.len() as nat),
        d.len() > MAX_UDP_PAYLOAD ==> old(bud).n() - final(bud).n() <= 0,
        Connection::rs_left(*old(c), *final(c)),
{
    hide(rfc_open_datagram);
    proof {
        Connection::lemma_crypto_kept_refl(*c);
        Connection::lemma_crypto_kept_g_refl(*c, 0);
        Connection::lemma_crypto_kept_g_refl(*c, d.len() as nat);
        Connection::lemma_rs_kept_refl(*c);
    }
    if !c.handshake_complete() {
        return;
    }
    // In Closing, `on_datagram` would count the datagram again as a closing-state arrival and
    // owe one more CONNECTION_CLOSE.
    if !matches!(c.phase(), Phase::Open) {
        return;
    }
    // Longer than a UDP payload: nothing opens, and nothing is spent.
    if d.len() > MAX_UDP_PAYLOAD {
        return;
    }
    proof {
        lemma_open_header(d@.len());
        lemma_header_bounds(d@);
    }
    let (h, Ghost(w)) = parse_header(d, LOCAL_CID_LEN);
    proof {
        bud.ask(header_used(d@, h));
    }
    // the header's parse, `c_header(d)`: `x_open_datagram(d)` holds it with the opening
    if d.len() > 0 {
        tick(Tracked(bud), d.len() as u64 + 24);
        assert(w <= d.len() + 24);
    }
    let first = match h {
        Some(Header::Long { dcid, .. }) => dcid,
        Some(Header::Short { dcid, .. }) => dcid,
        Some(Header::UnsupportedVersion { dcid, .. }) => dcid,
        None => return,
    };
    let k1 = one_rtt_only(keys);
    let rx = open_for_b(c, d, &k1, Tracked(bud));
    let ghost g = plains_crypto(plains_view(rx.packets@));
    let ghost ld = plains_load(plains_view(rx.packets@));
    proof {
        lemma_open_datagram_crypto(
            d@,
            rx_keys(k1.deep_view(), c.live(PacketKind::OneRtt) && c.phase_spec() is Open),
            seq![
                c.recv(PacketKind::Initial).largest_spec(),
                c.recv(PacketKind::Handshake).largest_spec(),
                c.recv(PacketKind::OneRtt).largest_spec(),
            ],
        );
        lemma_open_datagram_load(
            d@,
            rx_keys(k1.deep_view(), c.live(PacketKind::OneRtt) && c.phase_spec() is Open),
            seq![
                c.recv(PacketKind::Initial).largest_spec(),
                c.recv(PacketKind::Handshake).largest_spec(),
                c.recv(PacketKind::OneRtt).largest_spec(),
            ],
        );
        lemma_pipe_le(plains_view(rx.packets@), d.len() as nat);
    }
    if all_to(&rx, first.as_slice()) {
        let ghost c0 = *c;
        proof {
            Connection::lemma_crypto_kept_g_refl(*c, 0);
            Connection::lemma_room_kept(*c, *c, 0, g, MAX_UDP_PAYLOAD as nat);
        }
        // a path not held counted nothing yet (`again_len`)
        let len = if c.path_state(path).is_some() { 0 } else { d.len() };
        c.on_datagram_b(path, len, rx.packets, rx.error, now, rand, true, Tracked(bud));
        proof {
            Connection::lemma_crypto_kept_g_mono(*c, c0, g, d.len() as nat);
        }
    }
}

/// `transmit` on the budget: one `poll_transmit_b` (`c_tx()`).
#[verifier::spinoff_prover]
pub fn transmit_b(c: &mut Connection, now: u64, keys: &[Option<KeyPair>; 3], out: &mut Vec<u8>, Tracked(bud): Tracked<
    &mut Budget,
>) -> (r: Option<PathId>)
    requires
        // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
        old(c).wf(),
        old(c).settled(),
        old(bud).n() >= c_tx(),
    ensures
        crate::api_spec::mem_ask::sized() ==> final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_c_transmit() + 0x4000,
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
        old(bud).n() - final(bud).n() <= c_tx(),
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
    proof {
        // `protect_datagram` takes no Budget: what it asks for, and `out` grown to the datagram's length by doubling.
        assert(d@.packets.len() <= 3);
        bud.ask(crate::api_spec::mem_ask::m_seal(d@.packets.len(), out_datagram_len(d@)) + 4 * out_datagram_len(d@));
    }
    protect_datagram(&d, keys, out);
    assert(out@ =~= rfc_protect_datagram(d@, keys.deep_view()));
    Some(d.path)
}

} // verus!
