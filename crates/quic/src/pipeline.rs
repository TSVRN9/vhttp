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
use crate::header::*;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;
use crate::protect::*;
use crate::route::CidUpdate;
use crate::tp::TransportParams;
use byteq::budget::Budget;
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

/// The datagram opened for `c`: its receive keys gated on `c`'s handshake, packet numbers
/// decoded against `c`'s largest in each space.
#[verifier::spinoff_prover]
fn open_for(c: &Connection, d: &[u8], keys: &[Option<KeyPair>; 3]) -> (rx: Rx)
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
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
{
    hide(rfc_open_datagram);
    let largest = [
        c.largest_pn(PacketKind::Initial),
        c.largest_pn(PacketKind::Handshake),
        c.largest_pn(PacketKind::OneRtt),
    ];
    let gk = gate_keys(keys, c.handshake_complete());
    let rx = open_datagram(d, &gk, &largest);
    assert(largest@ =~= seq![
        c.recv(PacketKind::Initial).largest_spec(),
        c.recv(PacketKind::Handshake).largest_spec(),
        c.recv(PacketKind::OneRtt).largest_spec(),
    ]);
    rx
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
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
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

/// The datagram that may create a connection, opened with no 1-RTT keys and no largest packet
/// number in any space.
#[verifier::spinoff_prover]
pub(crate) fn open_first(d: &[u8], keys: &[Option<KeyPair>; 3]) -> (rx: Rx)
    ensures
        rx@ == rfc_open_datagram(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]),
        forall|i: int| 0 <= i < rx.packets.len() ==> plain_wf(#[trigger] rx.packets@[i]@),
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
{
    hide(rfc_open_datagram);
    let none = [None, None, None];
    let gk = gate_keys(keys, false);
    let rx = open_datagram(d, &gk, &none);
    assert(none@ =~= seq![None::<u64>, None, None]);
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
        rx.error matches Some((e, h)) ==> e <= VARINT_MAX && plain_wf(h@),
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
pub fn initial_dcid(d: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        match r {
            Some(c) => rfc_long_header(d@) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. })
                && dcid == c@,
            None => !(rfc_long_header(d@) matches Some(SpecHeader::Long { ty: LongType::Initial, .. })),
        },
{
    match parse_long_header(d) {
        Some(Header::Long { ty: LongType::Initial, dcid, .. }) => Some(dcid),
        _ => None,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14
//# Therefore, an endpoint MUST NOT close a connection
//# when it receives a datagram that does not meet size constraints; the
//# endpoint MAY discard such datagrams.
/// A connection for the client Initial `d`, or None when nothing in `d` decrypted (no state is
/// kept) or `Connection::accept` refuses it (§14.1: under 1200 bytes). The whole datagram is
/// counted before a connection error on its first packet closes it (Decision 5); `on_datagram`
/// closes only for an error whose header passes the gate a packet would, so sizes only drop
/// packets. The accepting packet's DCID must be the first header's, `initial_dcid(d)`, which the
/// caller's Initial keys come from: then the odcid is the keys' DCID.
#[verifier::spinoff_prover]
pub fn accept_datagram(
    d: &[u8],
    path: PathId,
    now: u64,
    rand: &[u8; RAND_LEN],
    local_tp: &TransportParams,
    keys: &[Option<KeyPair>; 3],
) -> (r: (Option<Connection>, Ghost<nat>))
    ensures
        r.0 matches Some(c) ==> !c.budgeted(),
        r.0 matches Some(c) ==> c.wf(),
        r.0 matches Some(c) ==> c.settled(),
        r.0 is Some ==> rfc_long_header(d@) matches Some(SpecHeader::Long { ty: LongType::Initial, .. }),
        r.0 matches Some(c) ==> !c.peer_tp_known_spec(),
        r.0 matches Some(c) ==> (c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == 0),
        r.0 matches Some(c) ==> (c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(PacketKind::Handshake) == 0),
        // The CRYPTO positions held come from `d`'s packets: at most `d.len()`, and the datagram fits a UDP payload.
        r.0 matches Some(c) ==> d.len() <= MAX_UDP_PAYLOAD && c.crypto_backlog() <= d.len() && (forall|k: PacketKind| #[trigger]
            c.crypto_held(k) <= d.len()) && (forall|k: PacketKind| #[trigger] c.crypto_load(k) <= d.len()),
        // The pipeline half (`Connection::on_datagram`, 9b2 Task 10d): `c_pipe(d)`, `c_unit() + 4` per byte of `d` with
        // the drops. Excluded: the datagram's opening (Q22-Q25) and the connection's construction (`Connection::accept`'s
        // tables): the cost sweep's sites (docs/rca/2026-11-12-cost-sweep.md, 9b4).
        r.1@ <= c_pipe(d.len() as nat),
{
    hide(rfc_open_datagram);
    let ghost mut work: nat = 0;
    let dcid = match initial_dcid(d) {
        Some(x) => x,
        None => return (None, Ghost(work)),
    };
    let rx = open_first(d, keys);
    proof {
        lemma_open_datagram_crypto(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]);
        lemma_open_datagram_load(d@, rx_keys(keys.deep_view(), false), seq![None, None, None]);
    }
    let p = if rx.packets.len() > 0 {
        &rx.packets[0]
    } else {
        match &rx.error {
            Some((_, h)) => h,
            None => return (None, Ghost(work)),
        }
    };
    if !eq_bytes(p.dcid.as_slice(), dcid.as_slice()) {
        return (None, Ghost(work));
    }
    let mut c = match Connection::accept(p, d.len(), path, now, rand, local_tp) {
        Some(c) => c,
        None => return (None, Ghost(work)),
    };
    proof {
        assert(c.odcid_spec() == dcid@);
    }
    let ghost c0 = c;
    let ghost g = plains_crypto(plains_view(rx.packets@));
    let ghost ld = plains_load(plains_view(rx.packets@));
    let Ghost(cd) = c.on_datagram(path, d.len(), rx.packets, rx.error, now, rand);
    proof {
        Connection::lemma_crypto_kept_g_elim(c, c0, g);
        Connection::lemma_held_le_backlog(c0);
        Connection::lemma_held_le_backlog(c);
        work = work + cd;
        lemma_pipe_le(cd, ld, d.len() as nat);
    }
    (Some(c), Ghost(work))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14
//# Therefore, an endpoint MUST NOT close a connection
//# when it receives a datagram that does not meet size constraints; the
//# endpoint MAY discard such datagrams.
/// A datagram for `c`: always counted by `on_datagram`, even with no packet in it (§8.1); a
/// connection error closes `c` if its header passes the gate a packet would; a first packet
/// that did not decrypt makes the last 16 bytes a stateless reset candidate (§10.3.1).
#[verifier::spinoff_prover]
pub fn receive(
    c: &mut Connection,
    d: &[u8],
    path: PathId,
    now: u64,
    rand: &[u8; RAND_LEN],
    keys: &[Option<KeyPair>; 3],
) -> (r: Ghost<nat>)
    requires
        // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
        !old(c).budgeted(),
        old(c).wf(),
        old(c).settled(),
    ensures
        final(c).budgeted() == old(c).budgeted(),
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
        // The pipeline half (`Connection::on_datagram`, 9b2 Task 10d): `c_pipe(d)`, `c_unit() + 4` per byte of `d` with
        // the drops. Excluded: the datagram's opening (its packets' and frames' builders, Q22-Q25 of
        // docs/rca/2026-11-12-cost-sweep.md, 9b4).
        r@ <= c_pipe(d.len() as nat),
{
    hide(rfc_open_datagram);
    let ghost mut work: nat = 0;
    let rx = open_for(c, d, keys);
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
    }
    let Ghost(cd) = c.on_datagram(path, d.len(), rx.packets, rx.error, now, rand);
    proof {
        work = work + cd;
        lemma_pipe_le(cd, ld, d.len() as nat);
    }
    let ghost c1 = *c;
    proof {
        Connection::lemma_crypto_kept_refl(c1);
    }
    if let Some(tail) = rx.reset_tail {
        c.on_reset_candidate(&tail, now);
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
    Ghost(work)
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

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
//# Received
//# packets protected with 1-RTT keys MAY be stored and later decrypted
//# and used once the handshake is complete.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers
//# SHOULD ignore any subsequent packets with a different Destination
//# Connection ID than the first packet in the datagram.
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
//= type=exception
//= reason=Binds clients; the server's half is gate_keys (3e) and conn.rs's 1-RTT gate.
//# Even if it has 1-RTT secrets, a client MUST NOT
//# process incoming 1-RTT protected packets before the TLS handshake is
//# complete.
/// The datagram `d` again, once the handshake is complete: `receive` dropped its 1-RTT packet
/// unopened, and TLS has since completed on the Finished in front of it. Only the 1-RTT packet
/// can open, and it is processed only if it, and any error, has the first header's DCID. The
/// datagram was already counted (§8.1), so it counts 0 bytes; its reset tail was the first
/// pass's to handle. Only an open connection is refed.
#[verifier::spinoff_prover]
pub fn refeed_one_rtt(
    c: &mut Connection,
    d: &[u8],
    path: PathId,
    now: u64,
    rand: &[u8; RAND_LEN],
    keys: &[Option<KeyPair>; 3],
) -> (r: Ghost<nat>)
    requires
        // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
        !old(c).budgeted(),
        old(c).wf(),
        old(c).settled(),
    ensures
        final(c).wf(),
        final(c).settled(),
        final(c).out_log() == old(c).out_log(),
        !old(c).live(PacketKind::OneRtt) ==> *final(c) == *old(c),
        !(old(c).phase_spec() is Open) ==> *final(c) == *old(c),
        // As `receive`: at most `d.len()` CRYPTO positions more, none past a UDP payload.
        final(c).crypto_kept_g(*old(c), d.len() as nat),
        d.len() > MAX_UDP_PAYLOAD ==> final(c).crypto_kept(*old(c)),
        // The refeed's pipeline half (`Connection::on_datagram`, 9b2 Task 10d item 3): `c_pipe(d)`, `c_unit() + 4` per
        // byte of `d` with the drops, nothing past a UDP payload (no packet opens). Excluded: the datagram's opening (Q22-Q25, 9b4).
        r@ <= c_pipe(d.len() as nat),
        d.len() > MAX_UDP_PAYLOAD ==> r@ == 0,
        final(c).budgeted() == old(c).budgeted(),
{
    hide(rfc_open_datagram);
    let ghost mut work: nat = 0;
    proof {
        Connection::lemma_crypto_kept_refl(*c);
        Connection::lemma_crypto_kept_g_refl(*c, d.len() as nat);
        lemma_pipe_le(0, 0, d.len() as nat);
    }
    if !c.handshake_complete() {
        return Ghost(work);
    }
    // In Closing, `on_datagram` would count the datagram again as a closing-state arrival and
    // owe one more CONNECTION_CLOSE.
    if !matches!(c.phase(), Phase::Open) {
        return Ghost(work);
    }
    let first = match parse_header(d, LOCAL_CID_LEN) {
        Some(Header::Long { dcid, .. }) => dcid,
        Some(Header::Short { dcid, .. }) => dcid,
        Some(Header::UnsupportedVersion { dcid, .. }) => dcid,
        None => return Ghost(work),
    };
    let k1 = [None, None, keys[2]];
    let rx = open_for(c, d, &k1);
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
    }
    if all_to(&rx, first.as_slice()) {
        let ghost c0 = *c;
        let Ghost(cd) = c.on_datagram(path, 0, rx.packets, rx.error, now, rand);
        proof {
            Connection::lemma_crypto_kept_g_mono(*c, c0, g, d.len() as nat);
            Connection::lemma_crypto_kept_g_zero(*c, c0);
            work = work + cd;
            lemma_pipe_le(cd, ld, d.len() as nat);
        }
    }
    Ghost(work)
}

/// Clears `out`, then protects the next datagram `poll_transmit` gives into it and returns its
/// path. A `Some` with an empty `out` means no packet had keys: send nothing, poll again.
#[verifier::spinoff_prover]
pub fn transmit(c: &mut Connection, now: u64, keys: &[Option<KeyPair>; 3], out: &mut Vec<u8>) -> (r:
    Option<PathId>)
    requires
        // QC6-CUT5 (QC6CUT4-R2): the pre-cutover chain runs only on a connection without `rs`; it writes the mirrors.
        !old(c).budgeted(),
        old(c).wf(),
        old(c).settled(),
    ensures
        final(c).budgeted() == old(c).budgeted(),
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
{
    out.clear();
    let d = match c.poll_transmit(now) {
        Some(d) => d,
        None => return None,
    };
    proof {
        assert forall|i: int| 0 <= i < d@.packets.len() implies protect_ok(#[trigger] d@.packets[i]) by {
            lemma_wf_protect_ok(d@.packets[i], c.sent(d@.packets[i].kind).largest_acked_spec());
        }
    }
    protect_datagram(&d, keys, out);
    assert(out@ =~= rfc_protect_datagram(d@, keys.deep_view()));
    Some(d.path)
}

/// The shell's wake sequence for one connection: `on_timeout(now)`, `poll_cid_updates`, then
/// `transmit` until None; every timer is then later than `now`, so sleeping until
/// `next_timeout` cannot spin. Never called: its contract is the proof. That the loop ends is
/// not proved (carryover sc-cf-poll-termination), so it stops at `cap` as the shell does, and says nothing then.
#[verifier::spinoff_prover]
#[allow(dead_code)]
fn settled_later(
    c: &mut Connection,
    now: u64,
    rand: &[u8; RAND_LEN],
    keys: &[Option<KeyPair>; 3],
    out: &mut Vec<u8>,
    cap: usize,
) -> (r: Option<Option<u64>>)
    requires
        // QC6CUT4-R2: the pre-cutover chain runs only on a connection without `rs` (as QC6CUT2-R4).
        !old(c).budgeted(),
        old(c).wf(),
        old(c).settled(),
        now < u64::MAX,
    ensures
        r matches Some(t) ==> later(t, now),
{
    c.on_timeout(now, rand);
    let ghost c1 = *c;
    let mut v: Vec<CidUpdate> = Vec::new();
    c.poll_cid_updates(&mut v);
    proof {
        c.lemma_keeps_elim(c1, now);
    }
    let mut i: usize = 0;
    while i < cap
        invariant
            !c.budgeted(),
            c.wf(),
            c.settled(),
            now < u64::MAX,
            c.timers_later(now),
        decreases cap - i,
    {
        if transmit(c, now, keys, out).is_none() {
            return Some(c.next_timeout());
        }
        i += 1;
    }
    None
}

// ---- The budget forms (FD-7 lanes pipeline/quictls, L-PQ, T17-template): twins of the pipeline above, on conn's
// `_b` twins. The old fns stay for `crates/server`, which holds no Budget until the shell cutover.

/// `accept_datagram` on the budget. Its X is the old bound plus `Connection::accept_b`'s 2 (the two CRYPTO send
/// contexts' queues, ruling L-QC-3), which the old bound excluded as the construction's, and its `x_rec_new()` (the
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
        old(bud).n() >= x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + 2 + crate::api::cost::x_rec_new(),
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
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()) + c_pipe(d.len() as nat) + 2 + crate::api::cost::x_rec_new(),
        r matches Some(c) ==> c.budgeted(),
{
    hide(rfc_open_datagram);
    let dcid = match initial_dcid(d) {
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
    let ghost g = plains_crypto(plains_view(rx.packets@));
    let ghost ld = plains_load(plains_view(rx.packets@));
    proof {
        lemma_pipe_le(c_dgram(ld), ld, d.len() as nat);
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
        old(c).budgeted(),
        old(c).settled(),
        // FLOOR-R3: room for a datagram's CRYPTO bytes (`v_crypto_held_ok` gives it).
        old(c).crypto_room(MAX_UDP_PAYLOAD as nat),
        old(bud).n() >= x_open_datagram(d@.len()) + c_pipe(d.len() as nat),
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
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()) + c_pipe(d.len() as nat),
        final(c).budgeted() == old(c).budgeted(),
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
        lemma_pipe_le(c_dgram(ld), ld, d.len() as nat);
        Connection::lemma_crypto_kept_g_refl(*c, 0);
        Connection::lemma_room_kept(*c, *c, 0, g, MAX_UDP_PAYLOAD as nat);
    }
    c.on_datagram_b(path, d.len(), rx.packets, rx.error, now, rand, Tracked(bud));
    let ghost c1 = *c;
    proof {
        Connection::lemma_crypto_kept_refl(c1);
    }
    if let Some(tail) = rx.reset_tail {
        c.on_reset_candidate(&tail, now);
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
        old(c).budgeted(),
        old(c).settled(),
        // FLOOR-R3: room for a datagram's CRYPTO bytes (`v_crypto_held_ok` gives it).
        old(c).crypto_room(MAX_UDP_PAYLOAD as nat),
        old(bud).n() >= x_open_datagram(d@.len()) + c_pipe(d.len() as nat),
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
        // (`open_for_b`, AEAD-COST). Excluded: its packets' and frames' builders (Q22-Q25, 9b4).
        old(bud).n() - final(bud).n() <= x_open_datagram(d@.len()) + c_pipe(d.len() as nat),
        d.len() > MAX_UDP_PAYLOAD ==> old(bud).n() - final(bud).n() <= 0,
        final(c).budgeted() == old(c).budgeted(),
        Connection::rs_kept(*old(c), *final(c)),
{
    hide(rfc_open_datagram);
    proof {
        Connection::lemma_crypto_kept_refl(*c);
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
    let first = match parse_header(d, LOCAL_CID_LEN) {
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
        lemma_pipe_le(c_dgram(ld), ld, d.len() as nat);
    }
    if all_to(&rx, first.as_slice()) {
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

/// `transmit` on the budget: one `poll_transmit_b` (`c_tx()`).
#[verifier::spinoff_prover]
pub fn transmit_b(c: &mut Connection, now: u64, keys: &[Option<KeyPair>; 3], out: &mut Vec<u8>, Tracked(bud): Tracked<
    &mut Budget,
>) -> (r: Option<PathId>)
    requires
        // QC6-CUT5: the budgeted chain records on `rs` (the pre-cutover chain is `poll_transmit`).
        old(c).budgeted(),
        old(c).wf(),
        old(c).settled(),
        old(bud).n() >= c_tx(),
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
        old(bud).n() - final(bud).n() <= c_tx(),
        final(c).budgeted() == old(c).budgeted(),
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
    protect_datagram(&d, keys, out);
    assert(out@ =~= rfc_protect_datagram(d@, keys.deep_view()));
    Some(d.path)
}

} // verus!
