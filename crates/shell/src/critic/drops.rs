//! Packets a server must drop, and closes it may make, that the statement has the other way (docs/areas, mastercheck).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::excused_run::packet_answered;
#[cfg(verus_keep_ghost)]
use crate::heard_out::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::master::progress::*;
#[cfg(verus_keep_ghost)]
use crate::opens_here::opens_under;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::{integ_limit, kp_bit, ku_close_at};
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use h3::codes::H3_REQUEST_CANCELLED;

verus! {

/// MM-31 (fixed): an Initial packet after the first is opened out of a datagram under 1200 bytes (RFC 9000 §14.1).
pub proof fn lemma_small_initial_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        p.kind is Initial,
        ev_data(h[at]).len() < MIN_INITIAL_DATAGRAM,
    ensures
        !act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
}

/// MM-32 (fixed): an Initial packet with another Source Connection ID than the first's is opened (§7.2).
pub proof fn lemma_other_scid_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        a.len() > 0,
        p.kind is Initial,
        p.scid != first_scid(a),
    ensures
        !act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
}

/// MM-33 (fixed), which was too strict: the close for a client that lets IDs to retire pile up has its ground (§5.1.2), and no
/// other.
pub proof fn lemma_no_retirement_limit_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        may_close(h, cfg, l, a, false, CONNECTION_ID_LIMIT_ERROR) == (told_seqs(frames_in(h, a)).filter(
            |q: int| !retire_acked(h, a, q as u64),
        ).len() > 2 * cfg.params@.active_connection_id_limit),
{
}

/// MM-154 (fixed), which was too strict: it counted only the IDs whose own frame had come. The client's frames are lost but for one, which says
/// that all before number 17 are to be retired: 17 IDs that it issued, and our limit is 8.
pub proof fn lemma_retired_unseen_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f: Fr)
    requires
        cfg.params@.active_connection_id_limit == 8,
        frames_in(h, a) == seq![f],
        f.f matches SpecFrame::NewConnectionId { seq, retire_prior_to, .. } && seq == 17 && retire_prior_to == 17,
        frames_out(h, a).len() == 0,
    ensures
        seqs_issued(frames_in(h, a)).filter(|q: u64| told_to_retire(frames_in(h, a), q)).len() <= 16,
        may_close(h, cfg, l, a, false, CONNECTION_ID_LIMIT_ERROR),
{
    let g = frames_in(h, a);
    let (x, y) = (seqs_issued(g).filter(|q: u64| told_to_retire(g, q)), told_seqs(g).filter(|q: int| !retire_acked(h, a, q as u64)));
    reveal_with_fuel(seqs_issued, 2);
    assert(g[0] == f);
    assert(x.subset_of(set![0u64, 17]));
    vstd::set_lib::lemma_len_subset(x, set![0u64, 17]);
    let r = vstd::set_lib::set_int_range(0, 17);
    vstd::set_lib::lemma_int_range(0, 17);
    assert forall|q: int| r.contains(q) implies y.contains(q) by {
        assert(told_to_retire(g, q as u64));
        assert(!retire_acked(h, a, q as u64));
    }
    vstd::set_lib::lemma_len_subset(r, y);
}

/// MM-156 (fixed), which was too strict: with twice our limit of RETIRE_CONNECTION_IDs on their way, the next one to retire was owed at
/// once, however many the client asked for in one frame. RFC 9000 §5.1.2 has us limit those not acknowledged.
pub proof fn lemma_every_retirement_at_once_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, seq: u64)
    requires
        retires_out(h, cfg, a),
    ensures
        !owes(h, cfg, l, a, until, Duty::Retire(seq)),
{
    hide(able);
}

/// And one not sent is owed while none of ours is on its way: however many went before, each packet with one acknowledged or lost.
pub proof fn lemma_retirement_unsent_rejects(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, seq: u64)
    requires
        cfg.params@.active_connection_id_limit >= 1,
        forall|e: int| 0 <= e < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[e]).f is RetireConnectionId ==> is_acked(
            a,
            frames_out(h, a)[e].k,
            frames_out(h, a)[e].pn,
        ) || is_lost(a, frames_out(h, a)[e].k, frames_out(h, a)[e].pn),
        forall|e: int| 0 <= e < frames_out(h, a).len() ==> (#[trigger] frames_out(h, a)[e]).f != SpecFrame::RetireConnectionId(seq),
        seq == 0,
        exists|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches SpecFrame::NewConnectionId {
            retire_prior_to,
            ..
        } && seq < retire_prior_to),
    ensures
        owes_retire(h, cfg, a, seq),
{
    reveal(retires_out);
    let x = told_seqs(frames_in(h, a)).filter(
        |q: int| flies_with(h, a, |x: Fr| x.f == SpecFrame::RetireConnectionId(q as u64)),
    );
    assert forall|q: int| !x.contains(q) by {
        let p = |y: Fr| y.f == SpecFrame::RetireConnectionId(q as u64);
        assert(!flies_with(h, a, p));
    }
    assert(x =~= Set::empty());
}

/// MM-33 (fixed): so has the close of a client that retires the ID its packet came to (§19.16).
pub proof fn lemma_no_retired_own_id_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, j: int, q: u64)
    requires
        0 <= i < a.len() && a[i] is Opened && 0 <= j < a[i]->Opened_p.frames.len(),
        a[i]->Opened_p.frames[j] == SpecFrame::RetireConnectionId(q),
        our_id(h, a, q, a[i]->Opened_p.dcid),
    ensures
        may_close(h, cfg, l, a, false, PROTOCOL_VIOLATION),
{
}

/// MM-34 (fixed): a connection is closed for the integrity limit that its own packets are far from (RFC 9001 §6.6).
pub proof fn lemma_integrity_by_history_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        packets_for(h, l, turn_end(h, a)) <= integ_limit(),
        sealed(a, PacketKind::OneRtt, gen_sent(a)) < ku_close_at(),
    ensures
        !may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED),
{
}

/// MM-153 (fixed), which was too strict: the close for the confidentiality limit was refused once a packet of the last keys was acknowledged, though no
/// packet under them had come. An update then would drop the keys before them, which §6.1 says to retain, so it is not possible (§6.6).
pub proof fn lemma_acked_unseen_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        sealed(a, PacketKind::OneRtt, gen_sent(a)) >= ku_close_at(),
        gen_got(a) < gen_sent(a),
    ensures
        may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED),
{
}

/// Where an update is possible, the last keys worn are no reason.
pub proof fn lemma_update_possible_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        packets_for(h, l, turn_end(h, a)) <= integ_limit(),
        hs_complete(h, cfg, l, a),
        gen_acked(h, a, gen_sent(a)),
        gen_got(a) >= gen_sent(a),
    ensures
        !may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED),
{
}

/// `tries_gen` before MM-196, of the generations up to the newest used: by the acts alone, for any packet number.
pub open spec fn tried_by_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, g: nat) -> bool {
    let n = gen_used(a);
    ||| g == n
    ||| g + 1 == n && gen_got(a) < n
    ||| g + 1 == n && forall|i: int| 0 <= i < a.len() && has_gen(#[trigger] a[i], n) ==> time_of(h, a) < time_of(h, a.take(i + 1))
        + three_ptos(h, cfg, l, a.take(i + 1))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# An endpoint SHOULD retain old read keys for no more than three times
//# the PTO after having received a packet protected using the new keys.
/// MM-45 (fixed), which was too strict: three PTOs after a packet under the new keys was opened (act `j`), the old ones need not be tried.
pub proof fn lemma_old_keys_kept_longer_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, j: int, gen: nat, pn: u64, m: int)
    requires
        gen <= gen_used(a),
        0 <= j < a.len(),
        a[j] matches Act::Opened { at, off, gen: g, seen, p } && g == gen + 1 && came_there(h, cfg, l, a, at, off, seen, g, p.pn) && as_came(a, at, m)
            && ev_now(h[at]) + three_ptos(h, cfg, l, a.take(m)) <= time_of(h, a),
        // no packet is opened twice
        forall|x: int| 0 <= x < a.len() && x != j ==> ((#[trigger] a[x]) matches Act::Opened { at, off, .. } ==> !(at == a[j]->Opened_at && off
            == a[j]->Opened_off)),
        a[j]->Opened_p.kind is OneRtt,
    ensures
        !tries_gen(h, cfg, l, a, PacketKind::OneRtt, gen, pn),
{
    reveal(still_tried);
    let (at, off, seen, p) = (a[j]->Opened_at, a[j]->Opened_off, a[j]->Opened_seen, a[j]->Opened_p);
    assert(shows(h, cfg, l, a, at, off, seen, gen + 1, p.pn));
    assert(keys_over(h, cfg, l, a, at));
}

/// MM-196 (fixed), which was too strict: a packet under the keys after those of generation `gen` came, its keys opened it, and the server dropped it for a lawful
/// reason (`passed_over`), so no act has it. The three PTOs run from there. The old rule had the server try the older keys on, for ever.
pub proof fn lemma_unopened_update_ignored_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, off: nat, seen: nat, q: u64, gen: nat, pn: u64)
    requires
        gen == gen_used(a) || gen + 1 == gen_used(a) && gen_got(a) <= gen,
        shows(h, cfg, l, a, i, off, seen, gen + 1, q),
        keys_over(h, cfg, l, a, i),
    ensures
        tried_by_acts(h, cfg, l, a, gen),
        !tries_gen(h, cfg, l, a, PacketKind::OneRtt, gen, pn),
{
    reveal(still_tried);
}

/// MM-196 too: no number was asked after. A packet under the older keys with a number above one under the newer ones is no lawful client's (§6.4), and a
/// server takes the newer keys for it (§6.5).
pub proof fn lemma_number_past_update_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, off: nat, seen: nat, q: u64, gen: nat, pn: u64)
    requires
        gen == gen_used(a) || gen + 1 == gen_used(a) && gen_got(a) <= gen,
        shows(h, cfg, l, a, i, off, seen, gen + 1, q),
        q <= pn,
    ensures
        tried_by_acts(h, cfg, l, a, gen),
        !tries_gen(h, cfg, l, a, PacketKind::OneRtt, gen, pn),
{
    reveal(still_tried);
}

/// And MM-196: once the client is two updates past the keys of `gen`, those are no longer the ones before the current (§6.3).
pub proof fn lemma_two_updates_back_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, gen: nat, pn: u64)
    requires
        gen + 1 == gen_used(a),
        gen_got(a) <= gen,
        gen_shown(h, cfg, l, a, gen + 2),
    ensures
        tried_by_acts(h, cfg, l, a, gen),
        !tries_gen(h, cfg, l, a, PacketKind::OneRtt, gen, pn),
{
}

/// The near case is still refused: packets under the newer keys came, the first less than three PTOs ago by any reading, all with higher numbers, and the server
/// passes over the packet `p` that opens under the older ones. Also a server that counts the time from its own key update, which the old rule let pass.
pub proof fn lemma_old_keys_dropped_early_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain)
    requires
        gen == gen_used(a) || gen + 1 == gen_used(a) && !gen_shown(h, cfg, l, a, gen + 2),
        forall|i: int, o: nat, seen: nat, q: u64| #[trigger] shows(h, cfg, l, a, i, o, seen, gen + 1, q) ==> p.pn < q,
        forall|i: int, o: nat, seen: nat, q: u64, m: int| #[trigger] shows(h, cfg, l, a, i, o, seen, gen + 1, q) && #[trigger] as_came(a, i, m) ==> time_of(h, a)
            < ev_now(h[i]) + three_ptos(h, cfg, l, a.take(m)),
        p.kind is OneRtt,
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        !passed_over(h, cfg, l, a, b, at, off, p),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    reveal(still_tried);
    assert(still_tried(h, cfg, l, a, gen, p.pn)) by {
        assert forall|i: int, o: nat, seen: nat, q: u64| #[trigger] shows(h, cfg, l, a, i, o, seen, gen + 1, q) implies p.pn < q && !keys_over(h, cfg, l, a, i) by {}
    }
    lemma_owed_open(h, cfg, l, a, b, at, off, gen, p);
}

/// There is always a reading: `keys_over` is no empty choice.
pub proof fn lemma_no_reading_rejects(a: Seq<Act>, i: int) -> (m: int)
    ensures
        as_came(a, i, m),
    decreases a.len(),
{
    if forall|j: int| 0 <= j < a.len() ==> before(#[trigger] a[j], i + 1) {
        a.len() as int
    } else {
        let b = a.drop_last();
        let m = lemma_no_reading_rejects(b, i);
        assert forall|j: int| 0 <= j < m implies before(#[trigger] a[j], i + 1) by {
            assert(a[j] == b[j]);
        }
        if m < b.len() {
            assert(a[m] == b[m]);
        } else if before(a[m], i) {
            assert(before(a[m], i + 1));
            assert(forall|j: int| 0 <= j < a.len() ==> before(#[trigger] a[j], i + 1));
        }
        m
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.
/// MM-190 (fixed), let in by the first cure of MM-45: the server updated its keys, however long ago, no packet of the client under the new ones has
/// come, and it passes over the packet `p` that opens under the old ones. A client that hears of the update late sends such packets.
pub proof fn lemma_old_keys_dropped_unanswered_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain)
    requires
        gen_sent(a) == gen_got(a) + 1,
        !gen_shown(h, cfg, l, a, gen_sent(a)) && !gen_shown(h, cfg, l, a, gen_sent(a) + 1),
        p.kind is OneRtt,
        taken_ok(h, cfg, l, a, at, off, gen_got(a), a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen_got(a), largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        !passed_over(h, cfg, l, a, b, at, off, p),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    lemma_none_still(h, cfg, l, a, gen_got(a), p.pn);
    lemma_owed_open(h, cfg, l, a, b, at, off, gen_got(a), p);
}

/// `tries_gen` was too strict: a second update that no client may send yet, for none of its packets under the keys in use was opened with a lower number
/// (so none was acknowledged, RFC 9001 §6.1), did have to be opened. Our server reads its Key Phase bit as the keys before those.
pub proof fn lemma_hasty_update_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, pn: u64)
    requires
        gen_used(a) > 0,
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } ==> !(p.kind is OneRtt && gen == gen_used(a) && p.pn <= pn)),
    ensures
        !tries_gen(h, cfg, l, a, PacketKind::OneRtt, gen_used(a) + 1, pn),
{
}

/// And the update a client may send is owed: its number is above one of the packets opened under the keys in use.
pub proof fn lemma_update_left_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, i: int)
    requires
        0 <= i < a.len() && (a[i] matches Act::Opened { gen, p: q, .. } && q.kind is OneRtt && gen == gen_used(a) && q.pn < p.pn),
        p.kind is OneRtt,
        taken_ok(h, cfg, l, a, at, off, gen_used(a) + 1, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen_used(a) + 1, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        !passed_over(h, cfg, l, a, b, at, off, p),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    assert(may_update(a, gen_used(a), p.pn));
    lemma_owed_open(h, cfg, l, a, b, at, off, gen_used(a) + 1, p);
}

/// A packet that opens under keys to be tried, and was not opened, breaks `all_opened`.
pub proof fn lemma_owed_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain)
    requires
        tries_gen(h, cfg, l, a, p.kind, gen, p.pn),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        !passed_over(h, cfg, l, a, b, at, off, p),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
}

/// The packet `p` at `off` of the datagram `h[at]` opens under keys to be tried after `a`, those of generation `g`, and by `b` was
/// passed over.
#[verifier::opaque]
pub open spec fn missed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain) -> bool {
    &&& tries_gen(h, cfg, l, a, p.kind, g, p.pn)
    &&& taken_ok(h, cfg, l, a, at, off, g, a.len(), p) && addressed(h, cfg, l, at, p)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, g, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p
    &&& !was_opened(b, p.kind, p.pn)
    &&& !forgotten(a, p.kind, p.pn)
    &&& !ending(h, cfg, l, b)
    &&& !passed_over(h, cfg, l, a, b, at, off, p)
}

/// MM-137 (fixed), which was too strict: these drops of a packet that opens are lawful. It is to another ID than the first of its datagram
/// (§12.2), to one that is not in use, or its keys went with a packet before it (RFC 9001 §4.9): `misplaced` after some act `n`.
pub proof fn lemma_misplaced_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, n: int)
    requires
        a.len() <= n <= b.len(),
        misplaced(h, cfg, l, b.take(n), at, p),
        opened_before(b.take(n), at, off),
    ensures
        passed_over(h, cfg, l, a, b, at, off, p),
{
}

/// The other way: what a packet of a later datagram did, `b[m]`, is no reason to have dropped this one.
pub proof fn lemma_misplaced_later_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, m: int)
    requires
        a.len() <= m < b.len(),
        b[m] matches Act::Opened { at: i, .. } && at < i,
        forall|n: int| a.len() <= n <= m ==> !#[trigger] misplaced(h, cfg, l, b.take(n), at, p),
        forall|n: int| a.len() <= n <= m ==> !#[trigger] full_record(h, b.take(n), p.kind, p.pn),
        p.kind is OneRtt || ev_peer(h[at]) == current_path(h, cfg, l, a),
        forall|n: int| a.len() <= n <= b.len() ==> #[trigger] echoes_due(h, b.take(n), ev_peer(h[at])) + p.frames.filter(|f: SpecFrame| f is PathChallenge).len()
            <= quic::path::MAX_RESPONSES,
    ensures
        !passed_over(h, cfg, l, a, b, at, off, p),
{
    assert forall|n: int| m < n <= b.len() implies !opened_before(#[trigger] b.take(n), at, off) by {
        assert(b.take(n)[m] == b[m]);
    }
}

/// `missed` from its clauses.
pub proof fn lemma_missed_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain)
    requires
        tries_gen(h, cfg, l, a, p.kind, g, p.pn),
        taken_ok(h, cfg, l, a, at, off, g, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, g, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        !passed_over(h, cfg, l, a, b, at, off, p),
    ensures
        missed(h, cfg, l, a, b, at, off, g, p),
{
    reveal(missed);
}

/// No later datagram may be treated so.
pub proof fn lemma_packet_missed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain)
    requires
        missed(h, cfg, l, a, b, at, off, g, p),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    reveal(missed);
    lemma_owed_open(h, cfg, l, a, b, at, off, g, p);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# The receiver of coalesced QUIC packets MUST
//# individually process each QUIC packet and separately acknowledge
//# them, as if they were received as the payload of different UDP
//# datagrams.
/// MM-47 (fixed): another packet, `p` at `off`, of the datagram that begins a connection opens under the connection's keys and is
/// passed over for good.
pub proof fn lemma_first_datagram_rest_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, off: nat, g: nat, p: SpecPlain)
    requires
        ls.len() == 1 && ls[0].acts.len() > 0,
        born(ls[0]) == at,
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
        missed(h, cfg, ls[0], ls[0].acts.take(1), in_turn(h, ls[0], at), at, off, g, p),
    ensures
        !received_ok(h, cfg, ls, at),
{
    lemma_packet_missed(h, cfg, ls[0], ls[0].acts.take(1), in_turn(h, ls[0], at), at, off, g, p);
}

/// The audit's O1 (fixed): a later datagram of the turn that a connection was born in was owed nothing, and `missed` of a packet of it
/// was no fault of any server.
pub proof fn lemma_birth_turn_datagram_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, off: nat, g: nat, p: SpecPlain)
    requires
        ls.len() == 1,
        0 <= at < h.len() && h[at] is Recv && !unlucky_turn(h, ls, at),
        born_with(h, ls[0], at) && !gone_by(ls[0], at) && takes_from(h, ls[0].acts.take(1), ev_peer(h[at])),
        missed(h, cfg, ls[0], ls[0].acts.take(1), in_turn(h, ls[0], at), at, off, g, p),
    ensures
        !accounts(h, cfg, ls),
{
    lemma_packet_missed(h, cfg, ls[0], ls[0].acts.take(1), in_turn(h, ls[0], at), at, off, g, p);
    if accounts(h, cfg, ls) {
        reveal(born_turns);
        assert(born_turn_heard(h, cfg, ls, at));
    }
}

/// And it could not be opened: before a connection's first clock read, its packets had to be of one datagram, so the server that took the
/// client's next datagram in the same turn was refused.
pub proof fn lemma_one_datagram_before_a_clock_rejects(h: Seq<Ev>, a: Seq<Act>, b: int, at: int)
    requires
        a.len() > 0 && last_tick(a) is None,
        a[0] matches Act::Opened { at: n, .. } && n == b,
        b <= at && tick_of(h, at) == tick_of(h, b),
    ensures
        this_turns(h, a, at),
{
}

/// MM-110 (fixed), which was too strict: a packet that opens had to be opened though its connection ID is not the one its datagram
/// begins with, or is one the client retired. Nothing is owed for it now, whatever became of it: ours drops both.
pub proof fn lemma_misaddressed_unowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, p: SpecPlain)
    requires
        dcid_of(ev_data(h[at])) != Some(p.dcid) || at > born(l) && !names(h, cfg, l, at, p.dcid),
    ensures
        !addressed(h, cfg, l, at, p),
{
}

/// Such an ID: the client's `RETIRE_CONNECTION_ID` for it, `q`, was taken before the turn began, and we gave it with no other number.
pub proof fn lemma_retired_unnamed(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, a: Seq<Act>, q: u64, p: SpecPlain)
    requires
        until_tick(l, tick_of(h, at)) == Some(a),
        q > 0 && times_in(frames_in(h, a), SpecFrame::RetireConnectionId(q)) > 0,
        p.dcid != l.odcid,
        forall|n: u64| #[trigger] our_id(h, a, n, p.dcid) ==> n == q,
        at != born(l),
    ensures
        !addressed(h, cfg, l, at, p),
{
    assert(!our_id(h, a, 0, p.dcid));
    assert(!given_in_use(h, a, p.dcid)) by {
        assert forall|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f is NewConnectionId && frames_out(h, a)[i].f->cid
            == p.dcid implies frames_out(h, a)[i].f->NewConnectionId_seq == q by {
            assert(our_id(h, a, frames_out(h, a)[i].f->NewConnectionId_seq, p.dcid));
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# For the purposes of
//# avoiding amplification prior to address validation, servers MUST
//# count all of the payload bytes received in datagrams that are
//# uniquely attributed to a single connection.
//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers
//# SHOULD ignore any subsequent packets with a different Destination
//# Connection ID than the first packet in the datagram.
/// MM-51 (fixed): a datagram whose first packet names another connection by `c` begins this one with a later packet, so that both
/// count its bytes.
pub proof fn lemma_counted_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, y: Life, at: int, off: nat, c: Seq<u8>, p: SpecPlain)
    requires
        dcid_of(ev_data(h[at])) == Some(c),
        p.dcid != c,
    ensures
        !act_ok(h, cfg, y, Seq::empty(), Act::Opened { at, off, gen: 0, seen: 0, p }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.4
//# An endpoint that successfully removes protection with old
//# keys when newer keys were used for packets with lower packet numbers
//# MUST treat this as a connection error of type KEY_UPDATE_ERROR.
/// MM-67 (fixed), which was too strict: the close with KEY_UPDATE_ERROR that §6.4 demands for a packet under the keys before the client's newest,
/// which it used for a lower number, was refused. (Ours never removes that protection: it picks the keys by the packet number.)
pub proof fn lemma_old_keys_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, pn: u64, x: int, n: u64)
    requires
        g > 0,
        came_under(h, cfg, l, a, at, g, pn),
        came_under(h, cfg, l, a, x, (g - 1) as nat, n),
        n > pn,
    ensures
        may_close(h, cfg, l, a, false, KEY_UPDATE_ERROR),
{
    assert(keys_crossed(h, cfg, l, a));
}

/// MM-152 (fixed), which was too strict: §6.2's close was refused where the packet of the second update held no frames that parse, or the packet
/// that began the first was dropped once its keys had opened it, for want of a place. All that counts is under which keys packets came, and what we
/// had acknowledged.
pub proof fn lemma_early_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, pn: u64, x: int, off: nat, seen: nat)
    requires
        g > 1,
        came_under(h, cfg, l, a, at, g, pn),
        !acked_before(a, (g - 1) as nat, at),
        authentic(h, cfg, l, a, x, off, seen, (g - 1) as nat),
    ensures
        may_close(h, cfg, l, a, false, KEY_UPDATE_ERROR),
{
    assert(update_early(h, cfg, l, a));
}

/// It is no wider than that: with no update early, no number crossed, and no ACK under old keys for a packet under newer ones, there is no
/// ground for the close.
pub proof fn lemma_updates_awaited_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !update_early(h, cfg, l, a),
        !keys_crossed(h, cfg, l, a),
        !old_ack(a),
    ensures
        !may_close(h, cfg, l, a, false, KEY_UPDATE_ERROR),
{
}

/// Nor is a second update early, once the first was acknowledged under its own keys before the packet came.
pub proof fn lemma_awaited_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|at: int, g: nat, pn: u64| #[trigger] came_under(h, cfg, l, a, at, g, pn) && g > 1 ==> acked_before(a, (g - 1) as nat, at),
    ensures
        !update_early(h, cfg, l, a),
{
    hide(came_under);
}

/// MM-76 (fixed): CRYPTO bytes came at a level TLS has left, past what it was handed, or it holds them unread (RFC 9001 §4.1.3, quoted at
/// `left_behind`): the close, which was refused, is demanded, with that code.
pub proof fn lemma_late_crypto_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind)
    requires
        left_behind(h, cfg, l, a),
        closed_by_us(h, a) is None,
        !closed_by_them(h, a) && !spent(h, cfg, l, a) && may_answer(h, cfg, l, a),
        !close_in(a, k) && keys_of(h, cfg, l, a, k, 0) is Some && !discarded(h, cfg, l, a, k),
        k is OneRtt ==> hs_complete(h, cfg, l, a),
    ensures
        close_ok(h, cfg, l, a, k, false, PROTOCOL_VIOLATION),
        !asleep_ok(h, cfg, l, a, until),
{
    assert(broken(h, cfg, l, a, false, PROTOCOL_VIOLATION));
    crate::critic::debt::lemma_close_debt(h, cfg, l, a, until, k);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Close(k));
}

/// The client sent two different bytes for one place of a stream.
pub open spec fn data_changed(g: Seq<Fr>, i: int, j: int, o: nat) -> bool {
    &&& 0 <= i < j < g.len()
    &&& g[i].f matches SpecFrame::Stream { stream_id, offset, data, .. } && offset <= o < offset + data.len() && (g[j].f matches SpecFrame::Stream {
        stream_id: x,
        offset: q,
        data: d,
        ..
    } && x == stream_id && q <= o < q + d.len() && d[o - q] != data[o - offset])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# The data at a given offset MUST NOT change if it is sent
//# multiple times; an endpoint MAY treat receipt of different data at
//# the same offset within a stream as a connection error of type
//# PROTOCOL_VIOLATION.
/// MM-84, too strict: that close is refused, of a client that breaks no other rule and sent no frame about connection IDs.
pub proof fn lemma_changed_data_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, i: int, j: int, o: nat)
    requires
        data_changed(frames_in(h, a), i, j, o),
        !broken(h, cfg, l, a, false, PROTOCOL_VIOLATION),
        forall|n: int| 0 <= n < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[n]).f is NewConnectionId),
        forall|n: int, m: int| 0 <= n < a.len() && a[n] is Opened && 0 <= m < a[n]->Opened_p.frames.len() ==> !(#[trigger] a[n]->Opened_p.frames[m]
            is RetireConnectionId),
    ensures
        !close_ok(h, cfg, l, a, k, false, PROTOCOL_VIOLATION),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1
//# As a trivial example, this means the same connection ID
//# MUST NOT be issued more than once on the same connection.
/// MM-77 (fixed): the ID our handshake packets carried, number 0, is issued again.
pub proof fn lemma_id_issued_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, i: int, j: int, seq: u64,
    retire_prior_to: u64, reset_token: Seq<u8>)
    requires
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt),
    ensures
        !frame_ok(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::NewConnectionId {
            seq,
            retire_prior_to,
            cid: a[i]->Sent_ps[j].scid,
            reset_token,
        }),
{
    assert(our_id(h, a, 0, a[i]->Sent_ps[j].scid));
}

/// MM-99 (fixed): number 0 is issued again in the very datagram whose Handshake packet carries it first (0.5-RTT data): `our_id` looks at
/// the datagrams before. Our transport parameters name it too.
pub proof fn lemma_id_zero_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, seq: u64,
    retire_prior_to: u64, cid: Seq<u8>, reset_token: Seq<u8>)
    requires
        quic::tp::rfc_transport_params(l.tp, false) matches Ok(t) && t.initial_source_connection_id == Some(cid),
    ensures
        !frame_ok(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# An endpoint SHOULD limit the rate at which it generates packets in
//# the closing state.
/// MM-68 (fixed): a server repeats its close though no datagram that names the connection came since the last.
pub proof fn lemma_closes_unlimited_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        closed_by_us(h, a) is Some,
        !heard_since(h, cfg, l, a, at),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Recipients of unknown stream types MUST
//# either abort reading of the stream or discard incoming data without
//# further processing.
/// MM-69, too strict: only the second choice is allowed, for no STOP_SENDING may name a client's unidirectional stream.
pub proof fn lemma_unknown_stream_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, id: u64, c: u64)
    requires
        id % 4 == 2,
    ensures
        !frame_ok(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::StopSending { stream_id: id, error_code: c }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Servers SHOULD send a GOAWAY frame when the closing of a connection
//# is known in advance, even if the advance notice is small, so that the
//# remote peer can know whether or not a request has been partially
//# processed.
/// MM-70 (fixed): asked to stop, a server closes a connection with no word of the requests it dropped: nothing past the SETTINGS was
/// ever written on its control stream.
pub proof fn lemma_stop_without_goaway_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        l.out.contains_key(3) ==> l.out[3].len() <= h3::conn::spec_control::ctrl_preamble().len(),
        hs_complete(h, cfg, l, a),
        !broken(h, cfg, l, a, true, h3::codes::H3_NO_ERROR),
        // and a client may still open request streams
        !last_used(a),
    ensures
        !close_ok(h, cfg, l, a, PacketKind::OneRtt, true, h3::codes::H3_NO_ERROR),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//# Therefore, the transport parameters sent by both clients
//# and servers MUST allow the peer to create at least three
//# unidirectional streams.
/// MM-72 (fixed): with fewer unidirectional streams allowed no client can speak HTTP/3.
pub proof fn lemma_no_uni_streams_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res)
    requires
        cfg.params@.initial_max_streams_uni < 3,
    ensures
        !master(h, cfg, ls, r),
{
}

/// MM-120: a server whose parameters let a client open no request stream, or send no byte on one, serves nobody, and owed nobody
/// anything.
pub proof fn lemma_no_requests_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res)
    requires
        cfg.params@.initial_max_streams_bidi < 100 || cfg.params@.initial_max_stream_data_bidi_remote == 0 || cfg.params@.initial_max_data == 0,
    ensures
        !master(h, cfg, ls, r),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
//# An implementation that
//# has received this parameter SHOULD NOT send an HTTP message header
//# that exceeds the indicated size, as the peer will likely refuse to
//# process it.
/// MM-73 (fixed), which was too strict: a client whose SETTINGS allow no header as large as the response's gets a RESET_STREAM with
/// H3_REQUEST_CANCELLED. That frame is lawful, and the response not owed (`debt::lemma_owed_whatever_rejects`).
pub proof fn lemma_cancelled_for_size_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, pn: u64, to: Addr, id: u64, n: u64)
    requires
        over_their_limit(h, cfg, l, a, id) && !was_replied(a, id),
        id % 4 == 0 && n == high(s, id) && !all_through(h, a, id),
        !reset_by(s, id),
    ensures
        frame_ok(h, cfg, l, a, s, PacketKind::OneRtt, pn, to, SpecFrame::ResetStream { stream_id: id, error_code: H3_REQUEST_CANCELLED, final_size: n }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.
/// The server updated its keys, no packet of the client's under the new ones has come, and a packet of its old ones is neither opened nor excused: the
/// datagram is not answered. Before row e4-gen-tried's first half `must_try` asked nothing of the generation before the last used.
pub proof fn lemma_old_keys_deaf_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, e: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        p.kind is OneRtt,
        g + 1 == gen_used(l.acts.take(m)),
        app_opened(l.acts.take(m)),
        !shown_before(h, cfg, l, l.acts.take(m), at, gen_used(l.acts.take(m))),
        !shown_before(h, cfg, l, l.acts.take(m), at, gen_used(l.acts.take(m)) + 1),
        opens_under(h, cfg, l, l.acts.take(m), ev_data(h[at]), off, g, p, bad),
        kp_bit(ev_data(h[at]).skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, l, l.acts.take(m), PacketKind::OneRtt, g)->0.rx.hp) == (g % 2 == 1),
        !packet_answered(h, cfg, l, l.acts.take(m), e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, bad),
    ensures
        !each_answered(h, cfg, l, at, m, e),
{
    reveal(must_try);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint SHOULD
//# retain old keys for some time after unprotecting a packet sent using
//# the new keys.  Discarding old keys too early can cause delayed
//# packets to be discarded.
/// The first packet under the newer keys overtook one under the older, which came next, at once, and is neither opened nor excused: the server
/// dropped the older keys with the first packet under the newer. The datagram is not answered, though `must_try` was silent on it once.
#[verifier::spinoff_prover]
pub proof fn lemma_overtaken_deaf_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, e: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        p.kind is OneRtt,
        app_opened(l.acts.take(m)),
        g == gen_used(l.acts.take(m)) || g + 1 == gen_used(l.acts.take(m)) && !shown_before(h, cfg, l, l.acts.take(m), at, gen_used(l.acts.take(m)) + 1),
        forall|i: int, x: nat, lg: Option<u64>| 0 <= i < at && h[i] is Recv && #[trigger] shows_gen(h, cfg, l, l.acts.take(m), ev_data(h[i]), g + 1, x, lg)
            ==> p.pn < number_under(h, cfg, l, l.acts.take(m), ev_data(h[i]), g + 1, x, lg) && ev_now(h[at]) == ev_now(h[i]) && ev_now(h[i]) < u64::MAX,
        opens_under(h, cfg, l, l.acts.take(m), ev_data(h[at]), off, g, p, bad),
        kp_bit(ev_data(h[at]).skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, l, l.acts.take(m), PacketKind::OneRtt, g)->0.rx.hp) == (g % 2 == 1),
        !packet_answered(h, cfg, l, l.acts.take(m), e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, bad),
    ensures
        !each_answered(h, cfg, l, at, m, e),
{
    hide(keys_of);
    hide(kp_bit);
    hide(shows_gen);
    hide(number_under);
    hide(may_update);
    hide(gen_used);
    hide(least_wait);
    reveal(must_try);
    lemma_least_some(h, cfg, l, l.acts.take(m));
    assert(still_due(h, cfg, l, l.acts.take(m), at, g, p.pn));
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# a recovered packet number that is higher than any
//# packet number from the current key phase requires the use of the next
//# packet protection keys.
/// And the near cases stay lawful: a packet of the keys before those in use is not owed once a packet under these came with a number no higher, or
/// three times `least_wait` ago (a server keeps the older for three probe timeouts: what is left of row e4-gen-tried).
#[verifier::spinoff_prover]
pub proof fn lemma_old_keys_after_new_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, pn: u64, i: int, x: nat, lg: Option<u64>)
    requires
        g + 1 == gen_used(a),
        0 <= i < at && h[i] is Recv,
        shows_gen(h, cfg, l, a, ev_data(h[i]), gen_used(a), x, lg),
        pn >= number_under(h, cfg, l, a, ev_data(h[i]), gen_used(a), x, lg) || ev_now(h[at]) >= ev_now(h[i]) + 3 * least_wait(h, cfg, l, a),
    ensures
        !must_try(h, cfg, l, a, at, off, g, PacketKind::OneRtt, pn),
{
    hide(keys_of);
    hide(kp_bit);
    hide(shows_gen);
    hide(number_under);
    hide(may_update);
    hide(gen_used);
    hide(least_wait);
    reveal(must_try);
}

/// No packet that opens under the generation `g`, or is in error there, came before `h[at]`; and `a` is of what came before it.
#[verifier::opaque]
pub open spec fn none_newer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat) -> bool {
    &&& !shown_before(h, cfg, l, a, at, g)
    &&& forall|i: int| 0 <= i < a.len() ==> placed_by(#[trigger] a[i], at)
}

/// The packet at `off` of `h[at]` has the Key Phase bit of generation `g`.
#[verifier::opaque]
pub open spec fn phase_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat) -> bool {
    kp_bit(ev_data(h[at]).skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, l, a, PacketKind::OneRtt, g)->0.rx.hp) == (g % 2 == 1)
}

/// The last clock read of `a` is one of its acts.
proof fn lemma_tick_there(a: Seq<Act>) -> (i: int)
    ensures
        last_tick(a) matches Some(t) ==> 0 <= i < a.len() && a[i] == (Act::Tick { at: t }),
    decreases a.len(),
{
    if a.len() > 0 && !(a.last() is Tick) {
        lemma_tick_there(a.drop_last())
    } else {
        a.len() - 1
    }
}

/// A datagram that came by `a` came before `h[at]`.
#[verifier::spinoff_prover]
proof fn lemma_came_first(a: Seq<Act>, i: int, at: int)
    requires
        came_by(a, i),
        forall|i: int| 0 <= i < a.len() ==> placed_by(#[trigger] a[i], at),
    ensures
        i < at,
{
    let j = lemma_tick_there(a);
    if last_tick(a) is Some && i < last_tick(a)->0 {
        assert(placed_by(a[j], at));
    } else {
        let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Opened { at: b, .. } && b == i);
        assert(placed_by(a[n], at) && takes(a[n], i));
    }
}

/// Without keys nothing opens.
#[verifier::spinoff_prover]
proof fn lemma_no_keys(b: Seq<u8>, ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>)
    requires
        ks.len() == 3 && ks[0] is None && ks[1] is None && ks[2] is None,
    ensures
        quic::protect::rfc_unprotect(b, ks, lg) matches Ok((None, _)),
{
    hide(quic::protect::rfc_open);
    hide(quic::header::rfc_header);
}

/// The master and quic place the packets of a datagram alike.
proof fn lemma_place_same(d: Seq<u8>, off: nat)
    requires
        packet_at(d, off),
    ensures
        quic::api_spec::opened::packet_at(d, off),
{
    let n = choose|n: nat| #[trigger] nth_off(d, n) == off;
    crate::heard_fold::lemma_nth_off(d, n);
    assert(quic::api_spec::opened::nth_off(d, n) == off);
}

/// A packet that came under keys of generation `g` shows `g` in `heard_out`'s words.
#[verifier::spinoff_prover]
proof fn lemma_there_shows(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, off: nat, seen: nat, g: nat, q: u64)
    requires
        came_there(h, cfg, l, a, i, off, seen, g, q),
    ensures
        shows_gen(h, cfg, l, a, ev_data(h[i]), g, off, largest_opened(a.take(seen as int), PacketKind::OneRtt)),
{
    hide(keys_of);
    hide(largest_opened);
    hide(quic::protect::rfc_unprotect);
    lemma_place_same(ev_data(h[i]), off);
    let (k, lg) = (PacketKind::OneRtt, largest_opened(a.take(seen as int), PacketKind::OneRtt));
    if keys_of(h, cfg, l, a, k, g) is None {
        lemma_no_keys(ev_data(h[i]).skip(off as int), Seq::new(3, |i: int| if i == quic::conn::space_idx(k) { keys_of(h, cfg, l, a, k, g) } else { None }),
            Seq::new(3, |i: int| lg));
    }
}

/// What `tries_gen` counts from, `heard_out::shown_before` has.
#[verifier::spinoff_prover]
proof fn lemma_none_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat)
    requires
        none_newer(h, cfg, l, a, at, g),
    ensures
        !gen_shown(h, cfg, l, a, g),
{
    hide(came_there);
    hide(shows_gen);
    reveal(gen_shown);
    reveal(none_newer);
    if gen_shown(h, cfg, l, a, g) {
        let (i, off, seen, q) = choose|i: int, off: nat, seen: nat, q: u64| #[trigger] shows(h, cfg, l, a, i, off, seen, g, q);
        lemma_came_first(a, i, at);
        lemma_there_shows(h, cfg, l, a, i, off, seen, g, q);
        assert(0 <= i && h[i] is Recv) by {
            reveal(came_there);
        }
        assert(shows_gen(h, cfg, l, a, ev_data(h[i]), g, off, largest_opened(a.take(seen as int), PacketKind::OneRtt)));
    }
}

/// While nothing newer came, what `tries_gen` asks for on a packet with the Key Phase bit of `g` is what `must_try` has.
#[verifier::spinoff_prover]
proof fn lemma_asked_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, pn: u64)
    requires
        tries_gen(h, cfg, l, a, PacketKind::OneRtt, g, pn),
        g <= gen_used(a) ==> none_newer(h, cfg, l, a, at, g + 1),
        g + 1 == gen_used(a) ==> app_opened(a) && none_newer(h, cfg, l, a, at, g + 2),
        phase_fits(h, cfg, l, a, at, off, g),
    ensures
        must_try(h, cfg, l, a, at, off, g, PacketKind::OneRtt, pn),
{
    reveal(must_try);
    reveal(none_newer);
    reveal(phase_fits);
}

/// `tries_gen` and what is proved of our server (`heard_out::each_answered`), while no packet under keys newer than those of `g` came: a server deaf to the
/// packet `p` of `h[at]` under keys that `tries_gen` asks for is one that does not answer the datagram. So of our own server, whose
/// datagrams are answered (`all_heard_out`), this much of the clause is proved.
pub proof fn lemma_asked_keys_deaf_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, e: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        p.kind is OneRtt,
        tries_gen(h, cfg, l, l.acts.take(m), p.kind, g, p.pn),
        g <= gen_used(l.acts.take(m)) ==> none_newer(h, cfg, l, l.acts.take(m), at, g + 1),
        g + 1 == gen_used(l.acts.take(m)) ==> app_opened(l.acts.take(m)) && none_newer(h, cfg, l, l.acts.take(m), at, g + 2),
        opens_under(h, cfg, l, l.acts.take(m), ev_data(h[at]), off, g, p, bad),
        phase_fits(h, cfg, l, l.acts.take(m), at, off, g),
        !packet_answered(h, cfg, l, l.acts.take(m), e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, bad),
    ensures
        !each_answered(h, cfg, l, at, m, e),
{
    lemma_asked_must(h, cfg, l, l.acts.take(m), at, off, g, p.pn);
    lemma_one_unanswered(h, cfg, l, at, m, e, off, g, p, bad);
}

proof fn lemma_one_unanswered(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, m: int, e: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        must_try(h, cfg, l, l.acts.take(m), at, off, g, p.kind, p.pn),
        opens_under(h, cfg, l, l.acts.take(m), ev_data(h[at]), off, g, p, bad),
        !packet_answered(h, cfg, l, l.acts.take(m), e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, bad),
    ensures
        !each_answered(h, cfg, l, at, m, e),
{
}

/// The generations that `must_try` names.
#[verifier::spinoff_prover]
proof fn lemma_must_gens(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, pn: u64)
    requires
        must_try(h, cfg, l, a, at, off, g, PacketKind::OneRtt, pn),
    ensures
        g == gen_used(a) || g + 1 == gen_used(a) || g == gen_used(a) + 1 && may_update(a, gen_used(a), pn),
{
    reveal(must_try);
}

/// Nothing newer came: the keys are not over.
#[verifier::spinoff_prover]
proof fn lemma_none_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, g: nat, pn: u64)
    requires
        !gen_shown(h, cfg, l, a, g + 1),
    ensures
        still_tried(h, cfg, l, a, g, pn),
{
    hide(shows);
    reveal(gen_shown);
    reveal(still_tried);
    assert forall|i: int, o: nat, seen: nat, q: u64| #[trigger] shows(h, cfg, l, a, i, o, seen, g + 1, q) implies pn < q && !keys_over(h, cfg, l, a, i) by {
        assert(gen_shown(h, cfg, l, a, g + 1));
    }
}

/// And the clause leaves out none of what is proved there: were a generation that `must_try` names not in `tries_gen`, a packet of newer keys would have come.
pub proof fn lemma_proved_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, pn: u64)
    requires
        must_try(h, cfg, l, a, at, off, g, PacketKind::OneRtt, pn),
        g <= gen_used(a) ==> none_newer(h, cfg, l, a, at, g + 1),
        g + 1 == gen_used(a) ==> none_newer(h, cfg, l, a, at, g + 2),
    ensures
        tries_gen(h, cfg, l, a, PacketKind::OneRtt, g, pn),
{
    lemma_must_gens(h, cfg, l, a, at, off, g, pn);
    if g <= gen_used(a) {
        lemma_none_shown(h, cfg, l, a, at, g + 1);
        lemma_none_still(h, cfg, l, a, g, pn);
        if g + 1 == gen_used(a) {
            lemma_none_shown(h, cfg, l, a, at, g + 2);
        }
    }
}

} // verus!
