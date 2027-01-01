//! Packets a server must drop, and closes it may make, that the statement has the other way (docs/areas, mastercheck).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::excused_run::packet_answered;
#[cfg(verus_keep_ghost)]
use crate::heard_out::*;
#[cfg(verus_keep_ghost)]
use crate::second_out::none_app;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::master::progress::*;
#[cfg(verus_keep_ghost)]
use crate::opens_here::opens_under;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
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

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.5
//# An endpoint SHOULD retain old read keys for no more than three times
//# the PTO after having received a packet protected using the new keys.
/// MM-45 (fixed), which was too strict: once a packet under the new keys came, the old ones need not be tried.
pub proof fn lemma_old_keys_kept_longer_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, gen: nat, pn: u64)
    requires
        gen + 1 == gen_used(a),
        shown_before(h, cfg, l, a, at, gen + 1),
    ensures
        !tries_gen(h, cfg, l, a, at, PacketKind::OneRtt, gen, pn),
{
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST retain old keys until it has successfully
//# unprotected a packet sent using the new keys.
/// MM-190 (fixed), let in by the first cure of MM-45: the server updated its keys, however long ago, no packet of the client under the new ones has
/// come, and it passes over the packet `p` that opens under the old ones. A client that hears of the update late sends such packets.
pub proof fn lemma_old_keys_dropped_unanswered_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain)
    requires
        !over_then(h, cfg, l, b, at),
        gen_sent(a) == gen_got(a) + 1,
        !shown_before(h, cfg, l, a, at, gen_sent(a)),
        p.kind is OneRtt,
        taken_ok(h, cfg, l, a, at, off, gen_got(a), a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen_got(a), read_against(l, a, at, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        !passed_over(h, cfg, l, a, b, at, off, p),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    lemma_owed_open(h, cfg, l, a, b, at, off, gen_got(a), p);
}

/// `tries_gen` was too strict: a second update that no client may send yet, for none of its packets under the keys in use was opened with a lower number
/// (so none was acknowledged, RFC 9001 §6.1), did have to be opened. Our server reads its Key Phase bit as the keys before those.
pub proof fn lemma_hasty_update_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, pn: u64)
    requires
        gen_used(a) > 0,
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { gen, p, .. } ==> !(p.kind is OneRtt && gen == gen_used(a) && p.pn <= pn)),
    ensures
        !tries_gen(h, cfg, l, a, at, PacketKind::OneRtt, gen_used(a) + 1, pn),
{
}

/// And the update a client may send is owed: its number is above one of the packets opened under the keys in use.
pub proof fn lemma_update_left_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, i: int)
    requires
        !over_then(h, cfg, l, b, at),
        0 <= i < a.len() && (a[i] matches Act::Opened { gen, p: q, .. } && q.kind is OneRtt && gen == gen_used(a) && q.pn < p.pn),
        p.kind is OneRtt,
        taken_ok(h, cfg, l, a, at, off, gen_used(a) + 1, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen_used(a) + 1, read_against(l, a, at, p.kind)) matches Ok((Some(q), _)) && q == p,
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
        !over_then(h, cfg, l, b, at),
        tries_gen(h, cfg, l, a, at, p.kind, gen, p.pn),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, read_against(l, a, at, p.kind)) matches Ok((Some(q), _)) && q == p,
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
    &&& tries_gen(h, cfg, l, a, at, p.kind, g, p.pn)
    &&& taken_ok(h, cfg, l, a, at, off, g, a.len(), p) && addressed(h, cfg, l, at, p)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, g, read_against(l, a, at, p.kind)) matches Ok((Some(q), _)) && q == p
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
        tries_gen(h, cfg, l, a, at, p.kind, g, p.pn),
        taken_ok(h, cfg, l, a, at, off, g, a.len(), p) && addressed(h, cfg, l, at, p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, g, read_against(l, a, at, p.kind)) matches Ok((Some(q), _)) && q == p,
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
        !over_then(h, cfg, l, b, at),
        missed(h, cfg, l, a, b, at, off, g, p),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    reveal(missed);
    lemma_owed_open(h, cfg, l, a, b, at, off, g, p);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.1
//# Prior to receiving an acknowledgment
//# for a packet number space, the full packet number MUST be included; it
//# is not to be truncated, as described below.
/// The old rule read the numbers of a connection's first datagram against its first packet's, and so owed this one: `p`, an Initial behind the first that
/// opens against that number and not with none known, its number written shorter than a client with no acknowledgement may (the packet a server now loses).
/// Nothing is owed for it. One that opens with none known is owed as before (`lemma_first_datagram_rest_rejects`).
pub proof fn lemma_read_against_first_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, q: SpecPlain)
    requires
        at == born(l),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, g, largest_opened(a, p.kind)) matches Ok((Some(x), _)) && x == p,
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, g, None) matches Ok((Some(x), _)) && x == q && q != p,
    ensures
        !crate::packets_left::asked_for(h, cfg, l, a, at, off, g, p, false),
        !crate::packets_left::asked_for(h, cfg, l, a, at, off, g, p, true),
{
}

/// Such a number: after packet 300 the octet 0x2c reads as 300, with none known as 44.
proof fn lemma_short_number_read_two_ways_rejects()
    ensures
        quic::pn::rfc_decode_pn(Some(300u64), 0x2c, 8) == 300,
        quic::pn::rfc_decode_pn(None, 0x2c, 8) == 44,
{
    reveal_with_fuel(vstd::arithmetic::power2::pow2, 1);
    vstd::arithmetic::power2::lemma2_to64();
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
        !over_then(h, cfg, ls[0], in_turn(h, ls[0], at), at),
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
        !over_then(h, cfg, ls[0], in_turn(h, ls[0], at), at),
        ls.len() == 1,
        0 <= at < h.len() && h[at] is Recv && !unlucky_turn(h, ls, at),
        born_with(h, ls[0], at) && !gone_by(ls[0], at) && takes_from(h, ls[0].acts.take(1), ev_peer(h[at])),
        !ends_in_ended_token(h, cfg, ls, at),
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
        !(end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a)),
        left_behind(h, cfg, l, a),
        closed_by_us(h, a) is None,
        !closed_by_them(h, a) && !spent(h, cfg, l, a) && may_answer(h, cfg, l, a),
        !close_in(a, k) && keys_of(h, cfg, l, a, k, 0) is Some && !space_done(h, cfg, l, a, k),
        k is OneRtt ==> hs_complete(h, cfg, l, a),
        k is Handshake ==> hs_offered(h, cfg, l, a),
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
/// MM-68 (fixed): a server repeats its close though no datagram attributed to the connection came since the last.
pub proof fn lemma_closes_unlimited_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        closed_by_us(h, a) is Some,
        !heard_since(h, l, a, at),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

#[verifier::spinoff_prover]
proof fn lemma_act_again(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        closed_by_us(h, a) is Some,
    ensures
        heard_since(h, l, a, at),
{
}

/// A life that is `life_ok` said its close again only for a datagram that came since.
pub proof fn lemma_life_again(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        closes_kept(h, l),
{
    hide(act_ok);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, .. } ==> closed_by_us(h, l.acts.take(i)) is Some
        ==> heard_since(h, l, l.acts.take(i), at)) by {
        if let Act::Sent { at, ps, gens } = l.acts[i] {
            assert(act_ok(h, cfg, l, l.acts.take(i), l.acts[i]));
            if closed_by_us(h, l.acts.take(i)) is Some {
                lemma_act_again(h, cfg, l, l.acts.take(i), at, ps, gens);
            }
        }
    }
}

/// And lives with one that repeated its close for nothing are no proved account.
pub proof fn lemma_close_again_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { at, .. } && closed_by_us(h, ls[k].acts.take(n)) is Some && !heard_since(h, ls[k], ls[k].acts.take(n), at),
    ensures
        !accounts_woven(h, cfg, ls),
{
    assert(!closes_kept(h, ls[k]));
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
pub proof fn lemma_old_keys_deaf_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, at: int, m: int, e: int, off: nat, g: nat, p: SpecPlain, bad: bool)
    requires
        p.kind is OneRtt,
        g + 1 == gen_used(l.acts.take(m)),
        !shown_before(h, cfg, l, l.acts.take(m), at, gen_used(l.acts.take(m))),
        opens_under(h, cfg, l, l.acts.take(m), ev_data(h[at]), off, g, p, bad),
        kp_bit(ev_data(h[at]).skip(off as int), 1 + quic::cid::LOCAL_CID_LEN as nat, keys_of(h, cfg, l, l.acts.take(m), PacketKind::OneRtt, g)->0.rx.hp) == (g % 2 == 1),
        !packet_answered(h, cfg, l, y, l.acts.take(m), e as nat, at, ev_data(h[at]), ev_peer(h[at]), off, p, bad),
    ensures
        !each_answered(h, cfg, l, y, at, m, e),
{
    reveal(must_try);
}

/// And the near case stays lawful: once a packet under the keys in use came, and they were in use at the turn's clock read, the statement asks
/// nothing of those before them (how long a server tries them then is what is left of row e4-gen-tried).
pub proof fn lemma_old_keys_after_new_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, g: nat, pn: u64)
    requires
        g + 1 == gen_used(a),
        shown_before(h, cfg, l, a, at, gen_used(a)),
        gen_used(crate::received::at_read(h, l, at)) == gen_used(a),
    ensures
        !must_try(h, cfg, l, a, at, off, g, PacketKind::OneRtt, pn),
{
    reveal(must_try);
}

} // verus!
