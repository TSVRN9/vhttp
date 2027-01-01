//! `master::act_ok` of every act of a life, and so the middle conjunct of `life_ok`: one lemma for each arm, then by cases
//! (docs/areas/cl-actok.md). What an arm asks is split in two: what the clauses of `accounts_proved` and `recovery_proved` give, and what
//! they do not, which the `*_left` predicates here name, no more than that. An arm is done when its `_left` is `true`.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::order_run::viewed;
use crate::shut_after::{idle_since, lemma_idle_why, lemma_shut_sent, lemma_told_why, lemma_unacked_go, shut_sent, told_why, unacked_before, walked_at};
use crate::aborted::*;
#[allow(unused_imports)]
use crate::came::*;
#[allow(unused_imports)]
use crate::critic::acts::may_go_on;
#[allow(unused_imports)]
use crate::heard::*;
#[allow(unused_imports)]
use crate::kept_paths::*;
use crate::lives::ticks_ok;
#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::paths_home::{burst_fits, counts_right, lost_counted};
use crate::paths_fits::path_fits;
use crate::paths_fits_run::data_fits;
use crate::sent_aimed::{aimed, goes_there};
use crate::paths_met_run::uncut;
#[allow(unused_imports)]
use crate::outs::all_fresh;
#[allow(unused_imports)]
use crate::rested::*;
#[allow(unused_imports)]
use crate::news::{dgram_news, dgrams_news};
use crate::sent_from::*;
#[allow(unused_imports)]
use crate::sent_order::*;
#[allow(unused_imports)]
use crate::credit_open::*;
#[allow(unused_imports)]
use crate::close_said::*;
use crate::ids_count::*;
use crate::keys_live::{keys_there, lemma_keys_there};
use crate::one_road::road_let;
use crate::pathed::follows;
use crate::roads::off_road;
use crate::sent_ids::*;
#[allow(unused_imports)]
use crate::sent_shut::*;
#[allow(unused_imports)]
use crate::sent_known::*;
use vstd::arithmetic::power2::pow2;
use crate::story::{accounted_by, Story};
#[allow(unused_imports)]
use crate::shut_ticks::*;
use crate::strip::{same_life, same_lives};
#[allow(unused_imports)]
use crate::home_fits::{none_kept, takes_reserve, weighs_any};
#[allow(unused_imports)]
use crate::stay_sent::{window_had, windows_fit};
#[allow(unused_imports)]
use crate::recs::all_close;
use crate::theorem::*;
#[allow(unused_imports)]
use crate::whole_heard::*;
#[allow(unused_imports)]
use crate::woven::{plain_acts, whole, whole_of};
#[cfg(verus_keep_ghost)]
use h3::conn::ctrl_preamble;
#[cfg(verus_keep_ghost)]
use quic::ack_track::ack_delay_field;
#[allow(unused_imports)]
use quic::api::recovery::BURST;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::loss_delay_spec;
#[allow(unused_imports)]
use quic::api_spec::conn_api::SpecPathRtt;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
#[allow(unused_imports)]
use quic::codes::*;
#[allow(unused_imports)]
use quic::datagram::SpecOutPacket;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::pn::pn_len_ok;
#[cfg(verus_keep_ghost)]
use quic::protect::protect_ok;

verus! {

// =====================================================================================================================
// What is left
// =====================================================================================================================

/// The client stays at one address: loss recovery's clauses are proved of such a life (row mm-rec-paths).
pub open spec fn stays(h: Seq<Ev>, l: Life) -> bool {
    exists|x: Addr| #[trigger] one_address(h, l, x)
}

/// Every persistent congestion that the acts `a` showed was counted: of `losses_counted`, what is not proved (carryover mm-persist-all).
pub open spec fn persists_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|to: Addr, i: int, j: int| #[trigger] persistent_seen(h, cfg, l, a, to, i, j) ==> persisted(h, a, to, i, j)
}

/// What is proved of every life at the datagram `h[at]`, however often its client moved: the burst limit (`paths_burst`), and that the
/// controller has taken every loss, unless the datagram may take of the records kept for probes (`paths_kept`).
spec fn paths_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    weighs_any(h, at, ps) ==> {
        &&& burst(h, cfg, l, a, false) + ps_flight(ps) <= BURST || probes(h, a) > 0 && can_probe(ps)
        &&& none_kept(h, cfg, l, a) || takes_reserve(ps) || probes(h, a) > 0 && can_probe(ps)
    }
}

/// Of where the datagram `h[at]` goes, and of its window and the burst limit, what is not proved (carryover mm-persist-all, mm-rec-paths).
#[verifier::opaque]
pub open spec fn window_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    let to = ev_peer(h[at]);
    if stays(h, l) {
        // mm-persist-all
        &&& weighs_any(h, at, ps) ==> persists_counted(h, cfg, l, a) || probes(h, a) > 0 && can_probe(ps)
    } else {
        // mm-rec-paths
        &&& to == current_path(h, cfg, l, a) || forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames)
        &&& weighs_any(h, at, ps) ==> (losses_counted(h, cfg, l, a) || !takes_reserve(ps) && persists_counted(h, cfg, l, a)) && flight_bytes(
            h,
            cfg,
            l,
            a,
            to,
        ) + ps_flight(ps) <= cc(h, a, to).cwnd || probes(h, a) > 0 && can_probe(ps)
    }
}

pub open spec fn sent_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    window_left(h, cfg, l, a, at, ps)
}

/// Of a datagram sent after `a` to a client that has used several addresses: what stays open where the run shows that it fit its
/// path's window (`paths_fits_run::data_fits`) and went where it may (`sent_aimed::aimed`). Where one that only closes went
/// (`window_left`), and that persistent congestion was counted by then.
pub open spec fn window_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    &&& only_closes(ps) ==> ev_peer(h[at]) == current_path(h, cfg, l, a) || forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames)
    &&& weighs_any(h, at, ps) ==> persists_counted(h, cfg, l, a) || probes(h, a) > 0 && can_probe(ps)
}

/// What stays open of act `n` of life `l`, of a client with several addresses, besides what `paths_join` proves: a window's growth nothing,
/// if `uncut` (`paths_met_run::uncut`), a datagram sent `window_held` of its window.
pub open spec fn act_left_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, uncut: bool, walked: bool) -> bool {
    &&& 0 < n
    &&& !stays(h, l)
    &&& match l.acts[n] {
        Act::Counted { .. } => uncut,
        Act::Sent { at, ps, gens } => order_left(h, cfg, l, n, walked) && window_held(h, cfg, l, l.acts.take(n), at, ps),
        _ => false,
    }
}

/// `act_ok` of act `n` of life `l`.
#[verifier::opaque]
pub open spec fn act_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    act_ok(h, cfg, l, l.acts.take(n), l.acts[n])
}

/// Of the order of the acts: what is not proved (carryover mm-rec-paths, mm-quits-settled). Nothing of an act that `walked` says is
/// proved on every path: one that no datagram has closed the connection before (`order_run::viewed`), or that is or follows a datagram
/// sent after the connection was open (`shut_after::shut_sent`), or finds that the client closed or the reason of a close not yet sent
/// (`shut_after::told_why`), or comes after a packet with no ACK frame (`shut_after::unacked_before`).
#[verifier::opaque]
pub open spec fn order_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, walked: bool) -> bool {
    // mm-rec-paths; mm-quits-settled: a connection that does nothing more but close: a clock read where its end is not told
    is_turning(l.acts[n]) && (!stays(h, l) || quits(l.acts, n) && match l.acts[n] {
        Act::Tick { at } => went_silent(h, l.acts.take(n), at),
        _ => false,
    }) && !walked ==> may_go_on(h, cfg, l, l.acts.take(n)) || shuts(h, cfg, l, l.acts.take(n), l.acts[n])
}

/// What `order_left` says of act `n`.
#[verifier::opaque]
pub open spec fn turn_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    may_go_on(h, cfg, l, l.acts.take(n)) || shuts(h, cfg, l, l.acts.take(n), l.acts[n])
}

/// The acts before which all that the last packet decided is done.
pub open spec fn is_turning(x: Act) -> bool {
    x is Tick || x is Opened || x is Sent
}

/// Of an `Acked` of a client that does not stay, what is not proved (carryover mm-rec-paths): its space is in use, and the last packet opened acknowledged it.
/// That it left, counts and was not decided before is `decided_once`'s.
pub open spec fn acked_rest(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    find_pkt(pkts(h, a), k, pn) matches Some(y) ==> !discarded(h, cfg, l, a, k) && fated(h, cfg, l, a, y) == Some(false)
}

/// ... and of a `Lost`: its space is in use, the round trip it names is the one it was lost by, and why it was (`master::lost_ok`).
pub open spec fn lost_rest(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, est: SpecPathRtt) -> bool {
    find_pkt(pkts(h, a), k, pn) matches Some(x) ==> !discarded(h, cfg, l, a, k) && est == est_lost(h, cfg, l, a, x, x.to) && {
        ||| fated(h, cfg, l, a, x) == Some(true)
        ||| fated(h, cfg, l, a, x) is None && overtaken(
            x,
            top_named(frames_in(h, a), k),
            time_of(h, a),
            loss_delay_spec(rtt(h, cfg, l, a, current_path(h, cfg, l, a))),
        )
        ||| fated(h, cfg, l, a, x) is None && x.eliciting && exists|j: PacketKind| #[trigger] unprobed(h, cfg, l, a, j) && !discarded(h, cfg, l, a, j)
    }
}

/// Of loss recovery's acts: what is not proved (carryover mm-rec-paths).
#[verifier::opaque]
pub open spec fn verdict_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    let a = l.acts.take(n);
    match l.acts[n] {
        Act::Acked { k, pn } => stays(h, l) || acked_rest(h, cfg, l, a, k, pn),
        Act::Lost { k, pn, est } => stays(h, l) || lost_rest(h, cfg, l, a, k, pn, est),
        Act::Pto { .. } | Act::Persist { .. } => stays(h, l),
        // of a client that does not stay, a count that does not grow the window is proved (`paths_counted`)
        Act::Counted { grow, .. } => grow ==> stays(h, l),
        _ => true,
    }
}

/// `Gone`: what is not proved (carryover e5-deadlines).
#[verifier::opaque]
pub open spec fn gone_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    crate::gone_idle::gone_excused(h, cfg, l, a, at) ==> gone_ok(h, cfg, l, a)
}

/// `Act::Path`: what of `path_ok` is not proved (carryover mm-path-act), of one right after a packet that moves a connection: that the
/// connection cannot use that packet's path, and that where it says it is, is where it was or a path it may go on at. That the act stands
/// right after the packet and names another address than its, `roads::off_road` has.
#[verifier::opaque]
pub open spec fn path_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    let x = current_path(h, cfg, l, a);
    let was = current_path(h, cfg, l, a.drop_last());
    &&& a.len() > 1 && follows(a)
    &&& unusable(h, cfg, l, a, x)
    &&& to == was || validated(h, a, to) && !unusable(h, cfg, l, a, to) && unusable(h, cfg, l, a, was)
}

/// Of act `n` of life `l`: what of `act_ok` is not proved (carryover mm-rec-paths, mm-path-act, and those of the arms).
pub open spec fn act_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, walked: bool) -> bool {
    &&& order_left(h, cfg, l, n, walked)
    &&& match l.acts[n] {
        Act::Tick { .. } | Act::Opened { .. } | Act::Refused { .. } | Act::Tls { .. } | Act::Read { .. } | Act::Reply { .. } | Act::Reset { .. } => true,
        // mm-rec-paths: all of it, of a client that does not stay at one address
        Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => verdict_left(h, cfg, l, n) || act_fine(
            h,
            cfg,
            l,
            n,
        ),
        Act::Sent { at, ps, gens } => sent_left(h, cfg, l, l.acts.take(n), at, ps, gens),
        // no life has one: the server forgets no path (`kept_paths`)
        Act::Dropped { .. } => true,
        // mm-path-act: a run writes it (`pathed`), and why it stands there is in `roads_told`
        Act::Path { to } => path_left(h, cfg, l, l.acts.take(n), to) || act_fine(h, cfg, l, n),
        // e5-deadlines: but of a connection to one address that its time alone ended (`gone_idle::gone_timed`)
        Act::Gone { at } => gone_left(h, cfg, l, l.acts.take(n), at),
    }
}

// =====================================================================================================================
// What is proved, of one life
// =====================================================================================================================

/// The clauses of `accounts_proved` and `recovery_proved` on one life that the arms use, and four that `story::accounted_by` has of the
/// lives without loss recovery's acts only (`outs::lives_told`); `whole_heard::lemma_whole_heard` has them of the whole ones.
#[verifier::opaque]
pub open spec fn life_had(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& closes_known(h, cfg, l) && errors_end(h, cfg, l) && dgrams_sealed(h, cfg, l) && acts_rested(h, l)
    &&& l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused)
    &&& life_timed(h, l) && numbers_rise(h, l) && credit_kept(h, cfg, l) && causes_kept(h, l) && ids_numbered(h, l) && close_last(l)
    &&& reads_heard(h, l) && replies_owed(h, cfg, l) && crypto_said(h, cfg, l) && crypto_given(h, cfg, l) && params_told(h, cfg, l)
    &&& room_kept(h, l) && amp_kept(h, cfg, l) && echoes_kept(h, l) && closes_kept(h, l)
    &&& rulings_kept(h, cfg, l) && (stays(h, l) ==> probes_let(h, cfg, l) && grows_met(h, cfg, l)) && windows_fit(h, cfg, l)
    &&& ends_there(h, l) && all_came(h, cfg, l) && acts_heard(h, cfg, l) && all_fresh(h, cfg, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l) && dgrams_under(h, l)
    &&& dgrams_news(l) && crate::asks::dgrams_asked(h, l) && crate::goaway_sent::goaways_after(h, l) && aborts_let(h, cfg, l) && crate::one_id::one_list(l) && ids_counted(h, cfg, l) && credits_opened(h, l) && closes_ok_all(h, cfg, l) && crate::born_on::begun_asked(h, l) && none_dropped(l)
    &&& crate::client_reset::acts_reset(h, l) && crate::spent::dgrams_unspent(h, cfg, l) && dgrams_shut(h, l) && theirs_last(h, cfg, l) && crate::refused_when::refused_up(h, cfg, l) && keys_there(h, cfg, l) && stays_home(h, l)
    &&& crate::late_reply::replies_timely(h, l) && ticks_shut(h, cfg, l)
    &&& crate::gone_idle::gone_timed(h, cfg, l)
    &&& refused_live(h, cfg, l) && burst_fits(h, cfg, l) && lost_counted(h, cfg, l) && counts_right(h, cfg, l) && decided_once(h, l)
    &&& crate::quits_told::quits_told(h, cfg, l)
    &&& resets_unreplied(l)
    &&& crate::linked_all::sent_hushed(h, l.acts)
}

// =====================================================================================================================
// The arms
// =====================================================================================================================

/// `frame_ok`.
#[verifier::opaque]
spec fn frame_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame) -> bool {
    frame_ok(h, cfg, l, a, s, k, pn, to, f)
}

/// What is proved of a frame.
#[verifier::opaque]
spec fn frame_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame) -> bool {
    &&& f matches SpecFrame::PathResponse(x) ==> times_at(s, f, to) < times_at(frames_in(h, a), SpecFrame::PathChallenge(x), to)
    &&& stream_said(h, cfg, l, a, f)
    &&& crypto_piece(tls(h, cfg, l, a).1, k, f)
    &&& frame_caused(a, frames_in(h, a), k, f)
    &&& frame_within(tls(h, cfg, l, a).1, frames_in(h, a), s, Fr { k, pn, now: 0, peer: arbitrary(), f })
    &&& f matches SpecFrame::ConnectionClose { frame_type, reason, .. } ==> frame_type == 0 && reason.len() == 0
    &&& frame_known(h, cfg, l, a, k, f)
    &&& frame_timed(h, cfg, a, k, f)
    &&& frame_ordered(cfg, s, f)
    &&& crate::goaway_sent::goaway_let(h, a, f)
    &&& abort_let(h, cfg, l, a, f)
    &&& f matches SpecFrame::NewConnectionId { seq, cid, .. } ==> id_numbered(s, seq, cid)
    &&& crate::one_id::frame_single(h, l, a, s, f) && id_counted(h, cfg, l, a, s, f) && credit_opened(h, a, f) && close_fine(h, cfg, l, a, k, f)
}

/// What is proved of a STREAM frame, but for its order.
#[verifier::spinoff_prover]
proof fn lemma_stream_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        frame_had(h, cfg, l, a, s, k, pn, to, f),
    ensures
        stream_said(h, cfg, l, a, f),
        crate::goaway_sent::goaway_let(h, a, f),
        frame_within(tls(h, cfg, l, a).1, frames_in(h, a), s, Fr { k, pn, now: 0, peer: arbitrary(), f }),
{
    reveal(frame_had);
}

#[verifier::spinoff_prover]
proof fn lemma_stream_order(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        frame_had(h, cfg, l, a, s, k, pn, to, f),
    ensures
        f matches SpecFrame::Stream { stream_id, .. } ==> !reset_by(s, stream_id),
{
    reveal(frame_had);
}

/// A STREAM frame.
#[verifier::spinoff_prover]
proof fn lemma_stream_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        f is Stream,
        !told_first(h, a, f) && !all_through(h, a, f->Stream_stream_id),
        !reset_by(s, f->Stream_stream_id),
        stream_said(h, cfg, l, a, f),
        crate::goaway_sent::goaway_let(h, a, f),
        frame_within(tls(h, cfg, l, a).1, frames_in(h, a), s, Fr { k, pn, now: 0, peer: arbitrary(), f }),
    ensures
        frame_fine(h, cfg, l, a, s, k, pn, to, f),
{
    reveal(frame_fine);
}

/// Any other frame.
#[verifier::spinoff_prover]
proof fn lemma_other_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        !(f is Stream),
        frame_had(h, cfg, l, a, s, k, pn, to, f),
        f matches SpecFrame::ResetStream { stream_id, error_code, .. } ==> !all_through(h, a, stream_id) && (error_code == h3::codes::H3_REQUEST_REJECTED ==> !was_replied(a, stream_id)),
    ensures
        frame_fine(h, cfg, l, a, s, k, pn, to, f),
{
    reveal(frame_fine);
    reveal(frame_had);
    reveal(read_reason);
    reveal(answer_given_up);
    reveal(over_there);
    reveal(id_counted);
    reveal(credit_opened);
    reveal(close_fine);
    if let SpecFrame::NewConnectionId { seq, retire_prior_to, .. } = f {
        // no more than the client allows, counted before any is retired (RFC 9000 §5.1.1)
        our_seqs(s, frames_in(h, a)).insert(seq).lemma_len_filter(|q: u64| q >= retire_prior_to);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_frame_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        replies_owed(h, cfg, l),
        dgrams_ordered(h, cfg, l),
        0 <= n <= l.acts.len(),
        frames_out(h, l.acts.take(n)).is_prefix_of(s),
        frame_had(h, cfg, l, l.acts.take(n), s, k, pn, to, f),
        f is Stream ==> !told_first(h, l.acts.take(n), f) && crate::cut_let::counted_on(h, l.acts.take(n), f->Stream_stream_id),
        f matches SpecFrame::ResetStream { stream_id, .. } ==> !all_through(h, l.acts.take(n), stream_id),
        f matches SpecFrame::ResetStream { stream_id, error_code, .. } ==> error_code == h3::codes::H3_REQUEST_REJECTED ==> !was_replied(
            l.acts.take(n), stream_id),
    ensures
        frame_fine(h, cfg, l, l.acts.take(n), s, k, pn, to, f),
{
    let a = l.acts.take(n);
    if f is Stream {
        let id = f->Stream_stream_id;
        lemma_stream_had(h, cfg, l, a, s, k, pn, to, f);
        lemma_stream_order(h, cfg, l, a, s, k, pn, to, f);
        assert(!reset_by(frames_out(h, a), id)) by {
            if reset_by(frames_out(h, a), id) {
                let fo = frames_out(h, a);
                let i = choose|i: int| 0 <= i < fo.len() && ((#[trigger] fo[i]).f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
                assert(s[i] == fo[i]);
            }
        }
        crate::cut_let::lemma_stream_let(h, cfg, l, n, f);
        lemma_stream_arm(h, cfg, l, a, s, k, pn, to, f);
    } else {
        lemma_other_arm(h, cfg, l, a, s, k, pn, to, f);
    }
}

/// The numbers of the packets sent after the acts `a` lie past those of their space sent before.
#[verifier::spinoff_prover]
pub proof fn lemma_pkts_prefix(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        pkts(h, a.take(n)).is_prefix_of(pkts(h, a)),
    decreases a.len(),
{
    if n < a.len() {
        lemma_pkts_prefix(h, a.drop_last(), n);
        assert(a.drop_last().take(n) =~= a.take(n));
        let (x, y) = (pkts(h, a.drop_last()), pkts(h, a));
        assert(x.is_prefix_of(y));
        assert(pkts(h, a.take(n)) =~= y.take(pkts(h, a.take(n)).len() as int));
    } else {
        assert(a.take(n) =~= a);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_numbers_arm(h: Seq<Ev>, l: Life, n: int, j: int)
    requires
        numbers_rise(h, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
    ensures
        ({
            let (b, p) = (pkts(h, l.acts.take(n)), l.acts[n]->Sent_ps[j]);
            forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]).k == p.kind ==> b[i].pn < p.pn
        }),
{
    let (a, a2) = (l.acts.take(n), l.acts.take(n + 1));
    let p = l.acts[n]->Sent_ps[j];
    assert(a2.drop_last() =~= a && a2.last() == l.acts[n]);
    lemma_pkts_prefix(h, l.acts, n + 1);
    let (b, c, all) = (pkts(h, a), pkts(h, a2), pkts(h, l.acts));
    let m = b.len() + j;
    assert(c[m].k == p.kind && c[m].pn == p.pn);
    assert(all[m] == c[m]) by {
        assert(all.take(c.len() as int)[m] == all[m]);
    }
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]).k == p.kind implies b[i].pn < p.pn by {
        assert(c[i] == b[i]);
        assert(all.take(c.len() as int)[i] == all[i]);
        assert(all[i].k == all[m].k);
    }
}

/// What is proved of packet `j` of `ps`.
#[verifier::opaque]
spec fn packet_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int) -> bool {
    let p = ps[j];
    &&& keys_of(h, cfg, l, a, p.kind, gens[j]) is Some && !space_done(h, cfg, l, a, p.kind)
    &&& gen_ok(h, cfg, l, a, p, gens[j])
    &&& sealed(a, p.kind, gens[j]) < conf_limit()
    &&& forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == p.kind ==> pkts(h, a)[i].pn < p.pn
    &&& forall|i: int| 0 <= i < j ==> !((#[trigger] ps[i]).kind is OneRtt)
    &&& p.kind is OneRtt || tp_ok(h, cfg, l, p.scid)
    &&& protect_ok(p) && numbered(h, a, p) && packet_under(h, a, p, only_closes(ps)) && road_let(h, a, to, p.dcid)
    &&& forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != p.kind && ps[i].dcid == p.dcid
    &&& forall|i: int| 0 <= i < p.frames.len() ==> frame_had(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), p.kind, p.pn, to, #[trigger] p.frames[i])
}

/// Frame `i` of packet `j` of act `n`.
#[verifier::spinoff_prover]
proof fn lemma_frame_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, i: int)
    requires
        replies_owed(h, cfg, l) && crypto_said(h, cfg, l) && causes_kept(h, l) && echoes_kept(h, l) && crate::goaway_sent::goaways_after(h, l) && aborts_let(h, cfg, l) && ids_numbered(h, l) && crate::one_id::one_list(l) && ids_counted(h, cfg, l) && credits_opened(h, l) && credit_kept(h, cfg, l) && closes_known(h, cfg, l) && closes_ok_all(h, cfg, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        0 <= i < l.acts[n]->Sent_ps[j].frames.len(),
    ensures
        ({
            let (at, ps) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
            let a = l.acts.take(n);
            frame_had(h, cfg, l, a, sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i), ps[j].kind, ps[j].pn, ev_peer(h[at]), ps[j].frames[i])
        }),
{
    reveal(frame_had);
    let a = l.acts.take(n);
    let (at, ps) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    assert(says_owed(h, cfg, l, a, l.acts[n]));
    assert(stream_said(h, cfg, l, a, ps[j].frames[i]));
    assert(speaks_tls(h, cfg, l, a, l.acts[n]));
    assert(crypto_piece(tls(h, cfg, l, a).1, ps[j].kind, ps[j].frames[i]));
    assert(frame_caused(a, frames_in(h, a), ps[j].kind, ps[j].frames[i]));
    assert(frame_within(tls(h, cfg, l, a).1, frames_in(h, a), sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i), fr_at(ps, j, i)));
    assert(dgram_closes(h, cfg, l, a, ps));
    assert(dgram_known(h, cfg, l, a, at, ps)) by {
        reveal(dgrams_known);
    }
    lemma_known_frame(h, cfg, l, a, at, ps, j, i);
    assert(dgram_from(h, cfg, a, at, ps)) by {
        reveal(dgrams_from);
    }
    lemma_from_frame(h, cfg, a, at, ps, j, i);
    lemma_ordered_frame(h, cfg, l, n, j, i);
    assert(echoes_ok(h, a, l.acts[n]));
    reveal(echoes_ok);
    assert(crate::goaway_sent::dgram_goaway(h, a, ps)) by {
        reveal(crate::goaway_sent::goaways_after);
    }
    assert(dgram_aborts(h, cfg, l, a, ps)) by {
        reveal(aborts_let);
    }
    assert(dgram_numbered(h, a, ev_now(h[at]), ev_peer(h[at]), ps));
    let _ = fr_at(ps, j, i).f;
    crate::one_id::lemma_single_frame(h, l, n, j, i);
    lemma_counted_frame(h, cfg, l, n, j, i);
    lemma_opened_frame(h, l, n, j, i);
    lemma_fine_frame(h, cfg, l, n, j, i);
}

#[verifier::spinoff_prover]
proof fn lemma_packet_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int)
    requires
        dgrams_sealed(h, cfg, l) && room_kept(h, l) && numbers_rise(h, l) && params_told(h, cfg, l),
        replies_owed(h, cfg, l) && crypto_said(h, cfg, l) && causes_kept(h, l) && echoes_kept(h, l) && crate::goaway_sent::goaways_after(h, l) && aborts_let(h, cfg, l) && ids_numbered(h, l) && crate::one_id::one_list(l) && ids_counted(h, cfg, l) && credits_opened(h, l) && credit_kept(h, cfg, l) && closes_known(h, cfg, l) && closes_ok_all(h, cfg, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l) && dgrams_under(h, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
    ensures
        ({
            let (at, ps) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
            packet_had(h, cfg, l, l.acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps, l.acts[n]->Sent_gens, j)
        }),
{
    reveal(packet_had);
    let a = l.acts.take(n);
    let (at, ps, gens) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens);
    assert(sealed_ok(h, cfg, l, a, at, ps, gens));
    assert(room_for(h, a, ps, gens));
    lemma_numbers_arm(h, l, n, j);
    assert(dgram_known(h, cfg, l, a, at, ps)) by {
        reveal(dgrams_known);
    }
    lemma_known_packet(h, cfg, l, a, at, ps, j);
    assert(dgram_from(h, cfg, a, at, ps)) by {
        reveal(dgrams_from);
    }
    lemma_from_packet(h, cfg, a, at, ps, j);
    lemma_under_packet(h, l, n, j);
    assert forall|i: int| 0 <= i < ps[j].frames.len() implies frame_had(
        h,
        cfg,
        l,
        a,
        sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i),
        ps[j].kind,
        ps[j].pn,
        ev_peer(h[at]),
        #[trigger] ps[j].frames[i],
    ) by {
        lemma_frame_had(h, cfg, l, n, j, i);
    }
}

/// `packet_allowed`.
#[verifier::opaque]
spec fn packet_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int) -> bool {
    packet_allowed(h, cfg, l, a, now, to, ps, gens, j)
}

/// `cut_let::lemma_cut_let`, of packet `j`.
#[verifier::opaque]
spec fn cuts_let(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>, j: int) -> bool {
    forall|i: int| 0 <= i < ps[j].frames.len() ==> ((#[trigger] ps[j].frames[i]) matches SpecFrame::ResetStream { stream_id, .. } ==> crate::cut_let::counted_on(
        h, a, stream_id) ==> !all_through(h, a, stream_id))
}

#[verifier::spinoff_prover]
proof fn lemma_cuts_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int)
    requires
        life_had(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        crate::hushed::hushed(h, l.acts.take(n), l.acts[n]->Sent_ps),
    ensures
        cuts_let(h, l.acts.take(n), l.acts[n]->Sent_ps, j),
{
    reveal(cuts_let);
    let (a, ps) = (l.acts.take(n), l.acts[n]->Sent_ps);
    assert(replies_owed(h, cfg, l) && dgrams_ordered(h, cfg, l)) by {
        reveal(life_had);
    }
    assert forall|i: int| 0 <= i < ps[j].frames.len() implies ((#[trigger] ps[j].frames[i]) matches SpecFrame::ResetStream { stream_id, .. } ==>
        crate::cut_let::counted_on(h, a, stream_id) ==> !all_through(h, a, stream_id)) by {
        assert(crate::hushed::says_new(h, a, ps[j].frames[i])) by {
            reveal(crate::hushed::hushed);
        }
        crate::cut_let::lemma_cut_let(h, cfg, l, n, j, i);
    }
}

/// `resets_unreplied`, of the datagram that act `n` is: no reply before it either.
#[verifier::spinoff_prover]
proof fn lemma_unreplied_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
    ensures
        crate::master::unreplied(l.acts.take(n), l.acts[n]->Sent_ps),
{
    let (a, ps) = (l.acts.take(n), l.acts[n]->Sent_ps);
    assert(resets_unreplied(l)) by {
        reveal(life_had);
    }
    reveal(resets_unreplied);
    reveal(crate::master::unreplied);
    assert(crate::master::unreplied(l.acts, ps));
    assert forall|y: u64| #[trigger] was_replied(a, y) implies was_replied(l.acts, y) by {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Reply { id: y });
        assert(l.acts[i] == a[i]);
    }
}

/// The frames of packet `j`.
#[verifier::opaque]
spec fn frames_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int) -> bool {
    forall|i: int| 0 <= i < ps[j].frames.len() ==> frame_fine(
        h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, #[trigger] ps[j].frames[i])
}

#[verifier::spinoff_prover]
proof fn lemma_frames_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        replies_owed(h, cfg, l),
        dgrams_ordered(h, cfg, l),
        0 <= n <= l.acts.len(),
        0 <= j < ps.len(),
        packet_had(h, cfg, l, l.acts.take(n), now, to, ps, gens, j),
        crate::linked_all::calm(h, l.acts.take(n), ps),
        cuts_let(h, l.acts.take(n), ps, j),
        crate::master::unreplied(l.acts.take(n), ps),
    ensures
        frames_fine(h, cfg, l, l.acts.take(n), now, to, ps, j),
{
    let a = l.acts.take(n);
    reveal(frames_fine);
    assert forall|i: int| 0 <= i < ps[j].frames.len() implies frame_fine(
        h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, #[trigger] ps[j].frames[i]) by {
        lemma_frame_at(h, cfg, l, n, now, to, ps, gens, j, i);
    }
}

/// Frame `i` of packet `j`.
#[verifier::spinoff_prover]
proof fn lemma_frame_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        replies_owed(h, cfg, l),
        dgrams_ordered(h, cfg, l),
        0 <= n <= l.acts.len(),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        packet_had(h, cfg, l, l.acts.take(n), now, to, ps, gens, j),
        crate::linked_all::calm(h, l.acts.take(n), ps),
        cuts_let(h, l.acts.take(n), ps, j),
        crate::master::unreplied(l.acts.take(n), ps),
    ensures
        frame_fine(h, cfg, l, l.acts.take(n), sent_before(h, l.acts.take(n), now, to, ps, j, i), ps[j].kind, ps[j].pn, to, ps[j].frames[i]),
{
    let a = l.acts.take(n);
    let (f, s) = (ps[j].frames[i], sent_before(h, a, now, to, ps, j, i));
    assert(frame_had(h, cfg, l, a, s, ps[j].kind, ps[j].pn, to, f)) by {
        reveal(packet_had);
    }
    assert(f is Stream ==> !told_first(h, a, f)) by {
        reveal(crate::hushed::hushed);
    }
    if f is Stream || f is ResetStream {
        assert(!all_close(ps)) by {
            assert(!(ps[j].frames[i] is ConnectionClose));
        }
        let id = if f is Stream { f->Stream_stream_id } else { f->ResetStream_stream_id };
        crate::linked_all::lemma_settled_counts(h, a, id);
    }
    assert(frames_out(h, a).is_prefix_of(s)) by {
        assert(frames_out(h, a) =~= s.take(frames_out(h, a).len() as int));
    }
    assert(f matches SpecFrame::ResetStream { stream_id, .. } ==> crate::cut_let::counted_on(h, a, stream_id) ==> !all_through(h, a, stream_id)) by {
        reveal(cuts_let);
    }
    assert(f matches SpecFrame::ResetStream { stream_id, error_code, .. } ==> error_code == h3::codes::H3_REQUEST_REJECTED ==> !was_replied(a, stream_id)) by {
        reveal(crate::master::unreplied);
    }
    lemma_frame_arm(h, cfg, l, n, s, ps[j].kind, ps[j].pn, to, f);
}

/// `packet_allowed` but for the frames.
#[verifier::opaque]
spec fn packet_plain(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int) -> bool {
    let (p, g) = (ps[j], frames_in(h, a));
    &&& protect_ok(p)
    &&& pn_len_ok(p.pn, top_named(g, p.kind), p.pn_len as nat)
    &&& keys_of(h, cfg, l, a, p.kind, gens[j]) is Some && !space_done(h, cfg, l, a, p.kind)
    &&& gen_ok(h, cfg, l, a, p, gens[j])
    &&& sealed(a, p.kind, gens[j]) < conf_limit()
    &&& forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == p.kind ==> pkts(h, a)[i].pn < p.pn
    &&& forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != p.kind && ps[i].dcid == p.dcid
    &&& forall|i: int| 0 <= i < j ==> !((#[trigger] ps[i]).kind is OneRtt)
    &&& p.kind is OneRtt || tp_ok(h, cfg, l, p.scid)
}

#[verifier::spinoff_prover]
proof fn lemma_plain_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        0 <= j < ps.len(),
        packet_had(h, cfg, l, a, now, to, ps, gens, j),
    ensures
        packet_plain(h, cfg, l, a, to, ps, gens, j),
{
    reveal(packet_had);
    reveal(packet_plain);
}

#[verifier::spinoff_prover]
proof fn lemma_packet_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        0 <= j < ps.len(),
        packet_had(h, cfg, l, a, now, to, ps, gens, j),
        frames_fine(h, cfg, l, a, now, to, ps, j),
    ensures
        packet_fine(h, cfg, l, a, now, to, ps, gens, j),
{
    lemma_plain_arm(h, cfg, l, a, now, to, ps, gens, j);
    lemma_id_arm(h, cfg, l, a, now, to, ps, gens, j);
    reveal(packet_plain);
    reveal(packet_fine);
    reveal(frames_fine);
    reveal(frame_fine);
}

/// Its Destination Connection ID.
#[verifier::spinoff_prover]
proof fn lemma_id_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        0 <= j < ps.len(),
        packet_had(h, cfg, l, a, now, to, ps, gens, j),
    ensures
        ({
            let (p, g) = (ps[j], frames_in(h, a));
            &&& retires_other(h, a, p) || exists|s: u64| #[trigger] held_id(h, a, p, s)
            &&& cid_for(h, a, p.dcid, to) || theirs(g, a, p.dcid) && id_goes(h, a, p.dcid, to) && forall|i: int| 0 <= i < p.frames.len() ==> (#[trigger] p.frames[i]) is ConnectionClose
        }),
{
    reveal(packet_had);
    let (p, g) = (ps[j], frames_in(h, a));
    reveal(road_let);
    if only_closes(ps) {
        assert forall|i: int| 0 <= i < p.frames.len() implies (#[trigger] p.frames[i]) is ConnectionClose by {
            assert(ps[j].frames[i] is ConnectionClose);
        }
    } else {
        let s = choose|s: u64| #[trigger] held_id(h, a, p, s);
        assert(held_id(h, a, p, s));
    }
}

proof fn lemma_last_close(fs: Seq<Fr>)
    requires
        last_close(fs) is Some,
    ensures
        exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).f is ConnectionClose,
    decreases fs.len(),
{
    if !(fs.last().f is ConnectionClose) {
        lemma_last_close(fs.drop_last());
        let i = choose|i: int| 0 <= i < fs.drop_last().len() && (#[trigger] fs.drop_last()[i]).f is ConnectionClose;
        assert(fs[i].f is ConnectionClose);
    } else {
        assert(fs[fs.len() - 1].f is ConnectionClose);
    }
}

proof fn lemma_of_a_packet(now: u64, to: Addr, ps: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < frames_of(now, to, ps).len(),
        frames_of(now, to, ps)[i].f is ConnectionClose,
    ensures
        has_close(ps),
    decreases ps.len(),
{
    let (q, p) = (ps.drop_last(), ps.last());
    let r = frames_of(now, to, q);
    if i < r.len() {
        lemma_of_a_packet(now, to, q, i);
        let (m, x) = choose|m: int, x: int| 0 <= m < q.len() && 0 <= x < q[m].frames.len() && #[trigger] q[m].frames[x] is ConnectionClose;
        assert(ps[m].frames[x] is ConnectionClose);
    } else {
        assert(ps[ps.len() - 1].frames[i - r.len()] is ConnectionClose);
    }
}

/// We closed: one of the datagrams sent has the close.
#[verifier::spinoff_prover]
proof fn lemma_closed_at(h: Seq<Ev>, a: Seq<Act>) -> (i: int)
    requires
        closed_by_us(h, a) is Some,
    ensures
        0 <= i < a.len() && a[i] is Sent && has_close(a[i]->Sent_ps),
    decreases a.len(),
{
    if closed_by_us(h, a.drop_last()) is Some {
        lemma_closed_at(h, a.drop_last())
    } else {
        let ps = a.last()->Sent_ps;
        let fs = frames_of(0, arbitrary(), ps);
        lemma_last_close(fs);
        let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).f is ConnectionClose;
        lemma_of_a_packet(0, arbitrary(), ps, i);
        a.len() - 1
    }
}

/// The client had not reset the connection, nor was it used up; and if the client had closed it, `ps` only close, and that again for an error alone.
#[verifier::opaque]
spec fn shut_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    &&& !was_reset(a) && !spent(h, cfg, l, a)
    &&& closed_by_them(h, a) ==> only_closes(ps) && after_theirs(h, cfg, l, a, ps)
}

#[verifier::spinoff_prover]
proof fn lemma_shut_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        crate::spent::dgrams_unspent(h, cfg, l) && dgrams_shut(h, l) && theirs_last(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        dgrams_from(h, cfg, l),
    ensures
        shut_had(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps),
{
    let a = l.acts.take(n);
    assert(dgram_shut(h, a, l.acts[n]->Sent_ps)) by {
        reveal(dgrams_shut);
    }
    assert(crate::spent::unspent(h, cfg, l, a));
    reveal(dgram_shut);
    assert(forall|k: PacketKind| !#[trigger] untold(h, a, k)) by {
        reveal(dgrams_from);
        reveal(dgram_from);
    }
    reveal(shut_had);
}

/// Once the connection is ending its datagrams have only closes.
#[verifier::spinoff_prover]
proof fn lemma_ending_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        errors_end(h, cfg, l),
        close_last(l),
        reads_heard(h, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        shut_had(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps),
        ending(h, cfg, l, l.acts.take(n)),
    ensures
        only_closes(l.acts[n]->Sent_ps),
{
    let a = l.acts.take(n);
    if must_close(h, cfg, l, a) {
        lemma_must_shuts(h, cfg, l, n);
    } else if closed_by_us(h, a) is Some {
        lemma_again_shut(h, l, n);
    } else {
        reveal(shut_had);
    }
}

/// Something had to end the connection: what follows is a close.
#[verifier::spinoff_prover]
proof fn lemma_must_shuts(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        errors_end(h, cfg, l),
        reads_heard(h, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        must_close(h, cfg, l, l.acts.take(n)),
    ensures
        only_closes(l.acts[n]->Sent_ps),
{
    lemma_close_ends(h, cfg, l, n);
}

/// We had closed: what follows is that close.
#[verifier::spinoff_prover]
proof fn lemma_again_shut(h: Seq<Ev>, l: Life, n: int)
    requires
        close_last(l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        closed_by_us(h, l.acts.take(n)) is Some,
    ensures
        only_closes(l.acts[n]->Sent_ps),
{
    let a = l.acts.take(n);
    let i = lemma_closed_at(h, a);
    assert(a[i] == l.acts[i]);
    assert(close_again(l.acts[i]->Sent_ps, l.acts[n]->Sent_ps));
}

/// The packets of a datagram.
#[verifier::opaque]
spec fn packets_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> packet_fine(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, #[trigger] gens_at(gens, j), j)
}

/// Its bytes, its draws, the amplification limit and that an end leaves it only a close.
#[verifier::opaque]
spec fn dgram_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    &&& shape_ok(ps, gens) && ev_data(h[at]) == wire(h, cfg, l, a, ps, gens)
    &&& forall|j: int| 0 <= j < ps.len() ==> fresh_ok(h, cfg, l, at, #[trigger] ps[j])
    &&& asks_anew(h, l, a, at, ps)
    &&& amp_ok(h, cfg, l, a, at)
    &&& ending(h, cfg, l, a) ==> only_closes(ps)
    &&& shut_had(h, cfg, l, a, ps)
    &&& closed_by_us(h, a) is Some ==> heard_since(h, l, a, at)
    &&& at_home(h, a, ev_peer(h[at]))
    &&& dgram_known(h, cfg, l, a, at, ps) && dgram_from(h, cfg, a, at, ps) && dgram_news(a, ps)
}

#[verifier::spinoff_prover]
proof fn lemma_packets_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        sent_left(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens),
    ensures
        packets_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens),
{
    reveal(packets_fine);
    let a = l.acts.take(n);
    let (at, ps, gens) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens);
    assert(windows_fit(h, cfg, l)) by {
        reveal(life_had);
    }
    assert(crate::linked_all::calm(h, a, ps)) by {
        assert(crate::linked_all::sent_hushed(h, l.acts)) by {
            reveal(life_had);
        }
        reveal(crate::linked_all::sent_hushed);
        assert(l.acts[n] is Sent);
    }
    assert forall|j: int| 0 <= j < ps.len() implies packet_fine(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, #[trigger] gens_at(gens, j), j) by {
        lemma_had_frames(h, cfg, l);
        lemma_had_packets(h, cfg, l);
        lemma_packet_had(h, cfg, l, n, j);
        assert(replies_owed(h, cfg, l) && dgrams_ordered(h, cfg, l)) by {
            reveal(life_had);
        }
        lemma_cuts_arm(h, cfg, l, n, j);
        assert(crate::master::unreplied(a, ps)) by {
            lemma_unreplied_at(h, cfg, l, n);
        }
        lemma_frames_arm(h, cfg, l, n, ev_now(h[at]), ev_peer(h[at]), ps, gens, j);
        lemma_packet_arm(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        dgrams_sealed(h, cfg, l) && amp_kept(h, cfg, l) && closes_kept(h, l) && all_fresh(h, cfg, l),
        errors_end(h, cfg, l) && close_last(l) && reads_heard(h, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l) && dgrams_news(l) && crate::asks::dgrams_asked(h, l) && stays_home(h, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        shut_had(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps),
    ensures
        dgram_had(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens),
{
    reveal(dgram_had);
    let a = l.acts.take(n);
    let (at, ps, gens) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens);
    assert(sealed_ok(h, cfg, l, a, at, ps, gens));
    reveal(dgrams_known);
    reveal(dgrams_from);
    reveal(dgrams_news);
    assert(asks_anew(h, l, a, at, ps)) by {
        reveal(crate::asks::dgrams_asked);
    }
    assert(at_home(h, a, ev_peer(h[at]))) by {
        assert(at_home(h, l.acts, ev_peer(h[at])));
    }
    if ending(h, cfg, l, a) {
        lemma_ending_arm(h, cfg, l, n);
    }
}

/// `sent_allowed`, but for the packets and what is left.
#[verifier::opaque]
spec fn dgram_plain(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    let to = ev_peer(h[at]);
    let d = ev_data(h[at]);
    &&& 0 <= at < h.len() && h[at] is Sent && ev_now(h[at]) == time_of(h, a)
    &&& ps.len() > 0 && gens.len() == ps.len()
    &&& d == wire(h, cfg, l, a, ps, gens)
    &&& forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at)
    &&& forall|j: int| 0 <= j < ps.len() ==> fresh_ok(h, cfg, l, at, #[trigger] ps[j])
    &&& asks_anew(h, l, a, at, ps)
    &&& d.len() <= quic::datagram::MAX_DATAGRAM && d.len() <= their_tp(tls(h, cfg, l, a).1).max_udp_payload_size
    &&& (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames)) ==> d.len() >= MIN_INITIAL_DATAGRAM
    &&& exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == to || a[i] is Refused && ev_peer(
        h[a[i]->Refused_at]) == to)
    &&& at_home(h, a, to)
    &&& amp_ok(h, cfg, l, a, at)
    &&& ending(h, cfg, l, a) ==> only_closes(ps)
    &&& (exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames)) || only_closes(ps) || acks_news(a, ps)
    &&& !was_reset(a) && !spent(h, cfg, l, a)
    &&& closed_by_us(h, a) is Some ==> heard_since(h, l, a, at)
    &&& closed_by_them(h, a) ==> after_theirs(h, cfg, l, a, ps)
}

#[verifier::spinoff_prover]
proof fn lemma_plain_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        dgram_had(h, cfg, l, a, at, ps, gens),
    ensures
        dgram_plain(h, cfg, l, a, at, ps, gens),
{
    reveal(dgram_had);
    reveal(shut_had);
    reveal(dgram_known);
    reveal(dgram_news);
    lemma_used_said(h, cfg, a, at, ps);
    reveal(dgram_plain);
}

/// Of `sent_allowed`: the path, the window and the burst limit.
#[verifier::opaque]
spec fn window_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    let to = ev_peer(h[at]);
    &&& to == current_path(h, cfg, l, a) || forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames)
    &&& weighs_any(h, at, ps) ==> losses_counted(h, cfg, l, a) && flight_bytes(h, cfg, l, a, to) + ps_flight(ps) <= cc(h, a, to).cwnd || probes(h, a) > 0
        && can_probe(ps)
    &&& weighs_any(h, at, ps) ==> burst(h, cfg, l, a, false) + ps_flight(ps) <= BURST || probes(h, a) > 0 && can_probe(ps)
}

#[verifier::spinoff_prover]
proof fn lemma_window_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>)
    requires
        window_left(h, cfg, l, a, at, ps),
        window_had(h, cfg, l, a, at, ps),
        paths_here(h, cfg, l, a, at, ps),
    ensures
        window_fine(h, cfg, l, a, at, ps),
{
    hide(stays);
    hide(none_kept);
    hide(losses_counted);
    hide(persists_counted);
    hide(flight_bytes);
    hide(cc);
    hide(burst);
    hide(current_path);
    if none_kept(h, cfg, l, a) && persists_counted(h, cfg, l, a) {
        lemma_lost_let(h, cfg, l, a);
    }
    reveal(window_left);
    reveal(window_had);
    reveal(window_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_lost_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        none_kept(h, cfg, l, a),
        persists_counted(h, cfg, l, a),
    ensures
        losses_counted(h, cfg, l, a),
{
    hide(persistent_seen);
    hide(persisted);
    hide(uncounted);
    hide(pkts);
    hide(is_lost);
    hide(discarded);
}

/// `Sent`: B, from its parts.
#[verifier::spinoff_prover]
proof fn lemma_sent_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        packets_fine(h, cfg, l, a, at, ps, gens),
        dgram_had(h, cfg, l, a, at, ps, gens),
        window_left(h, cfg, l, a, at, ps),
        window_had(h, cfg, l, a, at, ps),
        paths_here(h, cfg, l, a, at, ps),
    ensures
        sent_allowed(h, cfg, l, a, at, ps, gens),
{
    lemma_plain_let(h, cfg, l, a, at, ps, gens);
    lemma_window_let(h, cfg, l, a, at, ps);
    lemma_size_let(h, cfg, l, a, at, ps, gens);
    reveal(dgram_plain);
    reveal(packets_fine);
    reveal(packet_fine);
    reveal(window_fine);
}

/// RFC 9000 §8.2.1: the size of a datagram with a path frame, in the master's words.
#[verifier::spinoff_prover]
proof fn lemma_size_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        dgram_had(h, cfg, l, a, at, ps, gens),
    ensures
        (exists|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse))
        ==> ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM || !(validated(h, a, ev_peer(h[at])) || full_fits(h, a, at as nat, ev_peer(h[at]))),
{
    reveal(dgram_had);
    reveal(dgram_from);
    reveal(crate::room_told::sized);
}

/// The client has used the address, in the master's words.
proof fn lemma_used_said(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>)
    requires
        dgram_from(h, cfg, a, at, ps),
    ensures
        exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == ev_peer(h[at]) || a[i]
            is Refused && ev_peer(h[a[i]->Refused_at]) == ev_peer(h[at])),
{
    reveal(dgram_from);
    let i = choose|i: int| 0 <= i < a.len() && crate::when_came::from_there(h, #[trigger] a[i], ev_peer(h[at]));
    assert(a[i] is Opened || a[i] is Refused);
}

// `act_ok`, by constructor: what each act asks, under the one name of its rule.

#[verifier::spinoff_prover]
proof fn lemma_is_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() > 0 && !(a.last() is Gone),
        may_go_on(h, cfg, l, a) || shuts(h, cfg, l, a, Act::Sent { at, ps, gens }),
        sent_allowed(h, cfg, l, a, at, ps, gens),
    ensures
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    hide(sent_allowed);
    reveal(may_go_on);
}

/// `Opened` and `Refused`: when, and what.
#[verifier::opaque]
spec fn taken_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    match x {
        Act::Opened { at, off, gen, seen, p } => (this_turns(h, a, at) || held_back(h, cfg, l, a, at, p)) && opened_ok(h, cfg, l, a, at, off, gen, seen, p),
        Act::Refused { at, off, gen, seen, p, code } => (this_turns(h, a, at) || held_back(h, cfg, l, a, at, p)) && refused_ok(
            h, cfg, l, a, at, off, gen, seen, p, code),
        _ => true,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_taken_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        all_came(h, cfg, l) && acts_heard(h, cfg, l) && acts_rested(h, l),
        0 <= n < l.acts.len(),
    ensures
        taken_fine(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    reveal(taken_fine);
    reveal(all_came);
    reveal(acts_heard);
    reveal(acts_rested);
    let a = l.acts.take(n);
    assert(came(h, cfg, l, a, l.acts[n]));
    assert(act_rested(h, l, a, l.acts[n]));
    match l.acts[n] {
        Act::Opened { at, off, gen, seen, p } => lemma_heard_rest(h, cfg, l, a, at, off, gen, seen, p, 0),
        Act::Refused { at, off, gen, seen, p, code } => lemma_heard_rest(h, cfg, l, a, at, off, gen, seen, p, code),
        _ => {},
    }
}

/// A packet that is not the life's first.
#[verifier::spinoff_prover]
proof fn lemma_is_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: quic::datagram::SpecPlain)
    requires
        a.len() > 0 && !(a.last() is Gone),
        may_go_on(h, cfg, l, a),
        taken_fine(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
        !keys_gone(h, cfg, l, a, p.kind),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
    reveal(may_go_on);
    reveal(taken_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_is_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: quic::datagram::SpecPlain, code: u64)
    requires
        a.len() > 0 && !(a.last() is Gone),
        still_up(h, cfg, l, a, Act::Refused { at, off, gen, seen, p, code }),
        taken_fine(h, cfg, l, a, Act::Refused { at, off, gen, seen, p, code }),
        !keys_gone(h, cfg, l, a, p.kind),
    ensures
        act_ok(h, cfg, l, a, Act::Refused { at, off, gen, seen, p, code }),
{
    hide(still_up);
    reveal(taken_fine);
}

/// The packet a life begins with.
#[verifier::spinoff_prover]
proof fn lemma_join_first(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.acts.len() > 0,
        crate::born_on::begun_asked(h, l),
        begins(h, l, l.acts[0]),
        l.acts[0] is Opened ==> may_go_on(h, cfg, l, l.acts.take(0)),
        l.acts[0] is Refused ==> still_up(h, cfg, l, l.acts.take(0), l.acts[0]),
        taken_fine(h, cfg, l, l.acts.take(0), l.acts[0]),
        l.acts[0] matches Act::Opened { p, .. } ==> !keys_gone(h, cfg, l, l.acts.take(0), p.kind),
        l.acts[0] matches Act::Refused { p, .. } ==> !keys_gone(h, cfg, l, l.acts.take(0), p.kind),
    ensures
        act_fine(h, cfg, l, 0),
{
    hide(still_up);
    reveal(act_fine);
    reveal(may_go_on);
    reveal(taken_fine);
    reveal(crate::born_on::begun_asked);
}

/// Before anything was sent nothing waits for a verdict.
#[verifier::spinoff_prover]
proof fn lemma_first_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        may_go_on(h, cfg, l, l.acts.take(0)),
{
    reveal(may_go_on);
    assert(pkts(h, l.acts.take(0)).len() == 0);
}

#[verifier::spinoff_prover]
proof fn lemma_begins_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        all_came(h, cfg, l),
    ensures
        l.acts.len() > 0,
        begins(h, l, l.acts[0]),
{
    reveal(all_came);
    assert(came(h, cfg, l, l.acts.take(0), l.acts[0]));
}

/// `Tick`, `Tls`, `Read` and `Reply`.
#[verifier::spinoff_prover]
proof fn lemma_is_tick(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        ends_there(h, l),
        may_go_on(h, cfg, l, l.acts.take(n)) || shuts(h, cfg, l, l.acts.take(n), l.acts[n]),
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        l.acts[n] is Tick,
    ensures
        act_ok(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    reveal(may_go_on);
    reveal(ends_there);
}

#[verifier::spinoff_prover]
proof fn lemma_is_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        a.len() > 0 && !(a.last() is Gone),
        gone_in(h, a, at),
        gone_left(h, cfg, l, a, at),
        crate::gone_idle::gone_excused(h, cfg, l, a, at) || gone_ok(h, cfg, l, a),
    ensures
        act_ok(h, cfg, l, a, Act::Gone { at }),
{
    hide(act_ok);
    hide(gone_ok);
    hide(gone_in);
    hide(crate::gone_idle::gone_excused);
    reveal(gone_left);
    crate::critic::fixed::lemma_gone_act(h, cfg, l, a, at);
}

#[verifier::spinoff_prover]
proof fn lemma_is_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        crypto_given(h, cfg, l),
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        l.acts[n] is Tls,
    ensures
        act_ok(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    assert(gives_tls(h, cfg, l, l.acts.take(n), l.acts[n]));
}

#[verifier::spinoff_prover]
proof fn lemma_is_read(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        reads_heard(h, l),
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        l.acts[n] is Read,
    ensures
        act_ok(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    assert(l.acts[n]->Read_id % 2 == 0);
}

#[verifier::spinoff_prover]
proof fn lemma_is_reply(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        replies_owed(h, cfg, l),
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        l.acts[n] is Reply,
        crate::late_reply::replies_timely(h, l),
    ensures
        act_ok(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    hide(act_ok);
    let (a, x) = (l.acts.take(n), l.acts[n]);
    assert(says_owed(h, cfg, l, a, x) && !error_known(h, a, x->Reply_id)) by {
        assert(says_owed(h, cfg, l, l.acts.take(n), l.acts[n]));
        assert(crate::late_reply::reply_timely(h, l, n)) by { reveal(crate::late_reply::replies_timely) }
    }
    assert(a.last() == l.acts[n - 1]);
    lemma_reply_let(h, cfg, l, a, x->Reply_id);
}

proof fn lemma_reply_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        a.len() > 0 && !(a.last() is Gone),
        says_owed(h, cfg, l, a, Act::Reply { id }),
        !error_known(h, a, id),
    ensures
        act_ok(h, cfg, l, a, Act::Reply { id }),
{
}

#[verifier::spinoff_prover]
proof fn lemma_is_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        crate::client_reset::acts_reset(h, l),
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        l.acts[n] is Reset,
    ensures
        act_fine(h, cfg, l, n),
{
    let a = l.acts.take(n);
    assert(this_turns(h, a, l.acts[n]->Reset_at) && reset_ok(h, a, l.acts[n]->Reset_at)) by {
        reveal(crate::client_reset::acts_reset);
    }
    assert(a.len() > 0 && !(a.last() is Gone));
    lemma_reset_let(h, cfg, l, a, l.acts[n]->Reset_at);
    reveal(act_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_reset_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        this_turns(h, a, at) && reset_ok(h, a, at),
        a.len() > 0 && !(a.last() is Gone),
    ensures
        act_ok(h, cfg, l, a, Act::Reset { at }),
{
}

/// `ruled_right` of act `n`.
#[verifier::opaque]
spec fn ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    ruled_right(h, cfg, l, l.acts, n)
}

#[verifier::spinoff_prover]
proof fn lemma_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        rulings_kept(h, cfg, l),
        stays(h, l),
        0 <= n < l.acts.len(),
    ensures
        ruled(h, cfg, l, n),
{
    reveal(ruled);
    reveal(rulings_kept);
}

/// A `Tick`, an `Opened` or a `Sent` finds all that the last packet decided done.
#[verifier::spinoff_prover]
proof fn lemma_order_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, walked: bool)
    requires
        rulings_kept(h, cfg, l) && ticks_shut(h, cfg, l),
        crate::quits_told::quits_told(h, cfg, l) && closes_known(h, cfg, l),
        order_left(h, cfg, l, n, walked),
        walked && is_turning(l.acts[n]) ==> turn_done(h, cfg, l, n),
        0 < n < l.acts.len(),
        // a 1-RTT packet is opened only once the handshake is complete (`opened_ok`)
        l.acts[n] matches Act::Opened { p, .. } && p.kind is OneRtt ==> hs_complete(h, cfg, l, l.acts.take(n)),
    ensures
        is_turning(l.acts[n]) ==> may_go_on(h, cfg, l, l.acts.take(n)) || shuts(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    reveal(order_left);
    reveal(may_go_on);
    if walked {
        reveal(turn_done);
    } else if stays(h, l) && !quits(l.acts, n) {
        lemma_ruled(h, cfg, l, n);
        reveal(ruled);
    } else if stays(h, l) && l.acts[n] is Tick && !went_silent(h, l.acts.take(n), l.acts[n]->Tick_at) {
        lemma_tick_shut(h, cfg, l, n);
    } else if stays(h, l) && (l.acts[n] is Sent || l.acts[n] is Opened) {
        crate::quits_told::lemma_quits_at(h, cfg, l, n);
    }
}

/// A clock read of a connection that does nothing more but close.
#[verifier::spinoff_prover]
proof fn lemma_tick_shut(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        ticks_shut(h, cfg, l),
        stays(h, l),
        quits(l.acts, n),
        0 <= n < l.acts.len(),
        l.acts[n] is Tick,
        !went_silent(h, l.acts.take(n), l.acts[n]->Tick_at),
    ensures
        may_go_on(h, cfg, l, l.acts.take(n)) || shuts(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    let x = choose|x: Addr| #[trigger] one_address(h, l, x);
    reveal(ticks_shut);
    reveal(ticks_fine);
    reveal(tick_fine);
    reveal(shut_for);
    reveal(may_go_on);
    reveal(shuts);
}

/// Loss recovery's acts, one by one.
/// What an `Acked` act needs.
#[verifier::opaque]
spec fn ack_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    find_pkt(pkts(h, a), k, pn) matches Some(y) && y.counts && outstanding(h, cfg, l, a, y) && fated(h, cfg, l, a, y) == Some(false)
}

#[verifier::spinoff_prover]
proof fn lemma_was_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        ruled(h, cfg, l, n),
        l.acts[n] is Acked,
    ensures
        ack_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Acked_k, l.acts[n]->Acked_pn),
{
    reveal(ruled);
    reveal(ack_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_is_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        a.len() > 0 && !(a.last() is Gone),
        ack_fine(h, cfg, l, a, k, pn),
    ensures
        act_ok(h, cfg, l, a, Act::Acked { k, pn }),
{
    reveal(ack_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_is_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        lost_ok(h, cfg, l, l.acts.take(n), l.acts[n]->Lost_k, l.acts[n]->Lost_pn, l.acts[n]->Lost_est),
        l.acts[n] is Lost,
    ensures
        act_ok(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    let (k, pn, est) = (l.acts[n]->Lost_k, l.acts[n]->Lost_pn, l.acts[n]->Lost_est);
    assert(l.acts.take(n).last() == l.acts[n - 1]);
    lost_act::lemma_lost_act(h, cfg, l, l.acts.take(n), k, pn, est);
    assert(l.acts[n] == (Act::Lost { k, pn, est }));
}


#[verifier::spinoff_prover]
proof fn lemma_was_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        ruled(h, cfg, l, n),
        l.acts[n] is Lost,
    ensures
        lost_ok(h, cfg, l, l.acts.take(n), l.acts[n]->Lost_k, l.acts[n]->Lost_pn, l.acts[n]->Lost_est),
{
    reveal(ruled);
}

/// What a `Lost` act needs, of a client that does not stay.
#[verifier::spinoff_prover]
proof fn lemma_moved_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        decided_once(h, l),
        verdict_left(h, cfg, l, n),
        !stays(h, l),
        l.acts[n] is Lost,
    ensures
        lost_ok(h, cfg, l, l.acts.take(n), l.acts[n]->Lost_k, l.acts[n]->Lost_pn, l.acts[n]->Lost_est),
{
    let (a, k, pn, est) = (l.acts.take(n), l.acts[n]->Lost_k, l.acts[n]->Lost_pn, l.acts[n]->Lost_est);
    assert(decides_new(h, a, l.acts[n]));
    assert(lost_rest(h, cfg, l, a, k, pn, est)) by {
        reveal(verdict_left);
    }
    lemma_lost_of(h, cfg, l, a, k, pn, est);
}

proof fn lemma_lost_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, est: SpecPathRtt)
    requires
        decides_new(h, a, Act::Lost { k, pn, est }),
        lost_rest(h, cfg, l, a, k, pn, est),
    ensures
        lost_ok(h, cfg, l, a, k, pn, est),
{
    lemma_found_is(pkts(h, a), k, pn);
}

/// What an `Acked` act needs, of a client that does not stay.
#[verifier::spinoff_prover]
proof fn lemma_moved_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        decided_once(h, l),
        verdict_left(h, cfg, l, n),
        !stays(h, l),
        l.acts[n] is Acked,
    ensures
        ack_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Acked_k, l.acts[n]->Acked_pn),
{
    reveal(verdict_left);
    reveal(ack_fine);
    assert(decides_new(h, l.acts.take(n), l.acts[n]));
    lemma_found_is(pkts(h, l.acts.take(n)), l.acts[n]->Acked_k, l.acts[n]->Acked_pn);
}

/// The packet found is the one asked for.
proof fn lemma_found_is(xs: Seq<Pkt>, k: PacketKind, pn: u64)
    ensures
        find_pkt(xs, k, pn) matches Some(y) ==> y.k == k && y.pn == pn,
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_found_is(xs.drop_last(), k, pn);
    }
}

/// What a `Counted` act needs.
#[verifier::opaque]
spec fn count_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, grow: bool) -> bool {
    &&& find_pkt(pkts(h, a), k, pn) matches Some(y) && uncounted(h, cfg, l, a, y)
    &&& grow ==> is_acked(a, k, pn) && window_met(h, cfg, l, a, k, pn)
}

#[verifier::spinoff_prover]
proof fn lemma_was_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        ruled(h, cfg, l, n) && grows_met(h, cfg, l),
        l.acts[n] is Counted,
    ensures
        count_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Counted_k, l.acts[n]->Counted_pn, l.acts[n]->grow),
{
    let (a, k, pn) = (l.acts.take(n), l.acts[n]->Counted_k, l.acts[n]->Counted_pn);
    assert(to_count(h, cfg, l, a, k, pn)) by {
        reveal(ruled);
    }
    assert(l.acts[n]->grow ==> is_acked(a, k, pn) && window_met(h, cfg, l, a, k, pn)) by {
        reveal(grows_met);
    }
    lemma_count_let(h, cfg, l, a, k, pn, l.acts[n]->grow);
}

#[verifier::spinoff_prover]
proof fn lemma_count_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, grow: bool)
    requires
        to_count(h, cfg, l, a, k, pn),
        grow ==> is_acked(a, k, pn) && window_met(h, cfg, l, a, k, pn),
    ensures
        count_fine(h, cfg, l, a, k, pn, grow),
{
    reveal(to_count);
    reveal(count_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_is_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, grow: bool)
    requires
        a.len() > 0 && !(a.last() is Gone),
        count_fine(h, cfg, l, a, k, pn, grow),
    ensures
        act_ok(h, cfg, l, a, Act::Counted { k, pn, grow }),
{
    reveal(count_fine);
}

/// What a `Pto` act needs.
#[verifier::opaque]
spec fn probe_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    (pto_at(h, cfg, l, a, k) matches Some(t) && t <= time_of(h, a)) && probe_let(h, cfg, l, a)
}

#[verifier::spinoff_prover]
proof fn lemma_was_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        ruled(h, cfg, l, n) && probes_let(h, cfg, l),
        l.acts[n] is Pto,
    ensures
        probe_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Pto_k),
{
    assert(pto_due(h, cfg, l, l.acts.take(n), l.acts[n]->Pto_k)) by {
        reveal(ruled);
    }
    assert(probe_let(h, cfg, l, l.acts.take(n))) by {
        reveal(probes_let);
    }
    lemma_due_let(h, cfg, l, l.acts.take(n), l.acts[n]->Pto_k);
}

#[verifier::spinoff_prover]
proof fn lemma_due_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        pto_due(h, cfg, l, a, k) && probe_let(h, cfg, l, a),
    ensures
        probe_fine(h, cfg, l, a, k),
{
    reveal(pto_due);
    reveal(probe_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_is_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        a.len() > 0 && !(a.last() is Gone),
        pto_at(h, cfg, l, a, k) matches Some(t) && t <= time_of(h, a),
        probe_let(h, cfg, l, a),
    ensures
        act_ok(h, cfg, l, a, Act::Pto { k }),
{
    hide(pto_at);
}

#[verifier::spinoff_prover]
proof fn lemma_was_persist(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        ruled(h, cfg, l, n),
        l.acts[n] is Persist,
    ensures
        lasts_anew(h, cfg, l, l.acts.take(n), l.acts[n]->Persist_to),
{
    reveal(ruled);
}

#[verifier::spinoff_prover]
proof fn lemma_is_persist(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        lasts_anew(h, cfg, l, l.acts.take(n), l.acts[n]->Persist_to),
        l.acts[n] is Persist,
    ensures
        act_ok(h, cfg, l, l.acts.take(n), l.acts[n]),
{
}

#[verifier::spinoff_prover]
proof fn lemma_arm_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        verdict_left(h, cfg, l, n),
        decided_once(h, l),
        stays(h, l) ==> ruled(h, cfg, l, n),
        l.acts[n] is Acked,
    ensures
        act_fine(h, cfg, l, n),
{
    reveal(act_fine);
    if stays(h, l) {
        lemma_was_acked(h, cfg, l, n);
    } else {
        lemma_moved_acked(h, cfg, l, n);
    }
    lemma_is_acked(h, cfg, l, l.acts.take(n), l.acts[n]->Acked_k, l.acts[n]->Acked_pn);
}

#[verifier::spinoff_prover]
proof fn lemma_arm_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        verdict_left(h, cfg, l, n),
        decided_once(h, l),
        stays(h, l) ==> ruled(h, cfg, l, n),
        l.acts[n] is Lost,
    ensures
        act_fine(h, cfg, l, n),
{
    if stays(h, l) {
        lemma_was_lost(h, cfg, l, n);
    } else {
        lemma_moved_lost(h, cfg, l, n);
    }
    reveal(act_fine);
    lemma_is_lost(h, cfg, l, n);
}

#[verifier::spinoff_prover]
proof fn lemma_arm_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        verdict_left(h, cfg, l, n),
        counts_right(h, cfg, l),
        stays(h, l) ==> ruled(h, cfg, l, n) && grows_met(h, cfg, l),
        l.acts[n] is Counted,
    ensures
        act_fine(h, cfg, l, n),
{
    let k = l.acts[n]->Counted_k;
    let pn = l.acts[n]->Counted_pn;
    let grow = l.acts[n]->grow;
    assert(to_count(h, cfg, l, l.acts.take(n), k, pn));
    if grow {
        assert(stays(h, l)) by {
            reveal(verdict_left);
        }
        lemma_was_counted(h, cfg, l, n);
    } else {
        lemma_count_let(h, cfg, l, l.acts.take(n), k, pn, grow);
    }
    reveal(act_fine);
    lemma_is_counted(h, cfg, l, l.acts.take(n), k, pn, grow);
}

#[verifier::spinoff_prover]
proof fn lemma_arm_probe(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        verdict_left(h, cfg, l, n),
        stays(h, l) ==> ruled(h, cfg, l, n) && probes_let(h, cfg, l),
        l.acts[n] is Pto || l.acts[n] is Persist,
    ensures
        act_fine(h, cfg, l, n),
{
    assert(stays(h, l)) by {
        reveal(verdict_left);
    }
    reveal(act_fine);
    if l.acts[n] is Pto {
        lemma_was_due(h, cfg, l, n);
        reveal(probe_fine);
        lemma_is_pto(h, cfg, l, l.acts.take(n), l.acts[n]->Pto_k);
    } else {
        lemma_was_persist(h, cfg, l, n);
        lemma_is_persist(h, cfg, l, n);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_verdict_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone),
        decided_once(h, l),
        verdict_left(h, cfg, l, n),
        counts_right(h, cfg, l),
        stays(h, l) ==> ruled(h, cfg, l, n) && probes_let(h, cfg, l) && grows_met(h, cfg, l),
        l.acts[n] is Acked || l.acts[n] is Lost || l.acts[n] is Counted || l.acts[n] is Pto || l.acts[n] is Persist,
    ensures
        act_fine(h, cfg, l, n),
{
    if l.acts[n] is Acked {
        lemma_arm_acked(h, cfg, l, n);
    } else if l.acts[n] is Lost {
        lemma_arm_lost(h, cfg, l, n);
    } else if l.acts[n] is Counted {
        lemma_arm_counted(h, cfg, l, n);
    } else {
        lemma_arm_probe(h, cfg, l, n);
    }
}

// =====================================================================================================================
// By cases
// =====================================================================================================================

proof fn lemma_had_frames(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_had(h, cfg, l),
    ensures
        replies_owed(h, cfg, l) && crypto_said(h, cfg, l) && causes_kept(h, l) && echoes_kept(h, l) && crate::goaway_sent::goaways_after(h, l) && aborts_let(h, cfg, l) && ids_numbered(h, l) && crate::one_id::one_list(l) && ids_counted(h, cfg, l) && credits_opened(h, l) && credit_kept(h, cfg, l) && closes_known(h, cfg, l) && closes_ok_all(h, cfg, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l),
{
    reveal(life_had);
}

proof fn lemma_had_packets(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_had(h, cfg, l),
    ensures
        dgrams_sealed(h, cfg, l) && room_kept(h, l) && numbers_rise(h, l) && params_told(h, cfg, l) && dgrams_under(h, l),
{
    reveal(life_had);
}

#[verifier::spinoff_prover]
proof fn lemma_window_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
    ensures
        window_had(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at as int, l.acts[n]->Sent_ps),
        paths_here(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at as int, l.acts[n]->Sent_ps),
{
    assert(burst_fits(h, cfg, l) && lost_counted(h, cfg, l)) by {
        reveal(life_had);
    }
    assert(dgrams_from(h, cfg, l) && windows_fit(h, cfg, l) && (l.acts[0] is Opened || l.acts[0] is Refused)) by {
        reveal(life_had);
    }
    crate::stay_sent::lemma_window_had(h, cfg, l, n);
}

/// `Sent`: B.
#[verifier::spinoff_prover]
proof fn lemma_sent_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        sent_left(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens),
    ensures
        sent_allowed(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens),
{
    lemma_packets_arm(h, cfg, l, n);
    let a = l.acts.take(n);
    let (at, ps, gens) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens);
    assert(dgram_had(h, cfg, l, a, at, ps, gens)) by {
        reveal(life_had);
        lemma_shut_arm(h, cfg, l, n);
        lemma_dgram_had(h, cfg, l, n);
    }
    lemma_window_arm(h, cfg, l, n);
    lemma_sent_let(h, cfg, l, a, at, ps, gens);
}

/// A packet opened, or refused.
#[verifier::spinoff_prover]
proof fn lemma_later_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, walked: bool)
    requires
        life_had(h, cfg, l),
        act_left(h, cfg, l, n, walked),
        walked && is_turning(l.acts[n]) ==> turn_done(h, cfg, l, n),
        0 < n < l.acts.len(),
        l.acts[n] is Opened || l.acts[n] is Refused,
    ensures
        act_fine(h, cfg, l, n),
{
    assert(rulings_kept(h, cfg, l) && ticks_shut(h, cfg, l) && crate::quits_told::quits_told(h, cfg, l) && closes_known(h, cfg, l)) by {
        reveal(life_had);
    }
    assert(crate::quits_told::quits_told(h, cfg, l)) by {
        reveal(life_had);
    }
    assert(taken_fine(h, cfg, l, l.acts.take(n), l.acts[n])) by {
        reveal(life_had);
        lemma_taken_arm(h, cfg, l, n);
    }
    assert(l.acts[n] matches Act::Opened { p, .. } && p.kind is OneRtt ==> hs_complete(h, cfg, l, l.acts.take(n))) by {
        reveal(taken_fine);
    }
    lemma_order_arm(h, cfg, l, n, walked);
    // a server that only closes opens nothing
    assert(!shuts(h, cfg, l, l.acts.take(n), l.acts[n])) by { reveal(shuts) }
    assert(!(l.acts[n - 1] is Gone)) by {
        reveal(life_had);
        reveal(ends_there);
    }
    assert(l.acts[n] is Refused ==> still_up(h, cfg, l, l.acts.take(n), l.acts[n]) && !keys_gone(h, cfg, l, l.acts.take(n), l.acts[n]->Refused_p.kind)) by {
        reveal(life_had);
        reveal(crate::refused_when::refused_up);
    }
    assert(keys_there(h, cfg, l)) by {
        reveal(life_had);
    }
    assert(l.acts[n] matches Act::Opened { p, .. } ==> !keys_gone(h, cfg, l, l.acts.take(n), p.kind)) by {
        reveal(keys_there);
    }
    reveal(act_fine);
    match l.acts[n] {
        Act::Opened { at, off, gen, seen, p } => lemma_is_opened(h, cfg, l, l.acts.take(n), at, off, gen, seen, p),
        Act::Refused { at, off, gen, seen, p, code } => lemma_is_refused(h, cfg, l, l.acts.take(n), at, off, gen, seen, p, code),
        _ => {},
    }
}

/// Loss recovery's.
#[verifier::spinoff_prover]
proof fn lemma_later_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, walked: bool)
    requires
        life_had(h, cfg, l),
        act_left(h, cfg, l, n, walked),
        walked && is_turning(l.acts[n]) ==> turn_done(h, cfg, l, n),
        0 < n < l.acts.len(),
        l.acts[n] is Acked || l.acts[n] is Lost || l.acts[n] is Counted || l.acts[n] is Pto || l.acts[n] is Persist,
    ensures
        act_fine(h, cfg, l, n),
{
    assert(rulings_kept(h, cfg, l) && ticks_shut(h, cfg, l) && crate::quits_told::quits_told(h, cfg, l) && closes_known(h, cfg, l)) by {
        reveal(life_had);
    }
    assert(crate::quits_told::quits_told(h, cfg, l)) by {
        reveal(life_had);
    }
    lemma_order_arm(h, cfg, l, n, walked);
    assert(!(l.acts[n - 1] is Gone)) by {
        reveal(life_had);
        reveal(ends_there);
    }
    if !act_fine(h, cfg, l, n) {
        if stays(h, l) {
            lemma_ruled(h, cfg, l, n);
        }
        reveal(life_had);
        assert(decided_once(h, l));
        lemma_verdict_arm(h, cfg, l, n);
    }
}

/// `Path`, from what is left of it.
#[verifier::spinoff_prover]
proof fn lemma_path_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        off_road(h, l.acts),
        0 < n < l.acts.len(),
        l.acts[n] is Path,
        path_left(h, cfg, l, l.acts.take(n), l.acts[n]->Path_to),
    ensures
        act_fine(h, cfg, l, n),
{
    let (a, to) = (l.acts.take(n), l.acts[n]->Path_to);
    assert(a.len() > 1 && follows(a)) by {
        reveal(path_left);
    }
    assert(a.last() == l.acts[n - 1]);
    assert(a.last() is Opened && to != ev_peer(h[a.last()->Opened_at])) by {
        reveal(crate::roads::off_road);
        assert(l.acts.take(n) == a);
    }
    assert(current_path(h, cfg, l, a) == ev_peer(h[a.last()->Opened_at]));
    assert(path_ok(h, cfg, l, a, to)) by {
        reveal(path_left);
        reveal(path_ok);
    }
    reveal(act_fine);
}

/// The drop, the last act.
#[verifier::spinoff_prover]
proof fn lemma_gone_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, walked: bool)
    requires
        life_had(h, cfg, l),
        off_road(h, l.acts),
        act_left(h, cfg, l, n, walked),
        0 < n < l.acts.len(),
        l.acts[n] is Gone,
        !(l.acts[n - 1] is Gone),
        gone_in(h, l.acts.take(n), l.acts[n]->Gone_at),
    ensures
        act_fine(h, cfg, l, n),
{
    let at = l.acts[n]->Gone_at;
    reveal(act_fine);
    assert(crate::gone_idle::gone_excused(h, cfg, l, l.acts.take(n), at) || gone_ok(h, cfg, l, l.acts.take(n))) by {
        reveal(life_had);
        reveal(ends_there);
        reveal(crate::gone_idle::gone_timed);
        assert(n == l.acts.len() - 1);
        assert(l.acts.take(n) =~= l.acts.drop_last());
    }
    lemma_is_gone(h, cfg, l, l.acts.take(n), at);
}

/// Every act but the first.
#[verifier::spinoff_prover]
proof fn lemma_later_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, walked: bool)
    requires
        life_had(h, cfg, l),
        off_road(h, l.acts),
        act_left(h, cfg, l, n, walked),
        walked && is_turning(l.acts[n]) ==> turn_done(h, cfg, l, n),
        0 < n < l.acts.len(),
    ensures
        act_fine(h, cfg, l, n),
{
    hide(settled);
    assert(rulings_kept(h, cfg, l) && ticks_shut(h, cfg, l) && crate::quits_told::quits_told(h, cfg, l) && closes_known(h, cfg, l)) by {
        reveal(life_had);
    }
    assert(crate::quits_told::quits_told(h, cfg, l)) by {
        reveal(life_had);
    }
    // a packet taken gets its order in `lemma_later_taken`, which first says what it needs of TLS
    if !(l.acts[n] is Opened) {
        lemma_order_arm(h, cfg, l, n, walked);
    }
    assert(!(l.acts[n - 1] is Gone) && (l.acts[n] matches Act::Gone { at } ==> gone_in(h, l.acts.take(n), at))) by {
        reveal(life_had);
        reveal(ends_there);
    }
    match l.acts[n] {
        Act::Sent { .. } => {
            lemma_sent_arm(h, cfg, l, n);
            reveal(act_fine);
            lemma_is_sent(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at, l.acts[n]->Sent_ps, l.acts[n]->Sent_gens);
        },
        Act::Opened { .. } | Act::Refused { .. } => {
            lemma_later_taken(h, cfg, l, n, walked);
        },
        Act::Tick { .. } => {
            reveal(life_had);
            reveal(act_fine);
            lemma_is_tick(h, cfg, l, n);
        },
        Act::Tls { .. } => {
            reveal(life_had);
            reveal(act_fine);
            lemma_is_tls(h, cfg, l, n);
        },
        Act::Read { .. } => {
            reveal(life_had);
            reveal(act_fine);
            lemma_is_read(h, cfg, l, n);
        },
        Act::Reply { .. } => {
            reveal(life_had);
            reveal(act_fine);
            lemma_is_reply(h, cfg, l, n);
        },
        Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => {
            lemma_later_ruled(h, cfg, l, n, walked);
        },
        Act::Path { .. } => {
            if !act_fine(h, cfg, l, n) {
                lemma_path_arm(h, cfg, l, n);
            }
        },
        Act::Gone { at } => {
            lemma_gone_arm(h, cfg, l, n, walked);
        },
        Act::Reset { .. } => {
            reveal(life_had);
            lemma_is_reset(h, cfg, l, n);
        },
        Act::Dropped { .. } => {
            assert(false) by {
                reveal(life_had);
                reveal(none_dropped);
            }
        },
    }
}

/// `act_ok` of every act.
#[verifier::spinoff_prover]
pub proof fn lemma_act_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, walked: bool)
    requires
        life_had(h, cfg, l),
        off_road(h, l.acts),
        act_left(h, cfg, l, n, walked),
        walked && is_turning(l.acts[n]) ==> turn_done(h, cfg, l, n),
        0 <= n < l.acts.len(),
    ensures
        act_fine(h, cfg, l, n),
{
    if n > 0 {
        lemma_later_ok(h, cfg, l, n, walked);
    } else {
        assert(all_came(h, cfg, l) && crate::born_on::begun_asked(h, l) && taken_fine(h, cfg, l, l.acts.take(0), l.acts[0])) by {
            reveal(life_had);
            lemma_taken_arm(h, cfg, l, 0);
        }
        assert(l.acts[0] is Refused ==> still_up(h, cfg, l, l.acts.take(0), l.acts[0]) && !keys_gone(h, cfg, l, l.acts.take(0), l.acts[0]->Refused_p.kind)) by {
            reveal(life_had);
            reveal(crate::refused_when::refused_up);
        }
        assert(l.acts[0] matches Act::Opened { p, .. } ==> !keys_gone(h, cfg, l, l.acts.take(0), p.kind)) by {
            reveal(life_had);
            reveal(keys_there);
        }
        lemma_begins_arm(h, cfg, l);
        lemma_first_settled(h, cfg, l);
        lemma_join_first(h, cfg, l);
    }
}

/// `life_ok`, but for what is left of its acts (`act_left`) and for how long the server slept (`asleep_ok`).
#[verifier::spinoff_prover]
pub proof fn lemma_life_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, uncut: bool, walked: spec_fn(int) -> bool)
    requires
        life_had(h, cfg, l),
        off_road(h, l.acts),
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l) && goaways_ok(h, l),
        data_fits(h, cfg, l) && (uncut ==> grows_met(h, cfg, l)),
        aimed(h, cfg, l),
        forall|n: int| 0 <= n < l.acts.len() ==> act_fine(h, cfg, l, n) || #[trigger] act_left(h, cfg, l, n, walked(n)) || act_left_held(h, cfg, l, n, uncut, walked(n)),
        // before each turning act that `walked` says, all is done or the connection only closes
        forall|n: int| 0 <= n < l.acts.len() && #[trigger] walked(n) && is_turning(l.acts[n]) ==> turn_done(h, cfg, l, n),
        slept_well(h, cfg, l),
    ensures
        life_ok(h, cfg, l),
{
    assert(life_timed(h, l) && refused_live(h, cfg, l)) by {
        reveal(life_had);
    }
    assert forall|n: int| 0 <= n < l.acts.len() implies act_fine(h, cfg, l, n) by {
        let w = walked(n);
        let _ = act_left(h, cfg, l, n, w);
        assert(w && is_turning(l.acts[n]) ==> turn_done(h, cfg, l, n));
        if !act_fine(h, cfg, l, n) {
            if !act_left(h, cfg, l, n, w) {
                if l.acts[n] is Sent {
                    lemma_held_sent(h, cfg, l, n, uncut, w);
                } else {
                    lemma_held_counted(h, cfg, l, n);
                }
            }
            if !act_fine(h, cfg, l, n) {
                lemma_act_ok(h, cfg, l, n, w);
            }
        }
    }
    lemma_life_join(h, cfg, l);
}

/// At each clock read of the life the wait it ended was allowed.
#[verifier::opaque]
pub open spec fn slept_well(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at) matches Some(a)
        ==> asleep_ok(h.take(at), cfg, l, a, until)))
}

#[verifier::spinoff_prover]
proof fn lemma_life_join(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_timed(h, l) && tokens_ok(h, cfg, l) && ids_drawn_for(h, l) && goaways_ok(h, l),
        refused_live(h, cfg, l),
        forall|n: int| 0 <= n < l.acts.len() ==> act_fine(h, cfg, l, n),
        slept_well(h, cfg, l),
    ensures
        life_ok(h, cfg, l),
{
    reveal(slept_well);
    assert forall|n: int| 0 <= n < l.acts.len() implies act_ok(h, cfg, l, l.acts.take(n), #[trigger] l.acts[n]) by {
        assert(act_fine(h, cfg, l, n));
        reveal(act_fine);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_story_first(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.whole().len(),
    ensures
        y.whole()[j].acts.len() > 0,
        y.whole()[j].acts[0] is Opened || y.whole()[j].acts[0] is Refused,
{
    assert(ticks_ok(h, y.ls[j]) && same_lives(y.ls, y.whole()) && life_timed(h, y.whole()[j])) by {
        reveal(accounted_by);
    }
    assert(same_life(y.ls[j], y.whole()[j])) by {
        reveal(same_lives);
    }
    crate::stay_sent::lemma_first_same(y.ls[j], y.whole()[j]);
}

#[verifier::spinoff_prover]
proof fn lemma_story_begun(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.whole().len(),
    ensures
        crate::born_on::begun_asked(h, y.whole()[j]),
{
    lemma_story_first(h, cfg, y, j);
    let (l, m) = (y.ls[j], y.whole()[j]);
    assert(ticks_ok(h, l) && server_ok_run(h, cfg, y.run, y.units) && crate::exact::lives_are(y.run, y.units, y.ls) && same_lives(y.ls, y.whole())) by {
        reveal(accounted_by);
    }
    assert(same_life(l, m)) by {
        reveal(same_lives);
    }
    crate::born_on::lemma_begun_asked(h, cfg, y.run, y.units, y.ls, j);
    crate::born_on::lemma_asked_whole(h, l, m);
}

#[verifier::spinoff_prover]
proof fn lemma_story_windows(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.whole().len(),
    ensures
        windows_fit(h, cfg, y.whole()[j]),
{
    hide(accounts_proved);
    reveal(accounted_by);
    reveal(windows_fit);
}

#[verifier::spinoff_prover]
proof fn lemma_story_paths(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        0 <= j < y.whole().len(),
    ensures
        burst_fits(h, cfg, y.whole()[j]),
        lost_counted(h, cfg, y.whole()[j]),
        decided_once(h, y.whole()[j]),
        counts_right(h, cfg, y.whole()[j]),
{
    reveal(accounted_by);
    crate::judged_run::lemma_decided_proved(h, cfg, y.run, y.units, y.ls);
    assert(y.ls.len() == y.whole().len()) by {
        reveal(same_lives);
    }
    crate::paths_burst::lemma_burst_end(h, cfg, y.run, y.units, y.ls, j);
    crate::paths_kept::lemma_kept_end(h, cfg, y.run, y.units, y.ls, j);
    crate::paths_counted::lemma_counted_end(h, cfg, y.run, y.units, y.ls, j);
}

/// The whole lives of a story that accounts for the history have all that the arms use.
#[verifier::spinoff_prover]
pub proof fn lemma_life_had(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        one_clock(h),
        crate::tp_ids::params_plain(cfg),
        0 <= j < y.whole().len(),
    ensures
        life_had(h, cfg, y.whole()[j]),
        tokens_ok(h, cfg, y.whole()[j]) && ids_drawn_for(h, y.whole()[j]) && goaways_ok(h, y.whole()[j]),
{
    lemma_story_windows(h, cfg, y, j);
    lemma_story_first(h, cfg, y, j);
    lemma_story_begun(h, cfg, y, j);
    lemma_story_paths(h, cfg, y, j);
    reveal(accounted_by);
    let (l, m) = (y.ls[j], y.whole()[j]);
    assert(same_life(l, m)) by {
        reveal(same_lives);
    }
    crate::placed::lemma_whole_fits(h, cfg, y.run, y.units, y.ls, j);
    assert(plain_acts(l.acts)) by {
        reveal(crate::placed::fits);
    }
    lemma_none_dropped(l, m);
    assert(crypto_given(h, cfg, m));
    lemma_whole_heard(h, cfg, l, m);
    lemma_dgrams_known(h, cfg, y.run, y.units, y.ls, j);
    lemma_dgrams_blind(h, cfg, l, m);
    lemma_dgrams_from(h, cfg, y.run, y.units, y.ls, j);
    lemma_from_whole(h, cfg, l, m);
    lemma_dgrams_ordered(h, cfg, y.run, y.units, y.ls, j);
    lemma_ordered_whole(h, cfg, l, m);
    lemma_dgrams_under(h, cfg, y.run, y.units, y.ls, j);
    lemma_under_whole(h, cfg, l, m);
    lemma_dgrams_shut(h, cfg, y.run, y.units, y.ls, j);
    lemma_shut_whole(h, cfg, l, m);
    crate::news::lemma_dgrams_news(h, cfg, y.run, y.units, y.ls, j);
    crate::news::lemma_news_whole(l, m);
    crate::asks::lemma_dgrams_asked(h, cfg, y.run, y.units, y.ls, j);
    crate::asks::lemma_asked_whole(h, cfg, l, m);
    crate::goaway_sent::lemma_goaways_after(h, cfg, y.run, y.units, y.ls, j);
    crate::goaway_sent::lemma_after_whole(h, cfg, l, m);
    crate::aborted::lemma_aborts_let(h, cfg, y.run, y.units, y.ls, j);
    lemma_aborts_whole(h, cfg, l, m);
    crate::one_id::lemma_one_lists(h, cfg, y.run, y.units, y.ls, j);
    lemma_ids_counted(h, cfg, y.run, y.units, y.ls, j);
    lemma_counted_whole(h, cfg, l, m);
    lemma_credits_opened(h, cfg, y.run, y.units, y.ls, j);
    lemma_opened_whole(h, cfg, l, m);
    lemma_closes_ok_all(h, cfg, y.run, y.units, y.ls, j, m);
    crate::refused_when::lemma_refused_up(h, cfg, y.run, y.units, y.ls, j);
    crate::refused_when::lemma_up_whole(h, cfg, l, m);
    assert(refused_live(h, cfg, l)) by {
        reveal(server_ok_run);
        crate::refused_live::lemma_lift_refused(h, cfg, y.run, y.units, y.ls, j);
    }
    crate::blind_timely::lemma_rest_refused(h, cfg, l, m);
    crate::one_id::lemma_list_whole(h, cfg, l, m);
    crate::late_reply::lemma_replies_timely(h, cfg, y.run, y.units, y.ls, j);
    crate::late_reply::lemma_timely_whole(h, l, m);
    crate::unreplied::lemma_lift_unreplied(h, cfg, y.run, y.units, y.ls, j);
    crate::unreplied::lemma_unreplied_whole(h, cfg, l, m);
    assert(crate::gone_told::run_told(h, cfg, y.run, y.units, y.ls)) by {
        assert(run_ok(h, cfg, y.run, y.units)) by {
            reveal(server_ok_run);
        }
        reveal(crate::gone_told::run_told);
    }
    lemma_ticks_shut(h, cfg, y.run, y.units, y.ls, j);
    lemma_keys_there(h, cfg, y.run, y.units, y.ls, j, m);
    crate::gone_idle::lemma_gone_timed(h, cfg, y, j);
    assert(crate::linked_all::sent_hushed(h, m.acts)) by {
        assert(server_ok_run(h, cfg, y.run, y.units) && crate::exact::lives_are(y.run, y.units, y.ls));
        crate::linked_all::lemma_hushed_lives(h, cfg, y.run, y.units, y.ls, j);
    }
    crate::quits_told::lemma_quits_told(h, cfg, y, j);
    reveal(life_had);
}

/// What of `act_ok` is not proved, of every act: it holds, or what its arm names as open does (`act_left`), or what is still open of a
/// client with several addresses does (`act_left_held`; `uncut` says of which lives the windows' growth is proved). It asks no more than `act_ok` of every act does; a premise of the master theorem
/// (`assembly::unproved`, carryover cl-final).
#[verifier::opaque]
pub open spec fn acts_left(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, uncut: spec_fn(int) -> bool, walked: spec_fn(int, int) -> bool) -> bool {
    forall|j: int, n: int| 0 <= j < ls.len() && 0 <= n < ls[j].acts.len() ==> act_fine(h, cfg, ls[j], n) || #[trigger] act_left(h, cfg, ls[j], n, walked(j, n)) || act_left_held(h, cfg,
        ls[j], n, uncut(j), walked(j, n))
}

/// A window that grew of a client with several addresses grew where it was used.
#[verifier::spinoff_prover]
proof fn lemma_held_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        grows_met(h, cfg, l),
        0 < n < l.acts.len(),
        l.acts[n] is Counted,
    ensures
        act_fine(h, cfg, l, n),
{
    let (a, k, pn, grow) = (l.acts.take(n), l.acts[n]->Counted_k, l.acts[n]->Counted_pn, l.acts[n]->grow);
    assert(counts_right(h, cfg, l) && !(l.acts[n - 1] is Gone)) by {
        reveal(life_had);
        reveal(ends_there);
    }
    assert(to_count(h, cfg, l, a, k, pn));
    assert(grow ==> is_acked(a, k, pn) && window_met(h, cfg, l, a, k, pn)) by {
        reveal(grows_met);
    }
    lemma_count_let(h, cfg, l, a, k, pn, grow);
    reveal(act_fine);
    lemma_is_counted(h, cfg, l, a, k, pn, grow);
}

/// What a datagram sent has of `window_left` where it fit its path's window and went where it may.
#[verifier::spinoff_prover]
proof fn lemma_held_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, uncut: bool, walked: bool)
    requires
        data_fits(h, cfg, l),
        aimed(h, cfg, l),
        act_left_held(h, cfg, l, n, uncut, walked),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
    ensures
        act_left(h, cfg, l, n, walked),
{
    hide(stays);
    hide(none_kept);
    hide(losses_counted);
    hide(persists_counted);
    hide(flight_bytes);
    hide(cc);
    hide(current_path);
    let a = l.acts.take(n);
    let (at, ps) = (l.acts[n]->Sent_at as int, l.acts[n]->Sent_ps);
    assert(weighs_any(h, at, ps) ==> path_fits(h, cfg, l, a, at, ps));
    assert(goes_there(h, cfg, l, a, ev_peer(h[at]), ps));
    if none_kept(h, cfg, l, a) && persists_counted(h, cfg, l, a) {
        lemma_lost_let(h, cfg, l, a);
    }
    reveal(window_left);
}

/// Where each `Act::Path` of the whole lives stands.
proof fn lemma_off_lives(h: Seq<Ev>, cfg: SpecConfig, y: Story)
    requires
        accounted_by(h, cfg, y),
    ensures
        forall|j: int| 0 <= j < y.whole().len() ==> off_road(h, (#[trigger] y.whole()[j]).acts),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, y.run, y.units)) by {
        reveal(accounted_by);
    }
    let n = y.units.len() as int;
    crate::roads::lemma_off_upto(h, cfg, y.run, y.units, n);
    crate::woven::lemma_wholes_upto(h, cfg, y.run, y.units, n, n);
    assert(y.whole().len() == whole_of(y.run, y.units, n).len()) by {
        reveal(accounted_by);
        reveal(crate::exact::lives_are);
        reveal(crate::woven::wholes);
    }
    assert forall|j: int| 0 <= j < y.whole().len() implies off_road(h, (#[trigger] y.whole()[j]).acts) by {
        assert(y.whole()[j].acts == whole_of(y.run, y.units, n)[j]);
    }
}

/// ... of one.
#[verifier::spinoff_prover]
proof fn lemma_life_of(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        one_clock(h),
        crate::tp_ids::params_plain(cfg),
        acts_left(h, cfg, y.whole(), |j: int| uncut(y.run, y.units, j), |j: int, n: int| walked_at(y.run, y.units, j, n)),
        0 <= j < y.whole().len(),
        off_road(h, y.whole()[j].acts),
        slept_well(h, cfg, y.whole()[j]),
    ensures
        life_ok(h, cfg, y.whole()[j]),
{
    hide(viewed);
    lemma_life_had(h, cfg, y, j);
    crate::paths_join::lemma_paths_join(h, cfg, y, j);
    let whole_uncut = uncut(y.run, y.units, j);
    let walked = |n: int| walked_at(y.run, y.units, j, n);
    let l = y.whole()[j];
    assert forall|n: int| 0 <= n < l.acts.len() implies act_fine(h, cfg, l, n) || #[trigger] act_left(h, cfg, l, n, walked(n)) || act_left_held(h, cfg, l, n, whole_uncut, walked(n)) by {
        lemma_left_at(h, cfg, y.whole(), |j: int| uncut(y.run, y.units, j), |j: int, n: int| walked_at(y.run, y.units, j, n), j, n);
    }
    assert(closes_known(h, cfg, l)) by {
        reveal(life_had);
    }
    assert(server_ok_run(h, cfg, y.run, y.units) && l.acts == whole_of(y.run, y.units, y.units.len() as int)[j]) by {
        reveal(accounted_by);
    }
    lemma_walked_of(h, cfg, y, j);
    lemma_walked_done(h, cfg, l, y.run, y.units, y.ls, j);
    lemma_life_ok(h, cfg, l, whole_uncut, walked);
}

/// What `walked_at` says of the turning acts of a life is so.
#[verifier::spinoff_prover]
proof fn lemma_walked_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        closes_known(h, cfg, l),
        l.acts == whole_of(run, units, units.len() as int)[j],
        crate::gone_told::run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        l == crate::woven::whole(run, units, ls)[j],
        same_life(ls[j], l),
        life_timed(h, ls[j]) && life_timed(h, l),
        // as `paths_join` gives it
        forall|n: int| 0 <= n < l.acts.len() && #[trigger] viewed(run, units, j, n) && is_turning(l.acts[n]) ==> settled(h, cfg, l, l.acts.take(n)),
    ensures
        forall|n: int| 0 <= n < l.acts.len() && #[trigger] walked_at(run, units, j, n) && is_turning(l.acts[n]) ==> turn_done(h, cfg, l, n),
{
    hide(server_ok_run);
    hide(closes_known);
    hide(viewed);
    hide(shut_sent);
    hide(told_why);
    hide(settled);
    assert forall|n: int| 0 <= n < l.acts.len() && #[trigger] walked_at(run, units, j, n) && is_turning(l.acts[n]) implies turn_done(h, cfg, l, n) by {
        assert(viewed(run, units, j, n) || shut_sent(run, units, j, n) || told_why(run, units, j, n) || idle_since(run, units, j, n) || unacked_before(run, units, j, n)) by {
            reveal(walked_at);
        }
        if viewed(run, units, j, n) {
            assert(settled(h, cfg, l, l.acts.take(n)));
            assert(may_go_on(h, cfg, l, l.acts.take(n))) by {
                reveal(may_go_on);
            }
        } else if shut_sent(run, units, j, n) {
            lemma_shut_sent(h, cfg, l, run, units, j, n);
        } else if told_why(run, units, j, n) {
            lemma_told_why(h, cfg, run, units, ls, l, j, n);
        } else if unacked_before(run, units, j, n) {
            lemma_unacked_go(h, cfg, l, run, units, j, n);
        } else {
            lemma_idle_why(h, cfg, l, run, units, j, n);
            assert(may_go_on(h, cfg, l, l.acts.take(n))) by {
                reveal(may_go_on);
            }
        }
        reveal(turn_done);
    }
}

/// What `lemma_walked_done` takes of the account.
#[verifier::spinoff_prover]
proof fn lemma_walked_of(h: Seq<Ev>, cfg: SpecConfig, y: Story, j: int)
    requires
        accounted_by(h, cfg, y),
        one_clock(h),
        0 <= j < y.whole().len(),
    ensures
        crate::gone_told::run_told(h, cfg, y.run, y.units, y.ls),
        0 <= j < y.ls.len(),
        y.whole()[j] == crate::woven::whole(y.run, y.units, y.ls)[j],
        same_life(y.ls[j], y.whole()[j]),
        life_timed(h, y.ls[j]) && life_timed(h, y.whole()[j]),
{
    assert(life_timed(h, y.whole()[j]) && same_lives(y.ls, y.whole()) && life_timed(h, y.ls[j])) by {
        reveal(accounted_by);
    }
    assert(same_life(y.ls[j], y.whole()[j])) by {
        reveal(same_lives);
    }
    assert(crate::gone_told::run_told(h, cfg, y.run, y.units, y.ls)) by {
        reveal(accounted_by);
        assert(run_ok(h, cfg, y.run, y.units)) by {
            reveal(server_ok_run);
        }
        reveal(crate::gone_told::run_told);
    }
}

/// `acts_left` of one act.
proof fn lemma_left_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, uncut: spec_fn(int) -> bool, walked: spec_fn(int, int) -> bool, j: int, n: int)
    requires
        acts_left(h, cfg, ls, uncut, walked),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
    ensures
        act_fine(h, cfg, ls[j], n) || act_left(h, cfg, ls[j], n, walked(j, n)) || act_left_held(h, cfg, ls[j], n, uncut(j), walked(j, n)),
{
    reveal(acts_left);
}

/// `life_ok` of every life, but for what is left (`act_left`, `slept_well`).
pub proof fn lemma_lives_ok(h: Seq<Ev>, cfg: SpecConfig, y: Story)
    requires
        accounted_by(h, cfg, y),
        one_clock(h),
        crate::tp_ids::params_plain(cfg),
        acts_left(h, cfg, y.whole(), |j: int| uncut(y.run, y.units, j), |j: int, n: int| walked_at(y.run, y.units, j, n)),
        forall|j: int| 0 <= j < y.whole().len() ==> slept_well(h, cfg, #[trigger] y.whole()[j]),
    ensures
        forall|j: int| 0 <= j < y.whole().len() ==> life_ok(h, cfg, #[trigger] y.whole()[j]),
        // and no life has `Dropped`, for each connection still has every path it ever had
        paths_kept(y.run.last()),
{
    assert(paths_kept(y.run.last())) by {
        reveal(accounted_by);
        lemma_paths_kept(h, cfg, y.run, y.units, y.units.len() as int);
    }
    lemma_off_lives(h, cfg, y);
    assert forall|j: int| 0 <= j < y.whole().len() implies life_ok(h, cfg, #[trigger] y.whole()[j]) by {
        lemma_life_of(h, cfg, y, j);
    }
}

/// Alone in its module: in `act_ok`'s the unfolding of `act_ok` at this act runs out of the limit.
pub mod lost_act {
    use vstd::prelude::*;

    use crate::master::*;
    use crate::theorem::{Ev, SpecConfig};
    use quic::api_spec::conn_api::SpecPathRtt;
    use quic::payload::PacketKind;

    pub proof fn lemma_lost_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, est: SpecPathRtt)
        requires
            a.len() > 0 && !(a.last() is Gone),
            lost_ok(h, cfg, l, a, k, pn, est),
        ensures
            act_ok(h, cfg, l, a, Act::Lost { k, pn, est }),
    {
        hide(lost_ok);
    }
}

} // verus!
