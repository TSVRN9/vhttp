//! `master::act_ok` of every act of a life, and so the middle conjunct of `life_ok`: one lemma for each arm, then by cases
//! (docs/areas/cl-actok.md). What an arm asks is split in two: what the clauses of `accounts_proved` and `recovery_proved` give, and what
//! they do not, which the `*_left` predicates here name, no more than that. An arm is done when its `_left` is `true`.
use vstd::prelude::*;

#[allow(unused_imports)]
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
use crate::one_road::road_let;
use crate::sent_ids::*;
#[allow(unused_imports)]
use crate::sent_shut::*;
#[allow(unused_imports)]
use crate::sent_known::*;
use vstd::arithmetic::power2::pow2;
use crate::story::{accounted_by, Story};
#[allow(unused_imports)]
use crate::strip::{same_life, same_lives};
#[allow(unused_imports)]
use crate::home_fits::{none_kept, weighs_any};
#[allow(unused_imports)]
use crate::stayed_run::{all_stayed, lemma_path_stayed, lemma_whole_stayed};
use crate::went_back_run::{all_back, lemma_not_stranded, lemma_path_after, lemma_whole_back};
use crate::lapsed_run::{all_lapsed, lemma_all_lapse, lemma_whole_lapsed, waited_enough};
use crate::pathed_burst::{act_bursts, all_bursts, bursts_at};
use crate::sent_on::{all_on, goes_right, probes_only, sent_on, went_on};
use crate::stay_sent::{window_had, windows_fit};
use crate::until_moved::{goes_past, lemma_young_act, lemma_young_all, lemma_young_turn, met_now, stays_to, young_all, young_at};
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use crate::whole_heard::*;
#[allow(unused_imports)]
use crate::woven::{plain_acts, whole};
#[cfg(verus_keep_ghost)]
use h3::conn::ctrl_preamble;
#[cfg(verus_keep_ghost)]
use quic::ack_track::ack_delay_field;
#[allow(unused_imports)]
use quic::api::recovery::BURST;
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

/// Why stream `id` was reset with `code`.
pub open spec fn reset_reason(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, code: u64) -> bool {
    let g = frames_in(h, a);
    ||| times_in(g, SpecFrame::StopSending { stream_id: id, error_code: code }) > 0
    ||| read_ids(a).contains(id) && (h3::api_spec::h3_refused::rfc_h3_abort(h3_seen(h, l, a), id, h3_read(a, id).1, code) || code
        == h3::codes::H3_REQUEST_REJECTED && turns_away(h, l, a, id))
    ||| reset_by(g, id) && (code == h3::codes::H3_REQUEST_INCOMPLETE || code == h3::codes::H3_REQUEST_CANCELLED)
    ||| code == h3::codes::H3_REQUEST_CANCELLED && !was_replied(a, id) && over_their_limit(h, cfg, l, a, id)
}

/// Of frame `f` sent in a packet of kind `k` to `to`, after the acts `a` and the frames `s`: what of `frame_ok` is not proved (carryover mm-reset-through, refusals-why).
#[verifier::opaque]
pub open spec fn frame_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Padding | SpecFrame::Ping | SpecFrame::Crypto { .. } | SpecFrame::Ack(_) | SpecFrame::RetireConnectionId(_) | SpecFrame::HandshakeDone => true,
        // `hushed`, wherever the client goes (`pathed_burst`)
        SpecFrame::Stream { .. } => true,
        // `close_said`
        SpecFrame::ConnectionClose { .. } => true,
        // `sent_order`, `credit_open`
        SpecFrame::MaxData(_) | SpecFrame::MaxStreamData { .. } | SpecFrame::MaxStreams { .. } | SpecFrame::DataBlocked(_) | SpecFrame::StreamDataBlocked { .. } | SpecFrame::StreamsBlocked { .. } => true,
        SpecFrame::ResetStream { stream_id, error_code, .. } => {
            // mm-reset-through: quic forgets at a reset what of the stream was acknowledged
            &&& !all_through(h, a, stream_id)
            // of a response that was refused: it was past the client's limit
            &&& refused_late(h, a, stream_id, error_code) ==> reset_reason(h, cfg, l, a, stream_id, error_code)
        },
        SpecFrame::StopSending { stream_id, error_code } => refused_late(h, a, stream_id, error_code) ==> read_reason(h, l, a, stream_id, error_code)
            || !was_replied(a, stream_id) && over_their_limit(h, cfg, l, a, stream_id),
        // `echoes_kept`: one response for each challenge, where it came from; a challenge is `asks_anew`'s
        SpecFrame::PathResponse(_) | SpecFrame::PathChallenge(_) => true,
        // `ids_numbered`, `one_id`, `ids_count`
        SpecFrame::NewConnectionId { .. } => true,
    }
}

/// Of packet `j` of `ps`: what of `packet_allowed` is not proved, that of its frames (`frame_left`; carryover mm-reset-through).
#[verifier::opaque]
pub open spec fn packet_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int) -> bool {
    let p = ps[j];
    forall|i: int| 0 <= i < p.frames.len() ==> frame_left(
        h,
        cfg,
        l,
        a,
        sent_before(h, a, now, to, ps, j, i),
        p.kind,
        p.pn,
        to,
        #[trigger] p.frames[i],
    )
}

/// Every persistent congestion that the acts `a` showed was counted: of `losses_counted`, what is not proved (carryover mm-persist-all).
pub open spec fn persists_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|to: Addr, i: int, j: int| #[trigger] persistent_seen(h, cfg, l, a, to, i, j) ==> persisted(h, a, to, i, j)
}

/// Of where the datagram `h[at]` goes, and of its window, what is not proved (carryover mm-persist-all, mm-rec-paths).
#[verifier::opaque]
pub open spec fn window_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    let to = ev_peer(h[at]);
    if stays_to(h, l, a.len() as int) {
        // mm-persist-all
        weighs_any(h, at, ps) ==> persists_counted(h, cfg, l, a) || probes(h, a) > 0 && can_probe(ps)
    } else {
        // carryover mm-rec-paths: where it goes is proved (`sent_on::all_on`)
        &&& weighs_any(h, at, ps) ==> losses_counted(h, cfg, l, a) && flight_bytes(h, cfg, l, a, to) + ps_flight(ps) <= cc(h, a, to).cwnd || probes(
            h,
            a,
        ) > 0 && can_probe(ps)
    }
}

/// Of the datagram `h[at]`: what of `sent_allowed` is not proved, but for its packets (`packet_left`; carryover mm-path-room).
#[verifier::opaque]
pub open spec fn dgram_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>) -> bool {
    let to = ev_peer(h[at]);
    let now = ev_now(h[at]);
    let d = ev_data(h[at]);
    // mm-path-room
    &&& (exists|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse))
        ==> d.len() >= MIN_INITIAL_DATAGRAM || !validated(h, a, to)
    &&& window_left(h, cfg, l, a, at, ps)
}

pub open spec fn sent_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    &&& dgram_left(h, cfg, l, a, at, ps)
    &&& forall|j: int| 0 <= j < ps.len() ==> packet_left(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, #[trigger] gens_at(gens, j), j)
}

/// `act_ok` of act `n` of life `l`.
#[verifier::opaque]
pub open spec fn act_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    act_ok(h, cfg, l, l.acts.take(n), l.acts[n])
}

/// Of the order of the acts: what is not proved (carryover mm-rec-paths, mm-quits-settled).
#[verifier::opaque]
pub open spec fn order_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    // mm-rec-paths: after the client moved, or before it but with no datagram sent in between; mm-quits-settled: a connection that does nothing more
    // but close
    is_turning(l.acts[n]) && !goes_past(h, l, n) ==> may_go_on(h, cfg, l, l.acts.take(n))
}

/// The acts before which all that the last packet decided is done.
pub open spec fn is_turning(x: Act) -> bool {
    x is Tick || x is Opened || x is Sent
}

/// Of loss recovery's acts: what is not proved (carryover mm-rec-paths).
#[verifier::opaque]
pub open spec fn verdict_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    let a = l.acts.take(n);
    match l.acts[n] {
        Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => stays_to(h, l, n),
        _ => true,
    }
}

/// `Gone`: what is not proved (carryover e5-deadlines).
#[verifier::opaque]
pub open spec fn gone_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    gone_ok(h, cfg, l, a)
}

/// Of act `n` of life `l`: what of `act_ok` is not proved (carryover mm-rec-paths, mm-path-act, and those of the arms).
pub open spec fn act_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    &&& order_left(h, cfg, l, n)
    &&& match l.acts[n] {
        Act::Tick { .. } | Act::Opened { .. } | Act::Tls { .. } | Act::Read { .. } | Act::Reset { .. } => true,
        // audit-late-initial: that no packet before it in its datagram took its keys
        Act::Refused { p, .. } => !keys_gone(h, cfg, l, l.acts.take(n), p.kind),
        // mm-reply-known: that HTTP/3 had not read the request as malformed in an earlier turn
        Act::Reply { id } => !error_known(h, l.acts.take(n), id),
        // mm-rec-paths: all of it, after the client left its first address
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
        // of a connection that goes back where the validation of its path failed, all is proved (`went_back_run`), and of one that stays where
        // it was before the packet (`stayed_run`); not of one that the packet has leave both addresses for a validated one
        Act::Path { to } => n > 0 && (l.acts[n - 1] is Lapsed || l.acts[n - 1] is Opened && to == on_path(h, l.acts.take(n - 1))) || act_fine(h, cfg, l, n),
        // ... and of the challenges it gave up that each was out (`lapsed_run`), not how long the server waited
        Act::Lapsed { of } => forall|y: Addr| #[trigger] of.contains(y) ==> waited_enough(h, cfg, l, l.acts.take(n), y),
        // e5-deadlines
        Act::Gone { .. } => gone_left(h, cfg, l, l.acts.take(n)),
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
    &&& young_all(h, cfg, l) && stays_home(h, l) && crate::live_rx::opened_live(h, cfg, l, l.acts)
    &&& ends_there(h, l) && all_came(h, cfg, l) && acts_heard(h, cfg, l) && all_fresh(h, cfg, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l) && dgrams_under(h, l)
    &&& dgrams_news(l) && crate::asks::dgrams_asked(h, l) && crate::goaway_sent::goaways_after(h, l) && aborts_let(h, l) && crate::one_id::one_list(l) && ids_counted(h, cfg, l) && credits_opened(h, l) && closes_ok_all(h, cfg, l) && crate::born_on::begun_asked(h, l) && none_dropped(l)
    &&& crate::client_reset::acts_reset(h, l) && crate::spent::dgrams_unspent(h, cfg, l) && dgrams_shut(h, l) && theirs_last(h, cfg, l) && crate::refused_when::refused_up(h, cfg, l)
    &&& all_on(h, l.acts) && all_bursts(h, cfg, l, l.acts) && all_lapsed(h, l.acts) && all_back(h, l.acts) && all_stayed(h, l.acts)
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
    &&& abort_let(h, l, a, f)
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
        !told_first(h, a, f),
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
        frame_left(h, cfg, l, a, s, k, pn, to, f),
        frame_had(h, cfg, l, a, s, k, pn, to, f),
    ensures
        frame_fine(h, cfg, l, a, s, k, pn, to, f),
{
    reveal(frame_fine);
    reveal(frame_had);
    reveal(frame_left);
    reveal(id_counted);
    reveal(credit_opened);
    reveal(close_fine);
    if let SpecFrame::NewConnectionId { seq, retire_prior_to, .. } = f {
        // no more than the client allows, counted before any is retired (RFC 9000 §5.1.1)
        our_seqs(s, frames_in(h, a)).insert(seq).lemma_len_filter(|q: u64| q >= retire_prior_to);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_frame_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        frame_left(h, cfg, l, a, s, k, pn, to, f),
        frame_had(h, cfg, l, a, s, k, pn, to, f),
        f is Stream ==> !told_first(h, a, f),
    ensures
        frame_fine(h, cfg, l, a, s, k, pn, to, f),
{
    if f is Stream {
        lemma_stream_had(h, cfg, l, a, s, k, pn, to, f);
        lemma_stream_order(h, cfg, l, a, s, k, pn, to, f);
        assert(!told_first(h, a, f)) by {
            reveal(frame_left);
        }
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
    &&& keys_of(h, cfg, l, a, p.kind, gens[j]) is Some && !discarded(h, cfg, l, a, p.kind)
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
        replies_owed(h, cfg, l) && crypto_said(h, cfg, l) && causes_kept(h, l) && echoes_kept(h, l) && crate::goaway_sent::goaways_after(h, l) && aborts_let(h, l) && ids_numbered(h, l) && crate::one_id::one_list(l) && ids_counted(h, cfg, l) && credits_opened(h, l) && credit_kept(h, cfg, l) && closes_known(h, cfg, l) && closes_ok_all(h, cfg, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l),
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
    assert(dgram_aborts(h, l, a, ps)) by {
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
        replies_owed(h, cfg, l) && crypto_said(h, cfg, l) && causes_kept(h, l) && echoes_kept(h, l) && crate::goaway_sent::goaways_after(h, l) && aborts_let(h, l) && ids_numbered(h, l) && crate::one_id::one_list(l) && ids_counted(h, cfg, l) && credits_opened(h, l) && credit_kept(h, cfg, l) && closes_known(h, cfg, l) && closes_ok_all(h, cfg, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l) && dgrams_under(h, l),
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

/// The frames of packet `j`.
#[verifier::opaque]
spec fn frames_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int) -> bool {
    forall|i: int| 0 <= i < ps[j].frames.len() ==> frame_fine(
        h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, #[trigger] ps[j].frames[i])
}

#[verifier::spinoff_prover]
proof fn lemma_frames_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        0 <= j < ps.len(),
        packet_had(h, cfg, l, a, now, to, ps, gens, j),
        packet_left(h, cfg, l, a, now, to, ps, gens, j),
        crate::hushed::hushed(h, a, ps),
    ensures
        frames_fine(h, cfg, l, a, now, to, ps, j),
{
    reveal(packet_had);
    reveal(packet_left);
    reveal(frames_fine);
    assert forall|i: int| 0 <= i < ps[j].frames.len() implies frame_fine(
        h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, #[trigger] ps[j].frames[i]) by {
        assert(ps[j].frames[i] is Stream ==> !told_first(h, a, ps[j].frames[i])) by {
            reveal(crate::hushed::hushed);
        }
        lemma_frame_arm(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, ps[j].frames[i]);
    }
}

/// `packet_allowed` but for the frames.
#[verifier::opaque]
spec fn packet_plain(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int) -> bool {
    let (p, g) = (ps[j], frames_in(h, a));
    &&& protect_ok(p)
    &&& pn_len_ok(p.pn, top_named(g, p.kind), p.pn_len as nat)
    &&& keys_of(h, cfg, l, a, p.kind, gens[j]) is Some && !discarded(h, cfg, l, a, p.kind)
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
        packet_left(h, cfg, l, a, now, to, ps, gens, j),
    ensures
        packet_plain(h, cfg, l, a, to, ps, gens, j),
{
    reveal(packet_had);
    reveal(packet_left);
    reveal(packet_plain);
}

#[verifier::spinoff_prover]
proof fn lemma_packet_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        0 <= j < ps.len(),
        packet_had(h, cfg, l, a, now, to, ps, gens, j),
        packet_left(h, cfg, l, a, now, to, ps, gens, j),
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
        packet_left(h, cfg, l, a, now, to, ps, gens, j),
    ensures
        ({
            let (p, g) = (ps[j], frames_in(h, a));
            &&& retires_other(h, a, p) || twice_given(h, a, p.dcid)
            &&& cid_for(h, a, p.dcid, to) || theirs(g, a, p.dcid) && id_goes(h, a, p.dcid, to) && forall|i: int| 0 <= i < p.frames.len() ==> (#[trigger] p.frames[i]) is ConnectionClose
        }),
{
    reveal(packet_had);
    reveal(packet_left);
    reveal(road_let);
    let (p, g) = (ps[j], frames_in(h, a));
    if only_closes(ps) {
        assert forall|i: int| 0 <= i < p.frames.len() implies (#[trigger] p.frames[i]) is ConnectionClose by {
            assert(ps[j].frames[i] is ConnectionClose);
        }
    } else {
        let s = choose|s: u64| #[trigger] held_id(h, a, p, s);
        assert(is_seq(g, a, s, p.dcid));
        if !retires_other(h, a, p) {
            let i = choose|i: int| 0 <= i < p.frames.len() && ((#[trigger] p.frames[i]) matches SpecFrame::RetireConnectionId(q) && is_seq(g, a, q, p.dcid));
            let q = p.frames[i]->RetireConnectionId_0;
            assert(q != s);
            assert(is_seq(g, a, q, p.dcid));
        }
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
    &&& dgram_known(h, cfg, l, a, at, ps) && dgram_from(h, cfg, a, at, ps) && dgram_news(a, ps)
    &&& at_home(h, a, ev_peer(h[at]))
}

#[verifier::spinoff_prover]
proof fn lemma_hush_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
    ensures
        crate::hushed::hushed(h, l.acts.take(n), l.acts[n]->Sent_ps),
{
    let a = l.acts.take(n);
    assert(all_bursts(h, cfg, l, l.acts) && crate::home_ack::apart_all(pkts(h, l.acts))) by {
        reveal(life_had);
        crate::home_full::lemma_rise_apart(h, l);
    }
    assert(crate::pathed_burst::hush_in(h, a, l.acts[n]->Sent_ps)) by {
        reveal(all_bursts);
        assert(act_bursts(h, cfg, l, l.acts.take(n), l.acts[n]));
        reveal(act_bursts);
    }
    lemma_pkts_prefix(h, l.acts, n);
    crate::home_full::lemma_apart_first(pkts(h, a), pkts(h, l.acts));
    reveal(crate::pathed_burst::hush_in);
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
    lemma_hush_arm(h, cfg, l, n);
    assert forall|j: int| 0 <= j < ps.len() implies packet_fine(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, #[trigger] gens_at(gens, j), j) by {
        lemma_had_frames(h, cfg, l);
        lemma_had_packets(h, cfg, l);
        lemma_packet_had(h, cfg, l, n, j);
        assert(packet_left(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, j), j));
        lemma_frames_arm(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens, j);
        lemma_packet_arm(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_had(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        dgrams_sealed(h, cfg, l) && amp_kept(h, cfg, l) && closes_kept(h, l) && all_fresh(h, cfg, l),
        errors_end(h, cfg, l) && close_last(l) && reads_heard(h, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l) && dgrams_news(l) && crate::asks::dgrams_asked(h, l),
        stays_home(h, l),
        0 < n < l.acts.len(),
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
        assert(a[0] == l.acts[0]);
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
    &&& amp_ok(h, cfg, l, a, at) && at_home(h, a, to)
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
    &&& to == current_path(h, cfg, l, a) || (forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames)) || only_closes(ps) && (shut_since(
        a,
    ) || waited_out(h, a, to))
    &&& weighs_any(h, at, ps) ==> losses_counted(h, cfg, l, a) && flight_bytes(h, cfg, l, a, to) + ps_flight(ps) <= cc(h, a, to).cwnd || probes(h, a) > 0
        && can_probe(ps)
    &&& weighs_any(h, at, ps) ==> burst(h, cfg, l, a, false) + ps_flight(ps) <= BURST || probes(h, a) > 0 && can_probe(ps)
}

#[verifier::spinoff_prover]
proof fn lemma_window_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>)
    requires
        window_left(h, cfg, l, a, at, ps),
        window_had(h, cfg, l, a, at, ps),
        went_on(h, a, at, ps),
        bursts_at(h, cfg, l, a, at, ps),
    ensures
        window_fine(h, cfg, l, a, at, ps),
{
    hide(stays_to);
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
    reveal(went_on);
    reveal(bursts_at);
    assert(current_path(h, cfg, l, a) == on_path(h, a)) by {
        reveal(current_path);
    }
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
        dgram_left(h, cfg, l, a, at, ps),
        window_had(h, cfg, l, a, at, ps),
        went_on(h, a, at, ps),
        bursts_at(h, cfg, l, a, at, ps),
    ensures
        sent_allowed(h, cfg, l, a, at, ps, gens),
{
    lemma_plain_let(h, cfg, l, a, at, ps, gens);
    assert(window_left(h, cfg, l, a, at, ps)) by {
        reveal(dgram_left);
    }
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
        dgram_left(h, cfg, l, a, at, ps),
    ensures
        (exists|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse))
        ==> ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM || !(validated(h, a, ev_peer(h[at])) || full_fits(h, a, at as nat, ev_peer(h[at]))),
{
    reveal(dgram_had);
    reveal(dgram_from);
    reveal(crate::room_told::sized);
    reveal(dgram_left);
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
        a.len() > 0 && !(a.last() is Gone) && !left_stranded(h, a),
        may_go_on(h, cfg, l, a),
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
        Act::Opened { at, off, gen, seen, p } => (this_turns(h, a, at) || held_back(h, cfg, l, a, at, p)) && opened_ok(h, cfg, l, a, at, off, gen, seen, p)
            && !keys_gone(h, cfg, l, a, p.kind),
        Act::Refused { at, off, gen, seen, p, code } => (this_turns(h, a, at) || held_back(h, cfg, l, a, at, p)) && refused_ok(
            h, cfg, l, a, at, off, gen, seen, p, code) && !keys_gone(h, cfg, l, a, p.kind),
        _ => true,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_taken_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        all_came(h, cfg, l) && acts_heard(h, cfg, l) && acts_rested(h, l),
        crate::live_rx::opened_live(h, cfg, l, l.acts),
        act_left(h, cfg, l, n),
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
    if l.acts[n] is Opened {
        reveal(crate::live_rx::opened_live);
        reveal(keys_gone);
    }
}

/// A packet that is not the life's first.
#[verifier::spinoff_prover]
proof fn lemma_is_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: quic::datagram::SpecPlain)
    requires
        a.len() > 0 && !(a.last() is Gone) && !left_stranded(h, a),
        may_go_on(h, cfg, l, a),
        taken_fine(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
    reveal(may_go_on);
    reveal(taken_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_is_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: quic::datagram::SpecPlain, code: u64)
    requires
        a.len() > 0 && !(a.last() is Gone) && !left_stranded(h, a),
        still_up(h, cfg, l, a, Act::Refused { at, off, gen, seen, p, code }),
        taken_fine(h, cfg, l, a, Act::Refused { at, off, gen, seen, p, code }),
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
    ensures
        act_fine(h, cfg, l, 0),
{
    hide(still_up);
    reveal(act_fine);
    reveal(may_go_on);
    reveal(taken_fine);
    reveal(crate::born_on::begun_asked);
    reveal(left_stranded);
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
        ends_there(h, l) && may_go_on(h, cfg, l, l.acts.take(n)),
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone) && !left_stranded(h, l.acts.take(n)),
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
        gone_left(h, cfg, l, a),
    ensures
        act_ok(h, cfg, l, a, Act::Gone { at }),
{
    reveal(gone_left);
}

#[verifier::spinoff_prover]
proof fn lemma_is_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        crypto_given(h, cfg, l),
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone) && !left_stranded(h, l.acts.take(n)),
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
        !(l.acts[n - 1] is Gone) && !left_stranded(h, l.acts.take(n)),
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
        !(l.acts[n - 1] is Gone) && !left_stranded(h, l.acts.take(n)),
        l.acts[n] matches Act::Reply { id } && !error_known(h, l.acts.take(n), id),
    ensures
        act_ok(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    assert(says_owed(h, cfg, l, l.acts.take(n), l.acts[n]));
}

#[verifier::spinoff_prover]
proof fn lemma_is_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        crate::client_reset::acts_reset(h, l),
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone) && !left_stranded(h, l.acts.take(n)),
        l.acts[n] is Reset,
    ensures
        act_fine(h, cfg, l, n),
{
    let a = l.acts.take(n);
    assert(this_turns(h, a, l.acts[n]->Reset_at) && reset_ok(h, a, l.acts[n]->Reset_at)) by {
        reveal(crate::client_reset::acts_reset);
    }
    assert(a.len() > 0 && a.last() == l.acts[n - 1]);
    lemma_reset_let(h, cfg, l, a, l.acts[n]->Reset_at);
    reveal(act_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_reset_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        this_turns(h, a, at) && reset_ok(h, a, at),
        a.len() > 0 && !(a.last() is Gone) && !left_stranded(h, a),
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
        young_all(h, cfg, l),
        stays_to(h, l, n),
        0 <= n < l.acts.len(),
    ensures
        met_now(h, cfg, l, n),
        !is_turning(l.acts[n]) ==> ruled(h, cfg, l, n),
{
    let x = lemma_young_act(h, cfg, l, n);
    reveal(ruled);
}

/// A `Tick`, an `Opened` or a `Sent` finds all that the last packet decided done.
#[verifier::spinoff_prover]
proof fn lemma_order_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        young_all(h, cfg, l),
        all_back(h, l.acts),
        order_left(h, cfg, l, n),
        0 < n < l.acts.len(),
    ensures
        is_turning(l.acts[n]) ==> may_go_on(h, cfg, l, l.acts.take(n)),
        !(l.acts[n] is Path || l.acts[n] is Gone) ==> !left_stranded(h, l.acts.take(n)),
{
    reveal(order_left);
    if !(l.acts[n] is Path || l.acts[n] is Gone) {
        lemma_not_stranded(h, l.acts, n);
    }
    if is_turning(l.acts[n]) && goes_past(h, l, n) {
        lemma_young_turn(h, cfg, l, n);
        reveal(may_go_on);
    }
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
        a.len() > 0 && !(a.last() is Gone) && !left_stranded(h, a),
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
        !(l.acts[n - 1] is Gone) && !left_stranded(h, l.acts.take(n)),
        lost_ok(h, cfg, l, l.acts.take(n), l.acts[n]->Lost_k, l.acts[n]->Lost_pn, l.acts[n]->Lost_est),
        l.acts[n] is Lost,
    ensures
        act_ok(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    hide(sent_allowed);
}

#[verifier::spinoff_prover]
proof fn lemma_was_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        verdict_left(h, cfg, l, n),
        stays_to(h, l, n) ==> ruled(h, cfg, l, n),
        l.acts[n] is Lost,
    ensures
        lost_ok(h, cfg, l, l.acts.take(n), l.acts[n]->Lost_k, l.acts[n]->Lost_pn, l.acts[n]->Lost_est),
{
    reveal(ruled);
    reveal(verdict_left);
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
        ruled(h, cfg, l, n) && met_now(h, cfg, l, n),
        l.acts[n] is Counted,
    ensures
        count_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Counted_k, l.acts[n]->Counted_pn, l.acts[n]->grow),
{
    let (a, k, pn) = (l.acts.take(n), l.acts[n]->Counted_k, l.acts[n]->Counted_pn);
    assert(to_count(h, cfg, l, a, k, pn)) by {
        reveal(ruled);
    }
    assert(l.acts[n]->grow ==> is_acked(a, k, pn) && window_met(h, cfg, l, a, k, pn)) by {
        reveal(met_now);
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
        a.len() > 0 && !(a.last() is Gone) && !left_stranded(h, a),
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
        ruled(h, cfg, l, n) && met_now(h, cfg, l, n),
        l.acts[n] is Pto,
    ensures
        probe_fine(h, cfg, l, l.acts.take(n), l.acts[n]->Pto_k),
{
    assert(pto_due(h, cfg, l, l.acts.take(n), l.acts[n]->Pto_k)) by {
        reveal(ruled);
    }
    assert(probe_let(h, cfg, l, l.acts.take(n))) by {
        reveal(met_now);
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
        a.len() > 0 && !(a.last() is Gone) && !left_stranded(h, a),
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
        !(l.acts[n - 1] is Gone) && !left_stranded(h, l.acts.take(n)),
        lasts_anew(h, cfg, l, l.acts.take(n), l.acts[n]->Persist_to),
        l.acts[n] is Persist,
    ensures
        act_ok(h, cfg, l, l.acts.take(n), l.acts[n]),
{
}

#[verifier::spinoff_prover]
proof fn lemma_verdict_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 < n < l.acts.len(),
        !(l.acts[n - 1] is Gone) && !left_stranded(h, l.acts.take(n)),
        verdict_left(h, cfg, l, n),
        stays_to(h, l, n) ==> ruled(h, cfg, l, n) && met_now(h, cfg, l, n),
        l.acts[n] is Acked || l.acts[n] is Lost || l.acts[n] is Counted || l.acts[n] is Pto || l.acts[n] is Persist,
    ensures
        act_fine(h, cfg, l, n),
{
    if l.acts[n] is Lost {
        lemma_was_lost(h, cfg, l, n);
    }
    reveal(verdict_left);
    reveal(act_fine);
    match l.acts[n] {
        Act::Acked { k, pn } => {
            lemma_was_acked(h, cfg, l, n);
            lemma_is_acked(h, cfg, l, l.acts.take(n), k, pn);
        },
        Act::Lost { .. } => lemma_is_lost(h, cfg, l, n),
        Act::Counted { k, pn, grow } => {
            lemma_was_counted(h, cfg, l, n);
            lemma_is_counted(h, cfg, l, l.acts.take(n), k, pn, grow);
        },
        Act::Pto { k } => {
            lemma_was_due(h, cfg, l, n);
            reveal(probe_fine);
            lemma_is_pto(h, cfg, l, l.acts.take(n), k);
        },
        _ => {
            lemma_was_persist(h, cfg, l, n);
            lemma_is_persist(h, cfg, l, n);
        },
    }
}

// =====================================================================================================================
// By cases
// =====================================================================================================================

proof fn lemma_had_frames(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_had(h, cfg, l),
    ensures
        replies_owed(h, cfg, l) && crypto_said(h, cfg, l) && causes_kept(h, l) && echoes_kept(h, l) && crate::goaway_sent::goaways_after(h, l) && aborts_let(h, l) && ids_numbered(h, l) && crate::one_id::one_list(l) && ids_counted(h, cfg, l) && credits_opened(h, l) && credit_kept(h, cfg, l) && closes_known(h, cfg, l) && closes_ok_all(h, cfg, l) && dgrams_known(h, cfg, l) && dgrams_from(h, cfg, l) && dgrams_ordered(h, cfg, l),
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
{
    assert(dgrams_from(h, cfg, l) && young_all(h, cfg, l) && (l.acts[0] is Opened || l.acts[0] is Refused)) by {
        reveal(life_had);
    }
    crate::stay_sent::lemma_window_had(h, cfg, l, n);
}

/// Where the datagram goes, of a client at any address.
proof fn lemma_went_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
    ensures
        went_on(h, l.acts.take(n), l.acts[n]->Sent_at as int, l.acts[n]->Sent_ps),
{
    assert(all_on(h, l.acts)) by {
        reveal(life_had);
    }
    reveal(all_on);
    assert(sent_on(h, l.acts.take(n), l.acts[n]));
    reveal(sent_on);
    reveal(went_on);
}

/// The burst limit, of a client at any address.
proof fn lemma_bursts_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
    ensures
        bursts_at(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_at as int, l.acts[n]->Sent_ps),
{
    assert(all_bursts(h, cfg, l, l.acts)) by {
        reveal(life_had);
    }
    reveal(all_bursts);
    assert(act_bursts(h, cfg, l, l.acts.take(n), l.acts[n]));
    reveal(act_bursts);
    reveal(bursts_at);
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
    lemma_went_arm(h, cfg, l, n);
    lemma_bursts_arm(h, cfg, l, n);
    lemma_sent_let(h, cfg, l, a, at, ps, gens);
}

/// A packet opened, or refused.
#[verifier::spinoff_prover]
proof fn lemma_later_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        act_left(h, cfg, l, n),
        0 < n < l.acts.len(),
        l.acts[n] is Opened || l.acts[n] is Refused,
    ensures
        act_fine(h, cfg, l, n),
{
    assert(young_all(h, cfg, l) && all_lapsed(h, l.acts) && all_back(h, l.acts)) by {
        reveal(life_had);
    }
    lemma_order_arm(h, cfg, l, n);
    assert(!(l.acts[n - 1] is Gone)) by {
        reveal(life_had);
        reveal(ends_there);
    }
    assert(taken_fine(h, cfg, l, l.acts.take(n), l.acts[n])) by {
        reveal(life_had);
        lemma_taken_arm(h, cfg, l, n);
    }
    assert(l.acts[n] is Refused ==> still_up(h, cfg, l, l.acts.take(n), l.acts[n])) by {
        reveal(life_had);
        reveal(crate::refused_when::refused_up);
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
proof fn lemma_later_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        act_left(h, cfg, l, n),
        0 < n < l.acts.len(),
        l.acts[n] is Acked || l.acts[n] is Lost || l.acts[n] is Counted || l.acts[n] is Pto || l.acts[n] is Persist,
    ensures
        act_fine(h, cfg, l, n),
{
    assert(young_all(h, cfg, l) && all_lapsed(h, l.acts) && all_back(h, l.acts)) by {
        reveal(life_had);
    }
    lemma_order_arm(h, cfg, l, n);
    assert(!(l.acts[n - 1] is Gone)) by {
        reveal(life_had);
        reveal(ends_there);
    }
    if !act_fine(h, cfg, l, n) {
        if stays_to(h, l, n) {
            lemma_ruled(h, cfg, l, n);
        }
        reveal(life_had);
        lemma_verdict_arm(h, cfg, l, n);
    }
}

/// Waits given up.
#[verifier::spinoff_prover]
proof fn lemma_lapsed_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        act_left(h, cfg, l, n),
        0 < n < l.acts.len(),
        l.acts[n] is Lapsed,
    ensures
        act_fine(h, cfg, l, n),
{
    assert(young_all(h, cfg, l) && all_lapsed(h, l.acts) && all_back(h, l.acts)) by {
        reveal(life_had);
    }
    lemma_order_arm(h, cfg, l, n);
    assert(!(l.acts[n - 1] is Gone)) by {
        reveal(life_had);
        reveal(ends_there);
    }
    lemma_all_lapse(h, cfg, l, n);
    assert(l.acts.take(n).last() == l.acts[n - 1]);
    reveal(act_fine);
}

/// Back to the address validated last, or where it was.
#[verifier::spinoff_prover]
proof fn lemma_path_arm(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        act_left(h, cfg, l, n),
        0 < n < l.acts.len(),
        l.acts[n] is Path,
    ensures
        act_fine(h, cfg, l, n),
{
    if !act_fine(h, cfg, l, n) {
        assert(all_back(h, l.acts) && all_stayed(h, l.acts)) by {
            reveal(life_had);
        }
        if l.acts[n - 1] is Lapsed {
            lemma_path_after(h, l.acts, n);
        } else {
            lemma_path_stayed(h, cfg, l, l.acts, n);
        }
        assert(l.acts.take(n).last() == l.acts[n - 1]);
        reveal(path_ok);
        reveal(act_fine);
    }
}

/// Every act but the first.
#[verifier::spinoff_prover]
proof fn lemma_later_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        act_left(h, cfg, l, n),
        0 < n < l.acts.len(),
    ensures
        act_fine(h, cfg, l, n),
{
    assert(young_all(h, cfg, l) && all_lapsed(h, l.acts) && all_back(h, l.acts)) by {
        reveal(life_had);
    }
    lemma_order_arm(h, cfg, l, n);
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
            lemma_later_taken(h, cfg, l, n);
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
            lemma_later_ruled(h, cfg, l, n);
        },
        Act::Gone { at } => {
            reveal(act_fine);
            lemma_is_gone(h, cfg, l, l.acts.take(n), at);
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
        Act::Path { .. } => {
            lemma_path_arm(h, cfg, l, n);
        },
        Act::Lapsed { .. } => {
            lemma_lapsed_arm(h, cfg, l, n);
        },
    }
}

/// `act_ok` of every act.
#[verifier::spinoff_prover]
pub proof fn lemma_act_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        life_had(h, cfg, l),
        act_left(h, cfg, l, n),
        0 <= n < l.acts.len(),
    ensures
        act_fine(h, cfg, l, n),
{
    if n > 0 {
        lemma_later_ok(h, cfg, l, n);
    } else {
        assert(all_came(h, cfg, l) && crate::born_on::begun_asked(h, l) && taken_fine(h, cfg, l, l.acts.take(0), l.acts[0])) by {
            reveal(life_had);
            lemma_taken_arm(h, cfg, l, 0);
        }
        assert(l.acts[0] is Refused ==> still_up(h, cfg, l, l.acts.take(0), l.acts[0])) by {
            reveal(life_had);
            reveal(crate::refused_when::refused_up);
        }
        lemma_begins_arm(h, cfg, l);
        lemma_first_settled(h, cfg, l);
        lemma_join_first(h, cfg, l);
    }
}

/// `life_ok`, but for what is left of its acts (`act_left`) and for how long the server slept (`asleep_ok`).
#[verifier::spinoff_prover]
pub proof fn lemma_life_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_had(h, cfg, l),
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l) && goaways_ok(h, l),
        forall|n: int| 0 <= n < l.acts.len() ==> act_fine(h, cfg, l, n) || #[trigger] act_left(h, cfg, l, n),
        slept_well(h, cfg, l),
    ensures
        life_ok(h, cfg, l),
{
    assert(life_timed(h, l)) by {
        reveal(life_had);
    }
    assert forall|n: int| 0 <= n < l.acts.len() implies act_fine(h, cfg, l, n) by {
        let _ = act_left(h, cfg, l, n);
        if !act_fine(h, cfg, l, n) {
            lemma_act_ok(h, cfg, l, n);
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
    crate::one_id::lemma_list_whole(h, cfg, l, m);
    crate::sent_on::lemma_whole_on(h, cfg, y.run, y.units, y.ls, j);
    crate::pathed_burst::lemma_whole_bursts(h, cfg, y.run, y.units, y.ls, j);
    lemma_whole_lapsed(h, cfg, y.run, y.units, y.ls, j);
    lemma_whole_back(h, cfg, y.run, y.units, y.ls, j);
    lemma_whole_stayed(h, cfg, y.run, y.units, y.ls, j);
    lemma_young_all(h, cfg, m);
    crate::live_run::lemma_whole_live(h, cfg, y.run, y.units, y.ls, j, m);
    reveal(life_had);
}

/// What of `act_ok` is not proved, of every act: it holds, or what its arm names as open does (`act_left`). It asks no more than `act_ok` of every
/// act does; a premise of the master theorem (`assembly::unproved`, carryover cl-final).
#[verifier::opaque]
pub open spec fn acts_left(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int, n: int| 0 <= j < ls.len() && 0 <= n < ls[j].acts.len() ==> act_fine(h, cfg, ls[j], n) || #[trigger] act_left(h, cfg, ls[j], n)
}

/// `life_ok` of every life, but for what is left (`act_left`, `slept_well`).
pub proof fn lemma_lives_ok(h: Seq<Ev>, cfg: SpecConfig, y: Story)
    requires
        accounted_by(h, cfg, y),
        one_clock(h),
        crate::tp_ids::params_plain(cfg),
        acts_left(h, cfg, y.whole()),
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
    assert forall|j: int| 0 <= j < y.whole().len() implies life_ok(h, cfg, #[trigger] y.whole()[j]) by {
        lemma_life_had(h, cfg, y, j);
        assert forall|n: int| 0 <= n < y.whole()[j].acts.len() implies act_fine(h, cfg, y.whole()[j], n) || #[trigger] act_left(h, cfg, y.whole()[j], n) by {
            reveal(acts_left);
        }
        lemma_life_ok(h, cfg, y.whole()[j]);
    }
}

} // verus!
