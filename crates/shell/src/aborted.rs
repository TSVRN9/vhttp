//! Why each RESET_STREAM and STOP_SENDING of a life was sent (RFC 9000 §3.5, RFC 9114 §4.1, §4.1.1; `master::frame_ok`), said of its acts:
//! the client's own frame, what HTTP/3 has read of the request, or a GOAWAY that turned the request away. quic has the reason by what
//! HTTP/3 has read, at the state right after the datagram (`quictls::hearing`); the acts before the datagram say what that was.
//! A request is cancelled only if its response was refused, for a limit the client's SETTINGS set (`refused_late`). Proof only. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closed_h3::lemma_read_same;
use crate::exact::*;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::h3_run::{bare, *};
use crate::h3_told::is_said;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::owed::{calm_on, known, lemma_calm_bytes, lemma_slot_known};
use crate::parted::*;
use crate::recovered::chain_of;
use crate::stand::*;
use crate::strip::*;
use crate::theorem::*;
use crate::why_run::{all_led, led_ok};
use crate::wrote::*;
use h3::api::h3_ctrl_ok;
use h3::api_spec::h3_refused::*;
use h3::codes::*;
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
use h3::conn::spec_requests::no_internal;
use h3::request::{rfc_request_stream, ReqError};
use h3::uni::rfc_uni_stream;
use quic::datagram::*;
use quic::frame::SpecFrame;
use quic::h3s_resets::carries;
use quic::h3s_rxall::h3s_read;
use quic::h3s_whyread::*;
use h3::api_spec::h3_refused::tight;
use quic::h3s_whyrun::bytes_why;
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
use quic::route::ConnId;
use quic::streams::{chunks_in, frame_set, rst_in};
use quictls::api_spec::qs_taken::got_frames;
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::hearing::*;
use quictls::qsg::recs::last_dgram;

verus! {

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// What HTTP/3 read of request `id`, or a GOAWAY, is why it is aborted with `code`.
#[verifier::opaque]  // else every lemma that names it reaches QPACK's tables
pub open spec fn read_reason(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64, code: u64) -> bool {
    read_ids(a).contains(id) && (rfc_h3_abort(h3_seen(h, l, a), id, h3_read(a, id).1, code) || code == H3_REQUEST_REJECTED && turns_away(h, l, a, id))
}

/// Of the reasons to stop reading request `id` with `code`, one to give up its answer too: its stream error; or, for H3_REQUEST_REJECTED,
/// a GOAWAY, or a limit of the client's SETTINGS that the answer of h3's own does not fit (`master::cuts_answer`, but for the reply, which
/// `master::resets_unreplied` has).
#[verifier::opaque]
pub open spec fn answer_given_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, code: u64) -> bool {
    ||| rfc_request_stream(h3_seen(h, l, a).req[id], h3_read(a, id).1).1 == Some(ReqError::Stream(code))
    ||| code == H3_REQUEST_REJECTED && (turns_away(h, l, a, id) || over_their_limit(h, cfg, l, a, id))
}

/// The application was given the request, and its response was refused: the client's SETTINGS allow no header section as large.
pub open spec fn refused_late(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, code: u64) -> bool {
    code == H3_REQUEST_CANCELLED && over_there(h, cfg, l, a, id)
}

#[verifier::opaque]
pub open spec fn over_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    !was_replied(a, id) && over_their_limit(h, cfg, l, a, id)
}

/// The connection cancelled request `id` for a response that was refused.
pub open spec fn cancelled_for(q: SpecQuicServer, id: u64) -> bool {
    q.h3s.refused.contains_key(id) && quic::h3_server_api::refusal_ok(q.h3s.h3.v_peer_max_field_section(), q.h3s.refused[id])
}

/// What the acts `a` say that HTTP/3 read, turned away and cancelled is what the connection `q` did.
#[verifier::opaque]
spec fn tells(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer) -> bool {
    &&& forall|id: u64| id % 2 == 0 ==> #[trigger] h3_read(a, id) == h3s_read(q.h3s, id)
    &&& forall|y: u64| q.h3s.h3.v_goaways().len() > 0 && q.h3s.h3.v_goaways().last() <= y ==> #[trigger] turns_away(h, l, a, y)
    &&& forall|x: u64| #[trigger] cancelled_for(q, x) ==> over_there(h, cfg, l, a, x)
    &&& no_room(q) ==> forall|x: u64| (#[trigger] owed_reply(h, cfg, a, x)) is Some ==> over_their_limit(h, cfg, l, a, x)
}

/// The client's limit, as `q` holds it, has room for no answer.
pub open spec fn no_room(q: SpecQuicServer) -> bool {
    tight(q.h3s.h3.v_peer_max_field_section())
}

/// Frame `f`, sent after the acts `a`.
pub open spec fn abort_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, f: SpecFrame) -> bool {
    let g = frames_in(h, a);
    match f {
        SpecFrame::ResetStream { stream_id: id, error_code: code, .. } => {
            ||| id % 4 == 0 && crate::master::echoes_stop(g, id, code)
            ||| id % 4 == 0 && read_reason(h, l, a, id, code) && answer_given_up(h, cfg, l, a, id, code)
            ||| id % 4 == 0 && reset_by(g, id) && (code == H3_REQUEST_INCOMPLETE || code == H3_REQUEST_CANCELLED)
            ||| id % 4 == 0 && refused_late(h, cfg, l, a, id, code)
        },
        SpecFrame::StopSending { stream_id: id, error_code: code } => id % 4 == 0 && h3_read(a, id).0 > 0 && (read_reason(h, l, a, id, code)
            || refused_late(h, cfg, l, a, id, code)),
        _ => true,
    }
}

/// The client asks to stop no stream but a request's (`quictls::hearing::stops_asked`).
pub open spec fn asked_requests(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> ((#[trigger] fs[i]) matches SpecFrame::StopSending { stream_id, .. } ==> stream_id % 4 == 0)
}

pub open spec fn dgram_aborts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> abort_let(h, cfg, l, a, #[trigger] ps[j].frames[i])
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn aborts_let(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_aborts(h, cfg, l, l.acts.take(n), ps))
}

// =====================================================================================================================
// The acts say what the connection's frames do
// =====================================================================================================================

proof fn lemma_told_once(g: Seq<Fr>, f: SpecFrame)
    requires
        frame_set(bare(g)).contains(f),
    ensures
        times_in(g, f) > 0,
    decreases g.len(),
{
    let b = bare(g);
    let i = choose|i: int| 0 <= i < b.len() && b[i] == f;
    assert(g[i].f == b[i]);
    if i < g.len() - 1 {
        let g2 = g.drop_last();
        assert(bare(g2)[i] == g2[i].f);
        lemma_told_once(g2, f);
    }
}

proof fn lemma_reset_told(g: Seq<Fr>, id: u64)
    requires
        rst_in(bare(g), id),
    ensures
        reset_by(g, id),
{
    let b = bare(g);
    let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
    assert(g[i].f == b[i]);
}

/// The bytes HTTP/3 read.
proof fn lemma_bytes_read(h: Seq<Ev>, a: Seq<Act>, id: u64)
    requires
        h3_read(a, id).0 <= rfc_contiguous(rfc_received(chunks_in(bare(frames_in(h, a)), id))),
    ensures
        read_bytes(h, a, id) == rfc_prefix(rfc_received(chunks_in(bare(frames_in(h, a)), id)), h3_read(a, id).0),
{
    lemma_bare_chunks(frames_in(h, a), id);
    let m = rfc_received(chunks_in(bare(frames_in(h, a)), id));
    let n = h3_read(a, id).0;
    assert(bytes_in(frames_in(h, a), id) == rfc_prefix(m, rfc_contiguous(m)));
    assert(rfc_prefix(m, rfc_contiguous(m)).take(n as int) =~= rfc_prefix(m, n));
}

/// `read_why`, by the acts.
#[verifier::spinoff_prover]
proof fn lemma_read_reason(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, id: u64, code: u64)
    requires
        read_why(q.h3s, bare(frames_in(h, a)), id, code),
        cancel_why(q.h3s, id, code),
        tells(h, cfg, l, a, q),
    ensures
        read_reason(h, l, a, id, code) || refused_late(h, cfg, l, a, id, code),
        gives_up(q.h3s, id, code) ==> read_reason(h, l, a, id, code) && answer_given_up(h, cfg, l, a, id, code) || refused_late(h, cfg, l, a, id, code),
        id % 4 == 0 && h3_read(a, id) == h3s_read(q.h3s, id),
{
    hide(rfc_request_stream);
    hide(rfc_contiguous);
    assert(id % 4 == 0 && id % 2 == 0);
    assert(h3_read(a, id) == h3s_read(q.h3s, id) && (cancelled_for(q, id) ==> over_there(h, cfg, l, a, id))
        && (q.h3s.h3.v_goaways().len() > 0 && q.h3s.h3.v_goaways().last() <= id ==> turns_away(h, l, a, id))
        && (no_room(q) && owed_reply(h, cfg, a, id) is Some ==> over_their_limit(h, cfg, l, a, id))) by {
        reveal(tells);
    }
    let fs = bare(frames_in(h, a));
    reveal(read_reason);
    let (n, fin) = h3_read(a, id);
    lemma_bytes_read(h, a, id);
    lemma_read_id(a, id);
    let b = read_bytes(h, a, id);
    let (t, gs) = (h3_seen(h, l, a), q.h3s.h3.v_goaways());
    assert(t.req.contains_key(id) && t.req[id] == b);
    let z = RfcH3Trace { req: Map::empty().insert(id, b), uni: Map::empty(), goaways: gs };
    assert(z.req[id] == b);
    if rfc_h3_abort(z, id, fin, code) && !rfc_h3_abort(t, id, fin, code) {
        assert(code == H3_REQUEST_REJECTED && gs.len() > 0 && id >= gs.last());
        assert(turns_away(h, l, a, id));
    }
    if gives_up(q.h3s, id, code) && rfc_h3_abort(z, id, fin, code) {
        lemma_given_up(h, cfg, l, a, id, code, no_room(q), gs);
    }
}

/// `answer_given_up`, from what quic has of a reset.
#[verifier::spinoff_prover]
proof fn lemma_given_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, code: u64, full: bool, gs: Seq<u64>)
    requires
        id % 4 == 0,
        read_ids(a).contains(id),
        h3_seen(h, l, a).req[id] == read_bytes(h, a, id),
        rfc_h3_abort(RfcH3Trace { req: Map::empty().insert(id, read_bytes(h, a, id)), uni: Map::empty(), goaways: gs }, id, h3_read(a, id).1, code),
        code != H3_NO_ERROR,
        code == H3_REQUEST_REJECTED ==> full || gs.len() > 0 && id >= gs.last(),
        gs.len() > 0 && gs.last() <= id ==> turns_away(h, l, a, id),
        full && owed_reply(h, cfg, a, id) is Some ==> over_their_limit(h, cfg, l, a, id),
    ensures
        answer_given_up(h, cfg, l, a, id, code),
{
    hide(rfc_request_stream);
    hide(over_their_limit);
    reveal(answer_given_up);
    let b = read_bytes(h, a, id);
    let fin = h3_read(a, id).1;
    if rfc_request_stream(b, fin).1 != Some(ReqError::Stream(code)) && !(gs.len() > 0 && id >= gs.last()) {
        assert(code == H3_REQUEST_REJECTED && full);
        h3::api_spec::h3_own::lemma_answered_status(b, fin);
        crate::theorem::lemma_reply_cases(cfg, b);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_let_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, f: SpecFrame)
    requires
        asked_requests(bare(frames_in(h, a))),
        heard_reason(q.h3s, bare(frames_in(h, a)), f),
        tells(h, cfg, l, a, q),
    ensures
        abort_let(h, cfg, l, a, f),
{
    let g = frames_in(h, a);
    match f {
        SpecFrame::ResetStream { stream_id: id, error_code: code, .. } => {
            if quic::streams::stop_echoed(frame_set(bare(g)), id, code) {
                let e = choose|e: u64| #[trigger] frame_set(bare(g)).contains(SpecFrame::StopSending { stream_id: id, error_code: e }) && code
                    == quic::send_stream::echo_code(e);
                lemma_stop_asked(g, id, e);
            } else if id % 4 == 0 && rst_in(bare(g), id) && (code == H3_REQUEST_INCOMPLETE || code == H3_REQUEST_CANCELLED) {
                lemma_reset_told(g, id);
            } else {
                lemma_read_reason(h, cfg, l, a, q, id, code);
            }
        },
        SpecFrame::StopSending { stream_id: id, error_code: code } => {
            lemma_read_reason(h, cfg, l, a, q, id, code);
        },
        _ => {},
    }
}

/// The client asked us to stop, and asks it of a request's stream alone.
#[verifier::spinoff_prover]
proof fn lemma_stop_asked(g: Seq<Fr>, id: u64, code: u64)
    requires
        asked_requests(bare(g)),
        frame_set(bare(g)).contains(SpecFrame::StopSending { stream_id: id, error_code: code }),
    ensures
        id % 4 == 0,
        times_in(g, SpecFrame::StopSending { stream_id: id, error_code: code }) > 0,
{
    let s = SpecFrame::StopSending { stream_id: id, error_code: code };
    lemma_told_once(g, s);
    let i = choose|i: int| 0 <= i < bare(g).len() && bare(g)[i] == s;
    assert(bare(g)[i] is StopSending);
}

// =====================================================================================================================
// The GOAWAYs
// =====================================================================================================================

/// The GOAWAYs `gs` a connection had at a view are in the life's control stream in the end, so one at or below `y` keeps `y` out.
#[verifier::spinoff_prover]
proof fn lemma_kept_out(s: SpecServer, c: ConnId, l: Life, h: Seq<Ev>, y: u64)
    requires
        slots_held(s),
        slots_answered(s),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.h3.v_goaways().len() > 0,
        s.slots[c].q.h3s.h3.v_goaways().last() <= y,
        out_of(s.slots[c].q).contains_key(3) ==> l.out.contains_key(3) && out_of(s.slots[c].q)[3].is_prefix_of(l.out[3]),
        parted(h, l),
    ensures
        kept_out_by(l, y),
{
    hide(goaway_frames);
    let q = s.slots[c].q;
    let v = q.h3s;
    let g = v.h3.v_goaways();
    reveal(conn_replied);
    reveal(quic::api_spec::h3s_ensures::h3s_own_at);
    lemma_out_of(q);
    lemma_ctrl_varints(v.h3);
    reveal(h3_ctrl_ok);
    assert(v.v_emitted(3) == (v.emitted)(3));
    assert(conn_replied(s.cfg, v));
    assert((v.emitted)(3) == v.h3.v_ctrl_bytes());
    assert(v.h3.v_ctrl_bytes().len() > 0);
    assert(out_of(q).contains_key(3));
    assert(out_of(q)[3] == ctrl_preamble() + goaway_frames(g));
    reveal(parted);
    let gs = choose|gs: Seq<u64>| #[trigger] past_these(h, l, gs);
    let p = ctrl_preamble();
    let (x, z) = (out_of(q)[3], l.out[3]);
    assert(x.skip(p.len() as int) =~= goaway_frames(g));
    assert(z.skip(p.len() as int) =~= goaway_frames(gs));
    assert(goaway_frames(g) =~= goaway_frames(gs).take(goaway_frames(g).len() as int));
    lemma_first_goaways(g, gs);
    assert(gs[g.len() - 1] == g.last());
}

/// What the acts `b` say more than `a` changes nothing of what was read, nor does the history.
#[verifier::spinoff_prover]
proof fn lemma_over_later(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        over_there(h, cfg, l, a, id),
        unsaid(a, b),
        calm_on(a, b),
    ensures
        over_there(h2, cfg, m, b, id),
{
    lemma_unsaid_read(a, b, id);
    reveal(over_there);
    lemma_limit_later(h, h2, cfg, l, m, a, b, id);
}

#[verifier::spinoff_prover]
proof fn lemma_limit_later(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        over_their_limit(h, cfg, l, a, id),
        unsaid(a, b),
        calm_on(a, b),
    ensures
        over_their_limit(h2, cfg, m, b, id),
{
    lemma_unsaid_ids(a, b);
    assert forall|x: u64| #[trigger] read_bytes(h2, b, x) == read_bytes(h, a, x) by {
        lemma_calm_bytes(h, h2, a, b, x);
    }
    lemma_over_same(h, h2, cfg, l, m, a, b, id);
}

/// The limit of view `k`, after the acts `a` of its life and more.
#[verifier::spinoff_prover]
proof fn lemma_full(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        a == led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts,
        unsaid(a, b),
        calm_on(a, b),
    ensures
        no_room(run[k].slots[c].q) ==> forall|x: u64| (#[trigger] owed_reply(h, cfg, b, x)) is Some ==> over_their_limit(h, cfg, m, b, x),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    lemma_slot_known(h, cfg, run, units, k, c);
    crate::used::lemma_cfg_at(h, cfg, run, units, k);
    let (g, l, q) = (run[k].hist, w.ls[w.who[c]], run[k].slots[c].q);
    if no_room(q) {
        assert forall|x: u64| (#[trigger] owed_reply(h, cfg, b, x)) is Some implies over_their_limit(h, cfg, m, b, x) by {
            lemma_calm_bytes(g, h, a, b, x);
            assert(owed_reply(g, cfg, l.acts, x) == owed_reply(h, cfg, b, x));
            crate::not_cut::lemma_tight_over(g, cfg, l, q, x);
            lemma_limit_later(g, h, cfg, l, m, l.acts, b, x);
        }
    }
}

proof fn lemma_unsaid_ids(a: Seq<Act>, b: Seq<Act>)
    requires
        unsaid(a, b),
    ensures
        read_ids(b) == read_ids(a),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
            assert(b[i] == a[i]);
        }
        assert forall|i: int| a.len() <= i < c.len() implies !is_said(#[trigger] c[i]) by {
            assert(b[i] == c[i]);
        }
        lemma_unsaid_ids(a, c);
        assert(!is_said(b[b.len() - 1]));
    }
}

/// The limit is in the bytes read alone.
#[verifier::spinoff_prover]
proof fn lemma_over_same(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        over_their_limit(h, cfg, l, a, id),
        read_ids(a) == read_ids(b),
        forall|x: u64| #[trigger] read_bytes(h2, b, x) == read_bytes(h, a, x),
    ensures
        over_their_limit(h2, cfg, m, b, id),
{
    hide(rfc_uni_stream);
    let (s, t) = (h3_seen(h, l, a), h3_seen(h2, m, b));
    assert(s.uni =~= t.uni) by {
        assert forall|x: u64| s.uni.contains_key(x) implies s.uni[x] == #[trigger] t.uni[x] by {
            assert(read_bytes(h2, b, x) == read_bytes(h, a, x));
        }
    }
    assert(read_bytes(h2, b, id) == read_bytes(h, a, id));
    assert forall|y: u64| #[trigger] rfc_seen(s, y) == rfc_seen(t, y) by {}
}

/// The sends of a transmit take nothing in.
#[verifier::spinoff_prover]
proof fn lemma_chain_calm(old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>, b: Seq<Act>, i: int)
    requires
        0 <= i <= chain_acts(old, c, now, new).len(),
        b == a + chain_acts(old, c, now, new).take(i),
    ensures
        unsaid(a, b),
        calm_on(a, b),
{
    assert(b.take(a.len() as int) =~= a);
    assert forall|m: int| a.len() <= m < b.len() implies !is_said(#[trigger] b[m]) && !(b[m] is Opened) && !(b[m] is Read) by {
        assert(b[m] == chain_acts(old, c, now, new)[m - a.len()]);
        reveal(chain_acts);
    }
}

/// The datagram of act `n`.
#[verifier::spinoff_prover]
proof fn lemma_abort_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
        parted(h, ls[j]),
    ensures
        dgram_aborts(h, cfg, ls[j], ls[j].acts.take(n), ls[j].acts[n]->Sent_ps),
{
    hide(server_ok_run);
    let l = ls[j];
    let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
    let (s, o, q, p) = lemma_stood_at(h, cfg, run, units, ls, j, n, k, i);
    reveal(sent_in);
    let (old, new) = (run[k], run[k + 1]);
    let (c, now, w) = (units[k]->Transmit_slot, units[k]->Transmit_now, led_of(run, units, k).0);
    assert(unit_ok(old, units[k], new)) by {
        lemma_led_step(h, cfg, run, units, k);
    }
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, 0));
    assert(transmit_step(chain[0], now, chain[1], Some(paths[0]), ev_data(new.hist[old.hist.len() as int])));
    lemma_begins(h, cfg, run, units, k, c, now, chain[1], paths[0], ev_data(new.hist[old.hist.len() as int]));
    lemma_chain_hearing(old, c, now, new, chain, paths, i + 1);
    let (a, ps) = (l.acts.take(n), l.acts[n]->Sent_ps);
    assert(!quic::conn::only_close(last_dgram(q)) ==> q.h3s.conn.v_phase_spec() is Open) by {
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i));
        lemma_chain_hearing(old, c, now, new, chain, paths, i);
        lemma_hearing_transmit(chain[i], now, chain[i + 1], Some(paths[i]), ev_data(new.hist[old.hist.len() + i]));
    }
    assert(last_dgram(q).packets == ps && slot_told(h, cfg, Life { acts: a, ..l }, o)) by {
        reveal(stood);
    }
    if q.h3s.conn.v_phase_spec() is Open {
        lemma_told_frames(h, cfg.chains, Life { acts: a, ..l }, o.log);
        lemma_chain_hearing(old, c, now, new, chain, paths, i);
        assert(got_frames(q.log, 0) == bare(frames_in(h, a)));
        lemma_tells_at(h, cfg, run, units, ls, j, k, chain, paths, i, a);
        lemma_heard(q);
        assert(asked_requests(bare(frames_in(h, a)))) by {
            reveal(quictls::hearing::stops_asked);
        }
        lemma_dgram_heard(h, cfg, l, a, q, ps);
    } else {
        assert(quic::conn::only_close(last_dgram(q)));
        assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() implies abort_let(h, cfg, l, a, #[trigger] ps[x].frames[y]) by {
            assert(last_dgram(q).packets[x].frames[y] is ConnectionClose);
        }
    }
}

/// What HTTP/3 of it read, by those acts.
#[verifier::spinoff_prover]
proof fn lemma_tells_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int, b: Seq<Act>, id: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit,
        ({
            let (c, now, w) = (units[k]->Transmit_slot, units[k]->Transmit_now, led_of(run, units, k).0);
            &&& run[k].slots.contains_key(c)
            &&& hearing(run[k].slots[c].q)
            &&& sends_chain(run[k], c, now, run[k + 1], chain, paths)
            &&& 0 <= i < run[k + 1].hist.len() - run[k].hist.len()
            &&& unsaid(w.ls[w.who[c]].acts, b)
        }),
        chain[i + 1].h3s.conn.v_phase_spec() is Open,
        id % 2 == 0,
    ensures
        h3_read(b, id) == h3s_read(chain[i + 1].h3s, id),
{
    hide(server_ok_run);
    let (old, new, c, now) = (run[k], run[k + 1], units[k]->Transmit_slot, units[k]->Transmit_now);
    let a = led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts;
    lemma_chain_hearing(old, c, now, new, chain, paths, i + 1);
    lemma_held_at(h, cfg, run, units, k);
    lemma_unsaid_read(a, b, id);
    assert(says_of(a, old.slots[c].q, id)) by {
        lemma_slot_known(h, cfg, run, units, k, c);
        assert(h3_at(a, old.slots[c].q)) by { reveal(known) }
        reveal(h3_at);
    }
    lemma_chain_read(old, c, now, new, chain, paths, i + 1, id);
}

/// HTTP/3 of it stood still.
#[verifier::spinoff_prover]
proof fn lemma_tells_same(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        hearing(old.slots[c].q),
        0 <= i < new.hist.len() - old.hist.len(),
    ensures
        chain[i + 1].h3s.h3 == old.slots[c].q.h3s.h3,
        chain[i + 1].h3s.refused == old.slots[c].q.h3s.refused,
        chain[i + 1].h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    lemma_chain_hearing(old, c, now, new, chain, paths, i + 1);
}

/// The connection after send `i` of unit `k`, a transmit, and the acts `a` before that send.
#[verifier::spinoff_prover]
proof fn lemma_tells_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, k: int, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        parted(h, ls[j]),
        0 <= k < units.len(),
        units[k] is Transmit,
        ({
            let (c, now, w) = (units[k]->Transmit_slot, units[k]->Transmit_now, led_of(run, units, k).0);
            &&& run[k].slots.contains_key(c)
            &&& w.who.contains_key(c) && w.who[c] == j && j < w.ls.len()
            &&& hearing(run[k].slots[c].q)
            &&& sends_chain(run[k], c, now, run[k + 1], chain, paths)
            &&& 0 <= i < run[k + 1].hist.len() - run[k].hist.len()
            &&& i <= chain_acts(run[k], c, now, run[k + 1]).len()
            &&& a == w.ls[j].acts + chain_acts(run[k], c, now, run[k + 1]).take(i)
        }),
        chain[i + 1].h3s.conn.v_phase_spec() is Open,
    ensures
        tells(h, cfg, ls[j], a, chain[i + 1]),
{
    hide(server_ok_run);
    let (old, new, c, now) = (run[k], run[k + 1], units[k]->Transmit_slot, units[k]->Transmit_now);
    let (a0, l) = (led_of(run, units, k).0.ls[j].acts, ls[j]);
    lemma_tells_same(old, c, now, new, chain, paths, i);
    lemma_chain_calm(old, c, now, new, a0, a, i);
    assert forall|id: u64| id % 2 == 0 implies #[trigger] h3_read(a, id) == h3s_read(chain[i + 1].h3s, id) by {
        lemma_tells_read(h, cfg, run, units, k, chain, paths, i, a, id);
    }
    lemma_away(h, cfg, run, units, ls, k, c, i, a);
    lemma_cancels(h, cfg, run, units, k, c, l, a0, a);
    lemma_full(h, cfg, run, units, k, c, l, a0, a);
    lemma_tells_made(h, cfg, l, a, old.slots[c].q, chain[i + 1]);
}

#[verifier::spinoff_prover]
proof fn lemma_tells_made(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecQuicServer, q: SpecQuicServer)
    requires
        q.h3s.h3 == p.h3s.h3,
        q.h3s.refused == p.h3s.refused,
        forall|id: u64| id % 2 == 0 ==> #[trigger] h3_read(a, id) == h3s_read(q.h3s, id),
        forall|y: u64| p.h3s.h3.v_goaways().len() > 0 && p.h3s.h3.v_goaways().last() <= y ==> #[trigger] turns_away(h, l, a, y),
        forall|x: u64| #[trigger] cancelled_for(p, x) ==> over_there(h, cfg, l, a, x),
        no_room(p) ==> forall|x: u64| (#[trigger] owed_reply(h, cfg, a, x)) is Some ==> over_their_limit(h, cfg, l, a, x),
    ensures
        tells(h, cfg, l, a, q),
{
    reveal(tells);
    assert forall|x: u64| #[trigger] cancelled_for(q, x) implies over_there(h, cfg, l, a, x) by {
        assert(cancelled_for(p, x));
    }
}

/// The requests cancelled at view `k`, after the acts `a` of its life and more.
#[verifier::spinoff_prover]
proof fn lemma_cancels(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        a == led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts,
        unsaid(a, b),
        calm_on(a, b),
    ensures
        forall|x: u64| #[trigger] cancelled_for(run[k].slots[c].q, x) ==> over_there(h, cfg, m, b, x),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    lemma_slot_known(h, cfg, run, units, k, c);
    crate::used::lemma_cfg_at(h, cfg, run, units, k);
    let (g, l, q) = (run[k].hist, w.ls[w.who[c]], run[k].slots[c].q);
    assert forall|x: u64| #[trigger] cancelled_for(q, x) implies over_there(h, cfg, m, b, x) by {
        lemma_over_then(g, h, cfg, l, q, m, b, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_over_then(g: Seq<Ev>, h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, m: Life, b: Seq<Act>, id: u64)
    requires
        known(g, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        cancelled_for(q, id),
        unsaid(l.acts, b),
        calm_on(l.acts, b),
    ensures
        over_there(h, cfg, m, b, id),
{
    crate::not_cut::lemma_refused_over(g, cfg, l, q, id);
    assert(over_there(g, cfg, l, l.acts, id)) by { reveal(over_there) }
    lemma_over_later(g, h, cfg, l, m, l.acts, b, id);
}

/// The frames of the last datagram of `q`.
proof fn lemma_dgram_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, ps: Seq<SpecOutPacket>)
    requires
        asked_requests(bare(frames_in(h, a))),
        resets_heard(q.h3s, bare(frames_in(h, a))),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_out_log().len() > 0,
        last_dgram(q).packets == ps,
        tells(h, cfg, l, a, q),
    ensures
        dgram_aborts(h, cfg, l, a, ps),
{
    let m = q.h3s.conn.v_out_log().len() - 1;
    assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() implies abort_let(h, cfg, l, a, #[trigger] ps[x].frames[y]) by {
        let f = ps[x].frames[y];
        assert(last_dgram(q).packets[x].frames[y] == f);
        assert(carries(q.h3s.conn.v_out_log()[m], f));
        reveal(resets_heard);
        lemma_let_of(h, cfg, l, a, q, f);
    }
}

proof fn lemma_timed(q: SpecQuicServer, now: u64, q2: SpecQuicServer, p: quic::datagram::PathId, out: Seq<u8>)
    requires
        transmit_step(q, now, q2, Some(p), out),
    ensures
        quictls::api_spec::qs_gone::timer_told(q),
{
    reveal(transmit_step);
}

/// HTTP/3 reads nothing in a transmit.
#[verifier::spinoff_prover]
proof fn lemma_chain_read(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<quic::datagram::PathId>, i: int, id: u64)
    requires
        sends_chain(old, c, now, new, chain, paths),
        slots_held(old),
        old.slots.contains_key(c),
        0 < i <= new.hist.len() - old.hist.len(),
        quic::h3_server_api::h3s_held_ok(chain[i].h3s),
        chain[i].h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        h3s_read(chain[i].h3s, id) == h3s_read(old.slots[c].q.h3s, id),
{
    crate::reads::lemma_chain_took(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, new.hist.len() - old.hist.len(), i);
    quic::h3s_rxrun::lemma_read_same(old.slots[c].q.h3s, chain[i].h3s, id);
}

/// What the log and TLS's record of a connection say of it.
#[verifier::spinoff_prover]
proof fn lemma_logged(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        known(h, cfg, l, q),
    ensures
        quictls::api_spec::qs_acts::acts_ok(q.tls.cfg, q.tls.tp, q.log),
        quictls::api_spec::qs_tls::ran_ok(q.log, q.tls),
        quictls::api_spec::qs_taken::streams_took_log(q.h3s.conn, q.log),
{
    reveal(known);
    reveal(told_by);
}

/// At view `k`, before a transmit.
/// What is known of the connection `c` at view `k`.
#[verifier::spinoff_prover]
proof fn lemma_known_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
    ensures
        led_of(run, units, k).0.who.contains_key(c),
        known(run[k].hist, run[k].cfg, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], run[k].slots[c].q),
{
    hide(server_ok_run);
    lemma_slot_known(h, cfg, run, units, k, c);
}

/// HTTP/3 of each connection has what its streams made.
#[verifier::spinoff_prover]
proof fn lemma_pumped_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
    ensures
        crate::used::all_pumped(run[k]),
{
    hide(server_ok_run);
    crate::used::lemma_all_pumped(h, cfg, run, units, k);
}

/// No frame broke a MUST.
#[verifier::spinoff_prover]
proof fn lemma_led_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
    ensures
        all_led(run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    hide(led_of);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
}

proof fn lemma_held_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        slots_held(run[k]),
{
    hide(server_ok_run);
    crate::resting::lemma_run_len(h, cfg, run, units);
    lemma_view(h, cfg, run, units, k);
}

#[verifier::spinoff_prover]
pub proof fn lemma_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64, q2: SpecQuicServer, p: quic::datagram::PathId, out: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        transmit_step(run[k].slots[c].q, now, q2, Some(p), out),
    ensures
        hearing(run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open ==> quictls::hearing::stops_asked(run[k].slots[c].q.log),
{
    hide(server_ok_run);
    hide(led_of);
    lemma_held_at(h, cfg, run, units, k);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_known_at(h, cfg, run, units, k, c);
    lemma_pumped_at(h, cfg, run, units, k, c);
    lemma_led_at(h, cfg, run, units, k, c);
    lemma_slot_hearing(s, w, c, now, q2, p, out);
}

#[verifier::spinoff_prover]
proof fn lemma_slot_hearing(s: SpecServer, w: World, c: ConnId, now: u64, q2: SpecQuicServer, p: quic::datagram::PathId, out: Seq<u8>)
    requires
        w.who.contains_key(c),
        s.slots.contains_key(c),
        known(s.hist, s.cfg, w.ls[w.who[c]], s.slots[c].q),
        crate::used::all_pumped(s),
        all_led(s, w),
        transmit_step(s.slots[c].q, now, q2, Some(p), out),
        slots_held(s),
    ensures
        hearing(s.slots[c].q),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> quictls::hearing::stops_asked(s.slots[c].q.log),
{
    hide(quictls::rested::pumped);
    let q = s.slots[c].q;
    lemma_logged(s.hist, s.cfg, w.ls[w.who[c]], q);
    assert(led_ok(w.ls[w.who[c]], q)) by {
        reveal(all_led);
    }
    assert(quictls::rested::pumped(q.h3s)) by {
        reveal(crate::used::all_pumped);
    }
    lemma_timed(q, now, q2, p, out);
    lemma_hearing(q);
    if q.h3s.conn.v_phase_spec() is Open {
        quictls::hearing::lemma_stops_asked(q);
    }
}

/// Along the sends of a transmit.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_hearing(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<quic::datagram::PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        hearing(old.slots[c].q),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        hearing(chain[i]),
        i > 0 ==> quic::h3_server_api::h3s_held_ok(chain[i].h3s),
        i > 0 ==> chain[i].h3s.conn.v_out_log().len() > 0,
        chain[i].log == old.slots[c].q.log,
        chain[i].h3s.h3 == old.slots[c].q.h3s.h3,
        chain[i].h3s.refused == old.slots[c].q.h3s.refused,
        chain[i].h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.v_phase_spec() is Open,
    decreases i,
{
    if i > 0 {
        lemma_chain_hearing(old, c, now, new, chain, paths, i - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
        let out = ev_data(new.hist[old.hist.len() + i - 1]);
        lemma_hearing_transmit(chain[i - 1], now, chain[i], Some(paths[i - 1]), out);
        quictls::qsg::sends::lemma_sent_transmit(chain[i - 1], now, chain[i], Some(paths[i - 1]), out);
    }
}

/// Every request a GOAWAY of view `k` excludes was turned away.
#[verifier::spinoff_prover]
proof fn lemma_away(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, i: int, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Transmit && units[k]->Transmit_slot == c,
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
        0 <= i <= chain_acts(run[k], c, units[k]->Transmit_now, run[k + 1]).len(),
        a == led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts + chain_acts(run[k], c, units[k]->Transmit_now, run[k + 1]).take(i),
        parted(h, ls[led_of(run, units, k).0.who[c]]),
    ensures
        forall|y: u64| run[k].slots[c].q.h3s.h3.v_goaways().len() > 0 && run[k].slots[c].q.h3s.h3.v_goaways().last() <= y ==> #[trigger] turns_away(
            h, ls[led_of(run, units, k).0.who[c]], a, y),
{
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (g, xs) = (run[k].slots[c].q.h3s.h3.v_goaways(), chain_acts(run[k], c, units[k]->Transmit_now, run[k + 1]));
    assert forall|y: u64| g.len() > 0 && g.last() <= y implies #[trigger] turns_away(h, ls[j], a, y) by {
        crate::goaway_sent::lemma_stopped_at(h, cfg, run, units, ls, k, c);
        assert forall|x: int| 0 <= x < xs.take(i).len() implies !((#[trigger] xs.take(i)[x]) is Tick) by {
            reveal(chain_acts);
        }
        crate::lives::lemma_last_tick_more(w.ls[j].acts, xs.take(i));
        lemma_view(h, cfg, run, units, k);
        lemma_slot_known(h, cfg, run, units, k, c);
        assert(w.ls[j].out == out_of(run[k].slots[c].q)) by {
            reveal(known);
        }
        lemma_grown(h, cfg, run, units, ls, k, j);
        lemma_kept_out(run[k], c, ls[j], h, y);
        reveal(turns_away);
    }
}

/// Of the lives of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_aborts_let(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
    ensures
        aborts_let(h, cfg, ls[j]),
{
    hide(server_ok_run);
    reveal(aborts_let);
    let l = ls[j];
    lemma_life_parted(h, cfg, run, units, ls, j);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_aborts(h, cfg, l, l.acts.take(n), ps)) by {
        if l.acts[n] is Sent {
            lemma_abort_at(h, cfg, run, units, ls, j, n);
        }
    }
}

// =====================================================================================================================
// The same life with loss recovery's acts
// =====================================================================================================================

proof fn lemma_blind_ids(a: Seq<Act>)
    ensures
        read_ids(strip(a)) == read_ids(a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_blind_ids(a.drop_last());
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

/// What HTTP/3 has read, and so what it judges, is the same.
#[verifier::spinoff_prover]
proof fn lemma_blind_seen(h: Seq<Ev>, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        same_life(l, m),
        strip(a) == strip(b),
        frames_in(h, a) == frames_in(h, b),
        frames_out(h, a) == frames_out(h, b),
    ensures
        read_ids(a) == read_ids(b),
        forall|id: u64| #[trigger] h3_read(a, id) == h3_read(b, id),
        forall|id: u64| #[trigger] read_bytes(h, a, id) == read_bytes(h, b, id),
        h3_seen(h, l, a) == h3_seen(h, m, b),
{
    lemma_blind_ids(a);
    lemma_blind_ids(b);
    assert forall|id: u64| #[trigger] h3_read(a, id) == h3_read(b, id) by {
        crate::blind::lemma_blind_reads(a, id, tls::flight::Level::Initial);
        crate::blind::lemma_blind_reads(b, id, tls::flight::Level::Initial);
    }
    assert forall|id: u64| #[trigger] read_bytes(h, a, id) == read_bytes(h, b, id) by {
        assert(h3_read(a, id) == h3_read(b, id));
    }
    assert(l.out == m.out) by {
        reveal(same_life);
    }
    let (x, y) = (h3_seen(h, l, a), h3_seen(h, m, b));
    assert(x.req =~= y.req);
    assert(x.uni =~= y.uni);
    assert(x.goaways == y.goaways);
}

#[verifier::spinoff_prover]
pub proof fn lemma_aborts_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        aborts_let(h, cfg, l),
    ensures
        aborts_let(h, cfg, m),
{
    reveal(aborts_let);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_aborts(h, cfg, m, m.acts.take(i), ps)) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = crate::blind::lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(dgram_aborts(h, cfg, l, a, ps));
            lemma_blind_seen(h, l, m, a, b);
            assert forall|y: u64| turns_away(h, l, a, y) implies #[trigger] turns_away(h, m, b, y) by {
                reveal(turns_away);
                reveal(same_life);
            }
            assert forall|y: u64| #[trigger] was_replied(b, y) implies was_replied(a, y) by {
                crate::blind::lemma_blind_replied(b, a, y);
            }
            assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() implies abort_let(h, cfg, m, b, #[trigger] ps[x].frames[y]) by {
                lemma_let_same(h, cfg, l, m, a, b, ps[x].frames[y]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_let_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, f: SpecFrame)
    requires
        abort_let(h, cfg, l, a, f),
        frames_in(h, a) == frames_in(h, b),
        read_ids(a) == read_ids(b),
        forall|id: u64| #[trigger] h3_read(a, id) == h3_read(b, id),
        forall|id: u64| #[trigger] read_bytes(h, a, id) == read_bytes(h, b, id),
        h3_seen(h, l, a) == h3_seen(h, m, b),
        forall|y: u64| turns_away(h, l, a, y) ==> #[trigger] turns_away(h, m, b, y),
        forall|y: u64| #[trigger] was_replied(b, y) ==> was_replied(a, y),
    ensures
        abort_let(h, cfg, m, b, f),
{
    hide(rfc_h3_abort);
    hide(over_their_limit);
    hide(rfc_request_stream);
    if let SpecFrame::ResetStream { stream_id: id, .. } | SpecFrame::StopSending { stream_id: id, .. } = f {
        assert(h3_read(a, id) == h3_read(b, id));
        assert(read_bytes(h, a, id) == read_bytes(h, b, id));
        assert(turns_away(h, l, a, id) ==> turns_away(h, m, b, id));
        reveal(read_reason);
        reveal(over_there);
        reveal(answer_given_up);
        if over_their_limit(h, cfg, l, a, id) {
            lemma_over_same(h, h, cfg, l, m, a, b, id);
        }
        assert(h3_seen(h, l, a).req[id] == h3_seen(h, m, b).req[id]);
    }
}

} // verus!
