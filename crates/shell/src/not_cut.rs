//! That a connection which owes a response has not cut its stream off (`lemma_not_cut`): each reason that quic gives for a reset of our
//! sending part (`quic::h3s_cut_off::cut_why`) is one for which the master asks for no response. The client asked us to stop or reset
//! the stream; its bytes are a stream error; no response of the size owed fits its limit (`over_their_limit`); or a GOAWAY excluded the
//! request (`turns_away`, by `away.rs`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::away::*;
use crate::blind_rest::lemma_strip_reads;
use crate::closed_h3::{lemma_stop_last, ticks_rise};
use crate::exact::*;
use crate::h3_run::*;
use crate::handler::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::no_reply_lost::cut_off;
use crate::owed::*;
use crate::soon::lemma_view_known;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::*;
use h3::api_spec::h3_own::*;
use h3::api_spec::h3_refused::{rfc_opened, rfc_seen, tight};
use h3::conn::{empty_response, events_fs, fields_size, fits_peer, resp_fields};
use h3::req_head::rfc_request_head;
use h3::message::{valid_response_f, SpecRequest, SpecResponse};
use h3::uni::{kind_of_bytes, rfc_uni_stream, UniKind};
use quic::frame::SpecFrame;
use quic::h3_server_api::{h3s_held_ok, h3s_resp_over, refusal_ok};
use quic::h3s_cut_off::*;
use quic::route::ConnId;
use quic::streams::rst_in;
use quictls::api_spec::qs_taken::{got_frames, streams_took_log};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::rested::pumped;
use quictls::talked::{all_refused_so, refused_so};

verus! {

// =====================================================================================================================
// The responses of this server
// =====================================================================================================================

/// What the server's own response has: a `:status` line of 42 octets, and one field at most.
pub open spec fn plain_answer(r: SpecResponse) -> bool {
    &&& r.headers.len() <= 1 && r.body.len() <= 36
    &&& 42 <= fields_size(resp_fields(r)) <= 200
}

proof fn lemma_plain(r: SpecResponse)
    requires
        r.headers.len() <= 1 && r.body.len() <= 36,
        r.headers.len() == 1 ==> r.headers[0].0.len() <= 12 && r.headers[0].1.len() <= 10,
    ensures
        plain_answer(r),
{
    let f = resp_fields(r);
    reveal_with_fuel(fields_size, 3);
    if r.headers.len() == 0 {
        assert(f.drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
    } else {
        assert(f.drop_last().drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
        assert(f.last() == r.headers[0]);
        assert(f.drop_last().last() == f[0]);
    }
}

/// Every response a request may be owed is one.
#[verifier::spinoff_prover]
proof fn lemma_reply_plain(cfg: SpecConfig, hd: Seq<u8>)
    ensures
        reply_to(cfg, hd) matches Some(r) ==> plain_answer(r),
{
    lemma_reply_cases(cfg, hd);
    if let Some(s) = rfc_own_status(hd) {
        lemma_plain(empty_response(s));
    } else if let Some(q) = rfc_request_head(hd) {
        lemma_plain(spec_answer(cert_names(cfg), q));
    }
}

/// So a limit under which not even an answer without fields fits allows none of them.
proof fn lemma_tight_all(lim: Option<u64>, r: SpecResponse)
    requires
        tight(lim),
        plain_answer(r),
    ensures
        !fits_peer(lim, fields_size(resp_fields(r))),
{
    let f = resp_fields(empty_response(431));
    reveal_with_fuel(fields_size, 2);
    assert(f.drop_last() =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
}

proof fn lemma_header_ok(q: SpecRequest)
    ensures
        forall|i: int| 0 <= i < static_response(q).headers.len() ==> h3::message::resp_header_ok(#[trigger] static_response(q).headers[i])
            && static_response(q).headers[i].0 != h3::message::lit_content_length(),
{
    let (a, b, c, d) = (CT_NAME@, CT_VALUE@, ALLOW_NAME@, ALLOW_VALUE@);
    assert(h3::message::resp_header_ok((a, b)) && a.len() == 12);
    assert(h3::message::resp_header_ok((c, d)) && c.len() == 5);
}

/// The handler's responses, and the 421, are ones HTTP/3 may send, also to a HEAD request (RFC 9110 §9.3.2).
#[verifier::spinoff_prover]
proof fn lemma_answer_valid(names: Seq<Seq<u8>>, q: SpecRequest)
    ensures
        valid_response_f(spec_answer(names, q), false, true),
        q.method == h3::conn::lit_head_method() ==> valid_response_f(spec_answer(names, q), true, true),
{
    lemma_header_ok(q);
}

/// A response that was refused is the one its request is owed, and was refused for the client's limit.
#[verifier::spinoff_prover]
proof fn lemma_refused_big(cfg: SpecConfig, q: SpecQuicServer, id: u64)
    requires
        conn_replied(cfg, q.h3s),
        q.h3s.refused.contains_key(id),
        refusal_ok(q.h3s.h3.v_peer_max_field_section(), q.h3s.refused[id]),
    ensures
        reply_to(cfg, q.h3s.v_heard(id)) matches Some(r) && !fits_peer(q.h3s.h3.v_peer_max_field_section(), fields_size(resp_fields(r))),
{
    let hd = q.h3s.v_heard(id);
    let f = q.h3s.refused[id];
    assert(refused_so(the_answer(cfg), hd, f)) by {
        reveal(conn_replied);
        reveal(all_refused_so);
    }
    lemma_reply_cases(cfg, hd);
    lemma_reply_plain(cfg, hd);
    lemma_answer_valid(cert_names(cfg), f.req);
    reveal(refusal_ok);
}

// =====================================================================================================================
// One connection and its life
// =====================================================================================================================

/// The life read no second control stream.
#[verifier::spinoff_prover]
proof fn lemma_one_control(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, y: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        forall|z: u64| z % 4 == 2 && z != y ==> !(kind_of_bytes(#[trigger] q.h3s.v_heard(z)) is Control),
    ensures
        !rfc_opened(h3_seen(h, l, l.acts), y, UniKind::Control),
{
    let t = h3_seen(h, l, l.acts);
    if rfc_opened(t, y, UniKind::Control) {
        let z = choose|z: u64| z != y && #[trigger] t.uni.contains_key(z) && kind_of_bytes(t.uni[z]) == UniKind::Control;
        assert(q.h3s.v_heard(z) == read_bytes(h, l.acts, z)) by {
            reveal(known);
            lemma_open_heard(h, cfg, l, q, z);
        }
    }
}

/// The limit HTTP/3 holds the client's requests to is one that the life has read.
#[verifier::spinoff_prover]
proof fn lemma_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        owed_reply(h, cfg, l.acts, id) matches Some(r) && !fits_peer(q.h3s.h3.v_peer_max_field_section(), fields_size(resp_fields(r))),
    ensures
        over_their_limit(h, cfg, l, l.acts, id),
{
    reveal(known);
    assert(h3s_held_ok(q.h3s)) by { reveal(held) }
    let y = lemma_limit_heard(q.h3s);
    let t = h3_seen(h, l, l.acts);
    lemma_open_heard(h, cfg, l, q, y);
    lemma_read_id(l.acts, y);
    assert(read_bytes(h, l.acts, y).len() > 0);
    assert(read_ids(l.acts).contains(y));
    assert(t.uni.contains_key(y) && t.uni[y] == q.h3s.v_heard(y));
    lemma_one_control(h, cfg, l, q, y);
    let s = rfc_seen(t, y);
    assert(!s.control);
    assert(events_fs(rfc_uni_stream(t.uni[y], false, s).0, None) == q.h3s.h3.v_peer_max_field_section());
}

/// A response that was refused was refused for a limit that the life has read, and nothing was answered.
#[verifier::spinoff_prover]
pub proof fn lemma_refused_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.refused.contains_key(id),
        refusal_ok(q.h3s.h3.v_peer_max_field_section(), q.h3s.refused[id]),
    ensures
        over_their_limit(h, cfg, l, l.acts, id),
        !was_replied(l.acts, id),
{
    assert(id % 4 == 0 && q.h3s.v_emitted(id).len() == 0) by {
        assert(conn_replied(cfg, q.h3s)) by { reveal(known) }
        reveal(conn_replied);
        reveal(all_refused_so);
        assert(quictls::talked::kept_silent(q.h3s, id));
    }
    crate::wrote::lemma_out_of(q);
    assert(says_of(l.acts, q, id) && conn_replied(cfg, q.h3s)) by {
        reveal(known);
        reveal(h3_at);
    }
    assert(q.h3s.v_heard(id) == read_bytes(h, l.acts, id)) by {
        reveal(known);
        lemma_open_heard(h, cfg, l, q, id);
    }
    lemma_refused_big(cfg, q, id);
    lemma_over(h, cfg, l, q, id);
}

/// A limit that not even an answer without fields fits allows no response that is owed.
#[verifier::spinoff_prover]
pub proof fn lemma_tight_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        tight(q.h3s.h3.v_peer_max_field_section()),
        owed_reply(h, cfg, l.acts, id) is Some,
    ensures
        over_their_limit(h, cfg, l, l.acts, id),
{
    lemma_reply_plain(cfg, read_bytes(h, l.acts, id));
    lemma_tight_all(q.h3s.h3.v_peer_max_field_section(), owed_reply(h, cfg, l.acts, id)->0);
    lemma_over(h, cfg, l, q, id);
}

/// Why a response that is owed cannot go out on a stream that was cut off.
pub open spec fn excused(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64) -> bool {
    ||| stopped_by(frames_in(h, l.acts), id)
    ||| reset_by(frames_in(h, l.acts), id)
    ||| stream_error(h, l.acts, id)
    ||| over_their_limit(h, cfg, l, l.acts, id)
    ||| excludes(q, id)
}

/// Frames of the log are the life's.
#[verifier::spinoff_prover]
proof fn lemma_frames_told(g: Seq<Fr>, id: u64)
    ensures
        rst_in(bare(g), id) ==> reset_by(g, id),
        forall|c: u64| bare(g).contains(#[trigger] stop_of(id, c)) ==> stopped_by(g, id),
{
    let fs = bare(g);
    if rst_in(fs, id) {
        let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
        assert(g[i].f == fs[i]);
    }
    assert forall|c: u64| fs.contains(#[trigger] stop_of(id, c)) implies stopped_by(g, id) by {
        let i = choose|i: int| 0 <= i < fs.len() && fs[i] == stop_of(id, c);
        assert(g[i].f == fs[i]);
    }
}

/// Why it was cut off, from quic.
#[verifier::spinoff_prover]
proof fn lemma_why_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        pumped(q.h3s),
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        q.h3s.v_heard(id).len() > 0,
        cut_off(q, id),
    ensures
        cut_why(q.h3s, bare(frames_in(h, l.acts)), id),
{
    reveal(known);
    assert(h3s_held_ok(q.h3s)) by { reveal(held) }
    lemma_heard_started(q.h3s, id);
    lemma_told_frames(h, cfg.chains, l, q.log);
    let fs = bare(frames_in(h, l.acts));
    let c0 = choose|c0: quic::api_spec::conn_view::SpecConn| c0.streams.streams is None && #[trigger] quic::api_spec::conn_rx::conn_rx_run(
        c0, q.h3s.conn, got_frames(q.log, 0));
    assert(c0.streams.streams is None && quic::api_spec::conn_rx::conn_rx_run(c0, q.h3s.conn, fs)) by { reveal(streams_took_log) }
    lemma_cut_why(c0, q.h3s, fs, id);
}

/// So of the life.
#[verifier::spinoff_prover]
pub proof fn lemma_excused(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        pumped(q.h3s),
        q.h3s.conn.v_phase_spec() is Open,
        owed_reply(h, cfg, l.acts, id) is Some,
        cut_off(q, id),
    ensures
        excused(h, cfg, l, q, id),
{
    let g = frames_in(h, l.acts);
    assert(q.h3s.v_heard(id) == read_bytes(h, l.acts, id) && h3_read(l.acts, id) == quic::h3s_rxall::h3s_read(q.h3s, id)
        && conn_replied(cfg, q.h3s)) by {
        reveal(known);
        reveal(h3_at);
        assert(says_of(l.acts, q, id));
        lemma_open_heard(h, cfg, l, q, id);
    }
    crate::no_reply_lost::lemma_asks_none(cfg, q.h3s.v_heard(id));
    lemma_why_cut(h, cfg, l, q, id);
    lemma_frames_told(g, id);
    lemma_reply_plain(cfg, q.h3s.v_heard(id));
    let r = owed_reply(h, cfg, l.acts, id)->0;
    let lim = q.h3s.h3.v_peer_max_field_section();
    reveal(stream_error);
    if tight(lim) {
        lemma_tight_all(lim, r);
        lemma_over(h, cfg, l, q, id);
    } else if q.h3s.refused.contains_key(id) && refusal_ok(lim, q.h3s.refused[id]) {
        lemma_refused_big(cfg, q, id);
        lemma_over(h, cfg, l, q, id);
    }
}

// =====================================================================================================================
// The debt
// =====================================================================================================================

/// The same of the acts with loss recovery's among them.
#[verifier::spinoff_prover]
proof fn lemma_blind_excuses(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
    ensures
        frames_in(h, a) == frames_in(h, b),
        stream_error(h, a, id) == stream_error(h, b, id),
        over_their_limit(h, cfg, l, a, id) ==> over_their_limit(h, cfg, m, b, id),
        last_tick(a) == last_tick(b),
{
    lemma_blind(h, a);
    lemma_blind(h, b);
    assert forall|x: u64| h3_read(a, x) == #[trigger] h3_read(b, x) by {
        lemma_strip_reads(a, x, tls::flight::Level::Initial);
        lemma_strip_reads(b, x, tls::flight::Level::Initial);
    }
    lemma_strip_reads(a, id, tls::flight::Level::Initial);
    lemma_strip_reads(b, id, tls::flight::Level::Initial);
    assert forall|x: u64| read_bytes(h, a, x) == #[trigger] read_bytes(h, b, x) by {
        assert(h3_read(a, x) == h3_read(b, x));
    }
    reveal(stream_error);
    let (s, t) = (h3_seen(h, l, a), h3_seen(h, m, b));
    assert(s.uni =~= t.uni);
    if over_their_limit(h, cfg, l, a, id) {
        let r = owed_reply(h, cfg, a, id)->0;
        let y = choose|y: u64| #[trigger] s.uni.contains_key(y) && kind_of_bytes(s.uni[y]) is Control && !fits_peer(
            events_fs(rfc_uni_stream(s.uni[y], false, rfc_seen(s, y)).0, None),
            fields_size(resp_fields(r)),
        );
        assert(t.uni.contains_key(y) && rfc_seen(s, y) == rfc_seen(t, y));
    }
}

/// A GOAWAY that excludes the request is one for which the master asks no response.
#[verifier::spinoff_prover]
proof fn lemma_turned(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, id: u64)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.run[t.at[k]] == t.r.views[k] && 0 <= t.at[k] < t.units.len(),
        t.r.views[k].hist == h.take(pos(t.r, k)),
        known(h.take(pos(t.r, k)), cfg, led_of(t.run, t.units, t.at[k]).0.ls[j], t.r.views[k].slots[c].q),
        excludes(t.r.views[k].slots[c].q, id),
    ensures
        ({
            let l = led_of(t.run, t.units, t.at[k]).0.ls[j];
            last_tick(l.acts) matches Some(x) && stopped(h.take(pos(t.r, k)), x)
        }),
        kept_out_by(ms[j], id),
{
    hide(server_ok_run);
    let (i, n) = (t.at[k], pos(t.r, k));
    let l = led_of(t.run, t.units, i).0.ls[j];
    assert(server_ok_run(h, cfg, t.run, t.units)) by { reveal(told_ok) }
    lemma_away_ticked(h, cfg, t.run, t.units, i, c);
    crate::wrote::lemma_led_heard(h, cfg, t.run, t.units, i);
    assert(ticks_ok(h.take(n), l));
    assert(ticks_rise(l.acts)) by {
        assert forall|x: int, y: int| 0 <= x < y < l.acts.len() implies ((#[trigger] l.acts[x]) matches Act::Tick { at } ==> ((
        #[trigger] l.acts[y]) matches Act::Tick { at: b } ==> at < b)) by {}
    }
    lemma_stop_last(h.take(n), l.acts);
    lemma_excludes(h.take(n), cfg, l, t.r.views[k].slots[c].q, id);
    let e = t.units.len() as int;
    assert(ls == led_of(t.run, t.units, e).0.ls && ls.len() == ms.len() && same_life(ls[j], ms[j])) by {
        reveal(told_ok);
        reveal(lives_are);
        reveal(same_lives);
    }
    crate::named::lemma_later(h, cfg, t.run, t.units, i, e);
    assert(life_grows(l, ls[j])) by { reveal(crate::named::later) }
    crate::parted::lemma_parted_end(h, cfg, t.run, t.units, j);
    lemma_away_stays(h, l, ls[j], id);
    assert(ms[j].out == ls[j].out) by { reveal(same_life) }
}

/// **A connection that owes a response, and could send it, has not cut the stream off.**
#[verifier::spinoff_prover]
pub proof fn lemma_not_cut(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, id: u64)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        in_debt(h, cfg, ms[j], pos(t.r, k), Duty::Reply(id)),
        owed_at(t.r, h, cfg, ms[j], Duty::Reply(id), k),
    ensures
        !cut_off(t.r.views[k].slots[c].q, id),
{
    lemma_view_known(t, h, cfg, ls, ms, j, c, k, Duty::Reply(id));
    lemma_cut_excused(t, h, cfg, ls, ms, j, c, k, id);
}

/// The same from what is said of the connection at the step (`soon::lemma_view_at`), open.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_excused(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, id: u64)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        ({
            let (q, l, n) = (t.r.views[k].slots[c].q, led_of(t.run, t.units, t.at[k]).0.ls[j], pos(t.r, k));
            &&& t.run[t.at[k]] == t.r.views[k] && 0 <= t.at[k] < t.units.len()
            &&& t.r.views[k].hist == h.take(n)
            &&& known(h.take(n), cfg, l, q) && pumped(q.h3s)
            &&& q.h3s.conn.v_phase_spec() is Open
            &&& until_tick(ms[j], n) matches Some(a) && debt(h.take(n), cfg, ms[j], a, Some(ev_now(h[n])), Duty::Reply(id)) && strip(a) == strip(l.acts)
                && starts(a) && starts(l.acts)
        }),
    ensures
        !cut_off(t.r.views[k].slots[c].q, id),
{
    let n = pos(t.r, k);
    let (q, l) = (t.r.views[k].slots[c].q, led_of(t.run, t.units, t.at[k]).0.ls[j]);
    let (g, a) = (h.take(n), until_tick(ms[j], n)->0);
    if cut_off(q, id) {
        lemma_blind_excuses(g, cfg, l, ms[j], l.acts, a, id);
        crate::blind::lemma_blind_owed(g, cfg, ms[j], ms[j], a, l.acts, id);
        lemma_owes_reply(g, cfg, ms[j], a, id, ev_now(h[n]));
        lemma_excused(g, cfg, l, q, id);
        if excludes(q, id) {
            lemma_turned(t, h, cfg, ls, ms, j, c, k, id);
            assert(turns_away(g, ms[j], a, id)) by { reveal(turns_away) }
        }
    }
}

/// What the debt of a response says.
#[verifier::spinoff_prover]
proof fn lemma_owes_reply(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, now: u64)
    requires
        debt(h, cfg, l, a, Some(now), Duty::Reply(id)),
    ensures
        owed_reply(h, cfg, a, id) is Some,
        !stopped_by(frames_in(h, a), id) && !reset_by(frames_in(h, a), id),
        !stream_error(h, a, id) && !over_their_limit(h, cfg, l, a, id) && !turns_away(h, l, a, id),
{
}

} // verus!
