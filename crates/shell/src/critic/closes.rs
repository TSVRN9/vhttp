//! `master::closes_known` is what `frame_ok` asks of a CONNECTION_CLOSE's code but for the kinds it names as open, read over the whole life:
//! a life that is `life_ok` has it. It refuses a transport close for no reason, one for a reason that came later, HTTP/3's own close
//! before 1-RTT, and one of HTTP/3's with a code that nothing it had read gives. `errors_end` (D2) is likewise what `sent_allowed` asks of a life that is `ending`; it refuses one that goes on after a
//! violation.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_refused::rfc_h3_close;
use quic::codes::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// `close_ok` gives it, but where a server closes for the IDs that wait to be retired: it may, and ours does not.
#[verifier::spinoff_prover]
proof fn lemma_ok_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64)
    requires
        close_ok(h, cfg, l, a, k, app, c),
        app || c != CONNECTION_ID_LIMIT_ERROR || !may_close(h, cfg, l, a, false, c),
    ensures
        close_known(h, cfg, l, a, k, app, c),
{
    if !app && !reason_ok(h, cfg, l, a, false, c) {
        let y = choose|y: u64| #[trigger] reason_ok(h, cfg, l, a, true, y);
        assert(app_known(h, cfg, l, a, y));
    }
}

/// What `frame_ok` asks of a CONNECTION_CLOSE.
#[verifier::spinoff_prover]
pub proof fn lemma_frame_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        f is ConnectionClose,
        frame_ok(h, cfg, l, a, s, k, pn, to, f),
    ensures
        f matches SpecFrame::ConnectionClose { app, error_code, frame_type, .. } && frame_type == 0 && close_ok(h, cfg, l, a, k, app, error_code),
{
    hide(close_ok);
}

#[verifier::spinoff_prover]
proof fn lemma_one_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        has_close(ps) ==> !may_close(h, cfg, l, a, false, CONNECTION_ID_LIMIT_ERROR),
    ensures
        ps[j].frames[i] matches SpecFrame::ConnectionClose { app, error_code, frame_type, .. } ==> frame_type == 0 && close_known(
            h, cfg, l, a, ps[j].kind, app, error_code),
{
    hide(close_known);
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    assert(packet_allowed(h, cfg, l, a, now, to, ps, gens_at(gens, j), j));
    let f = ps[j].frames[i];
    assert(frame_ok(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f));
    if f is ConnectionClose {
        lemma_frame_known(h, cfg, l, a, sent_before(h, a, now, to, ps, j, i), ps[j].kind, ps[j].pn, to, f);
        lemma_ok_known(h, cfg, l, a, ps[j].kind, f->app, f->ConnectionClose_error_code);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        has_close(ps) ==> !may_close(h, cfg, l, a, false, CONNECTION_ID_LIMIT_ERROR),
    ensures
        dgram_closes(h, cfg, l, a, ps),
{
    hide(act_ok);
    assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies (#[trigger] ps[j].frames[i]
        matches SpecFrame::ConnectionClose { app, error_code, frame_type, .. } ==> frame_type == 0 && close_known(
        h, cfg, l, a, ps[j].kind, app, error_code)) by {
        lemma_one_known(h, cfg, l, a, at, ps, gens, j, i);
    }
}

/// A life that is `life_ok` closes only for reasons that are known.
pub proof fn lemma_life_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
    ensures
        closes_known(h, cfg, l),
{
    hide(act_ok);
    reveal(crate::critic::first::none_piled);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_closes(
        h, cfg, l, l.acts.take(n), ps)) by {
        if let Act::Sent { at, ps, gens } = l.acts[n] {
            let a = l.acts.take(n);
            assert(act_ok(h, cfg, l, a, l.acts[n]));
            lemma_dgram_closes(h, cfg, l, a, at, ps, gens);
        }
    }
}

/// A transport close whose code nothing that the client sent before it gives, nor its own close, is refused.
pub proof fn lemma_groundless_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int, c: u64)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == c) && (ps[j].kind is OneRtt || c != APPLICATION_ERROR),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), false, c),
        // that many IDs wait to be retired is no ground (§5.1.2: it MAY be)
        c != CONNECTION_ID_LIMIT_ERROR ==> !may_close(h, cfg, ls[k], ls[k].acts.take(n), false, c),
        !closed_by_them(h, ls[k].acts.take(n)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if closes_known(h, cfg, ls[k]) {
        let ps = ls[k].acts[n]->Sent_ps;
        assert(dgram_closes(h, cfg, ls[k], ls[k].acts.take(n), ps));
        let f = ps[j].frames[i];
        assert(f is ConnectionClose);
    }
}

/// HTTP/3's close in the clear is refused (RFC 9000 §10.2.3).
pub proof fn lemma_clear_close_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, .. } && app) && !(ps[j].kind is OneRtt),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if closes_known(h, cfg, ls[k]) {
        let ps = ls[k].acts[n]->Sent_ps;
        assert(dgram_closes(h, cfg, ls[k], ls[k].acts.take(n), ps));
        let f = ps[j].frames[i];
        assert(f is ConnectionClose);
    }
}

/// HTTP/3's close with a code that nothing HTTP/3 had read by then gives is refused: H3_FRAME_ERROR, say, when every stream's bytes
/// read so far are well formed.
pub proof fn lemma_app_groundless_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int, c: u64)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && app && error_code == c),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), true, c),
        !may_close(h, cfg, ls[k], ls[k].acts.take(n), true, c),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if closes_known(h, cfg, ls[k]) {
        let ps = ls[k].acts[n]->Sent_ps;
        assert(dgram_closes(h, cfg, ls[k], ls[k].acts.take(n), ps));
        let f = ps[j].frames[i];
        assert(f is ConnectionClose);
    }
}

/// H3_GENERAL_PROTOCOL_ERROR for the client's stream limit, however low, before the handshake is complete is refused: the client's
/// MAX_STREAMS may still raise it (RFC 9114 §6.2).
pub proof fn lemma_hasty_few_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && app && error_code == h3::codes::H3_GENERAL_PROTOCOL_ERROR),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), true, h3::codes::H3_GENERAL_PROTOCOL_ERROR),
        !hs_complete(h, cfg, ls[k], ls[k].acts.take(n)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_app_groundless_rejects(h, cfg, ls, k, n, j, i, h3::codes::H3_GENERAL_PROTOCOL_ERROR);
}

/// H3_NO_ERROR on a connection whose handshake was complete and that was told nothing, no GOAWAY being written on our control stream, is
/// refused, though the server was asked to stop (RFC 9114 §5.2).
pub proof fn lemma_untold_end_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && app && error_code == h3::codes::H3_NO_ERROR),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), true, h3::codes::H3_NO_ERROR),
        hs_complete(h, cfg, ls[k], ls[k].acts.take(n)),
        ls[k].out.contains_key(3) ==> ls[k].out[3] == h3::conn::spec_control::ctrl_preamble(),
        !last_used(ls[k].acts.take(n)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_app_groundless_rejects(h, cfg, ls, k, n, j, i, h3::codes::H3_NO_ERROR);
}

/// H3_CLOSED_CRITICAL_STREAM from a server that never wrote on a control stream, for the client's STOP_SENDING of it, is refused: there was no
/// such stream to close (RFC 9114 §6.2.1; its frame breaks QUIC's rule instead, RFC 9000 §19.5).
pub proof fn lemma_no_control_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && app && error_code == h3::codes::H3_CLOSED_CRITICAL_STREAM),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), true, h3::codes::H3_CLOSED_CRITICAL_STREAM),
        !ls[k].out.contains_key(3),
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_app_groundless_rejects(h, cfg, ls, k, n, j, i, h3::codes::H3_CLOSED_CRITICAL_STREAM);
}

/// "A server asked to stop writes a GOAWAY before it ends a connection" refused a lawful server: once the last request stream there can be
/// was read, no GOAWAY can name the one after it.
pub proof fn lemma_goaway_always_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        last_tick(a) matches Some(t) && stopped(h, t),
        hs_complete(h, cfg, l, a),
        id == 0x3fff_ffff_ffff_fffc && h3_read(a, id).0 > 0,
        l.out.contains_key(3) && l.out[3] == h3::conn::spec_control::ctrl_preamble(),
    ensures
        may_close(h, cfg, l, a, true, h3::codes::H3_NO_ERROR),
        !(!hs_complete(h, cfg, l, a) || l.out[3].len() > h3::conn::spec_control::ctrl_preamble().len()),
{
    assert(id % 4 == 0 && id + 4 > 0x3fff_ffff_ffff_ffff);
    assert(h3_read(a, id) != (0nat, false));
    assert(last_used(a));
}

/// APPLICATION_ERROR below 1-RTT is refused when no error of HTTP/3's stands behind it.
pub proof fn lemma_masked_groundless_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == APPLICATION_ERROR) && !(ps[j].kind is OneRtt),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), false, APPLICATION_ERROR),
        !may_close(h, cfg, ls[k], ls[k].acts.take(n), false, APPLICATION_ERROR),
        forall|y: u64| !#[trigger] app_known(h, cfg, ls[k], ls[k].acts.take(n), y),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if closes_known(h, cfg, ls[k]) {
        let ps = ls[k].acts[n]->Sent_ps;
        assert(dgram_closes(h, cfg, ls[k], ls[k].acts.take(n), ps));
        let f = ps[j].frames[i];
        assert(f is ConnectionClose);
    }
}

/// An INTERNAL_ERROR in 1-RTT, whatever the client did, is refused if the client gave no reason to end the connection.
pub proof fn lemma_quiet_close_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR),
        !must_close(h, cfg, ls[k], ls[k].acts.take(n)),
        !may_close(h, cfg, ls[k], ls[k].acts.take(n), false, INTERNAL_ERROR),
        !closed_by_them(h, ls[k].acts.take(n)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_groundless_rejects(h, cfg, ls, k, n, j, i, INTERNAL_ERROR);
}

// ---- D2 ----

/// A frame that must end the connection breaks a rule.
#[verifier::spinoff_prover]
proof fn lemma_act_ends(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, n: int) -> (c: u64)
    requires
        act_ends(h, cfg, a, n),
    ensures
        act_broken(h, cfg, a, n, c),
{
    hide(frame_ends);
    let (q, all) = (a.take(n), frames_in(h, a.take(n + 1)));
    let i = choose|i: int| frames_in(h, q).len() <= i < all.len() && frame_ends(cfg, first_scid(a).len() == 0, all.take(i), frames_out(h, q), #[trigger] all[i]);
    let no_id = first_scid(a).len() == 0;
    lemma_ends_broken(cfg, no_id, all.take(i), frames_out(h, q), all[i])
}

proof fn lemma_ends_broken(cfg: SpecConfig, no_id: bool, g: Seq<Fr>, s: Seq<Fr>, x: Fr) -> (c: u64)
    requires
        frame_ends(cfg, no_id, g, s, x),
    ensures
        frame_broken(cfg, no_id, g, s, x, c),
{
    choose|c: u64| #[trigger] frame_broken(cfg, no_id, g, s, x, c) && !may_pass(cfg, g, s, x, c)
}

/// What must end the connection has a code to end it with.
#[verifier::spinoff_prover]
pub proof fn lemma_must_broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> (r: (bool, u64))
    requires
        must_close(h, cfg, l, a),
    ensures
        broken(h, cfg, l, a, r.0, r.1),
{
    if !must_end(h, cfg, l, a) {
        let c = choose|c: u64| #[trigger] app_ends(h, cfg, l, a, c);
        lemma_app_broken(h, cfg, l, a, c);
        (true, c)
    } else if uni_ends(h, l, a) {
        (true, lemma_uni_broken(h, cfg, l, a))
    } else if req_ends(h, l, a) {
        (true, lemma_req_broken(h, cfg, l, a))
    } else if critical_ends(h, a) {
        crate::critic::cut::lemma_ends_closed(h, a);
        lemma_closed_broken(h, cfg, l, a);
        (true, h3::codes::H3_CLOSED_CRITICAL_STREAM)
    } else {
        lemma_end_broken(h, cfg, l, a)
    }
}

/// An error of HTTP/3's that must end the connection.
#[verifier::spinoff_prover]
proof fn lemma_app_broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64)
    requires
        app_ends(h, cfg, l, a, c),
    ensures
        broken(h, cfg, l, a, true, c),
{
    hide(rfc_h3_close);
    if c == h3::codes::H3_CLOSED_CRITICAL_STREAM && critical_ends(h, a) {
        crate::critic::cut::lemma_ends_closed(h, a);
    }
}

proof fn lemma_closed_broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        critical_closed(h, a, h3::codes::H3_CLOSED_CRITICAL_STREAM),
    ensures
        broken(h, cfg, l, a, true, h3::codes::H3_CLOSED_CRITICAL_STREAM),
{
}

/// A unidirectional stream in error.
#[verifier::spinoff_prover]
proof fn lemma_uni_broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> (c: u64)
    requires
        uni_ends(h, l, a),
    ensures
        broken(h, cfg, l, a, true, c),
{
    hide(rfc_h3_close);
    let (id, c) = choose|id: u64, c: u64| id % 4 == 2 && h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c);
    c
}

/// A request stream in error.
#[verifier::spinoff_prover]
proof fn lemma_req_broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> (c: u64)
    requires
        req_ends(h, l, a),
    ensures
        broken(h, cfg, l, a, true, c),
{
    hide(rfc_h3_close);
    let (id, c) = choose|id: u64, c: u64| id % 4 == 0 && h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c)
        && request_ends(h, l, a, id);
    c
}

/// Anything else that must end the connection.
#[verifier::spinoff_prover]
proof fn lemma_end_broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> (r: (bool, u64))
    requires
        must_end(h, cfg, l, a),
        !uni_ends(h, l, a),
        !req_ends(h, l, a),
        !critical_ends(h, a),
    ensures
        broken(h, cfg, l, a, r.0, r.1),
{
    let (_, ev, stop) = tls(h, cfg, l, a);
    if let Some(c) = stop {
        (false, c)
    } else if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused;
        (false, a[i]->Refused_code)
    } else if exists|n: int| #[trigger] act_ends(h, cfg, a, n) {
        let n = choose|n: int| #[trigger] act_ends(h, cfg, a, n);
        let c = lemma_act_ends(h, cfg, a, n);
        assert(act_broken(h, cfg, a, n, c));
        (false, c)
    } else if left_behind(h, cfg, l, a) {
        (false, PROTOCOL_VIOLATION)
    } else {
        match quic::tp::rfc_transport_params(peer_params(ev)->0, true) {
            Err(e) => (false, e),
            Ok(_) => (false, TRANSPORT_PARAMETER_ERROR),
        }
    }
}

/// The MUSTs still end it: here data past the credit of a stream with no final size yet (RFC 9000 §4.1), whatever the client did on
/// others.
proof fn lemma_credit_ends(cfg: SpecConfig, no_id: bool, g: Seq<Fr>, s: Seq<Fr>, x: Fr)
    requires
        x.f matches SpecFrame::Stream { stream_id, offset, data, .. } && {
            &&& stream_id % 4 == 0 && offset + data.len() > max_stream_data(s, stream_id, cfg.params@.initial_max_stream_data_bidi_remote)
            &&& forall|n: nat| !#[trigger] final_size(g, stream_id, n)
        },
    ensures
        frame_ends(cfg, no_id, g, s, x),
{
    assert(frame_broken(cfg, no_id, g, s, x, FLOW_CONTROL_ERROR));
}

#[verifier::spinoff_prover]
proof fn lemma_ending_shuts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        sent_allowed(h, cfg, l, a, at, ps, gens),
        must_close(h, cfg, l, a),
    ensures
        only_closes(ps),
{
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        must_end(h, cfg, l, a),
    ensures
        only_closes(ps),
{
    hide(sent_allowed);
    lemma_ending_shuts(h, cfg, l, a, at, ps, gens);
}

/// A life that is `life_ok` sends only closes after a violation.
#[verifier::spinoff_prover]
pub proof fn lemma_life_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        errors_end(h, cfg, l),
{
    hide(act_ok);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> (must_end(
        h, cfg, l, l.acts.take(n)) ==> only_closes(ps))) by {
        if let Act::Sent { at, ps, gens } = l.acts[n] {
            let a = l.acts.take(n);
            assert(act_ok(h, cfg, l, a, l.acts[n]));
            if must_end(h, cfg, l, a) {
                lemma_dgram_ends(h, cfg, l, a, at, ps, gens);
            }
        }
    }
}

/// So after the client's close (`theirs_last`).
#[verifier::spinoff_prover]
pub proof fn lemma_life_theirs(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        theirs_last(h, cfg, l),
{
    hide(act_ok);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> (last_close(frames_in(h, l.acts.take(n)))
        is Some ==> only_closes(ps) && after_theirs(h, cfg, l, l.acts.take(n), ps))) by {
        if let Act::Sent { at, ps, gens } = l.acts[n] {
            let a = l.acts.take(n);
            assert(act_ok(h, cfg, l, a, l.acts[n]));
            if last_close(frames_in(h, a)) is Some {
                lemma_dgram_theirs(h, cfg, l, a, at, ps, gens);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_theirs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        closed_by_them(h, a),
    ensures
        only_closes(ps) && after_theirs(h, cfg, l, a, ps),
{
}

/// Nor does it send after a Stateless Reset (`resets_last`).
#[verifier::spinoff_prover]
pub proof fn lemma_life_resets(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        resets_last(l),
{
    hide(act_ok);
    assert forall|n: int| 0 <= n < l.acts.len() && (#[trigger] l.acts[n]) is Sent implies !was_reset(l.acts.take(n)) by {
        let x = l.acts[n];
        assert(act_ok(h, cfg, l, l.acts.take(n), x));
        lemma_dgram_resets(h, cfg, l, l.acts.take(n), x->Sent_at, x->Sent_ps, x->Sent_gens);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_resets(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
    ensures
        !was_reset(a),
{
}

/// A life that sends anything, act `n`, after a Stateless Reset, act `i`, is refused.
pub proof fn lemma_sent_when_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, i: int, n: int)
    requires
        0 <= k < ls.len(),
        0 <= i < n < ls[k].acts.len(),
        ls[k].acts[i] is Reset && ls[k].acts[n] is Sent,
    ensures
        !accounts_proved(h, cfg, ls),
{
    if resets_last(ls[k]) {
        assert(ls[k].acts.take(n)[i] is Reset);
        assert(!was_reset(ls[k].acts.take(n)));
    }
}

/// Frame `x` of packet `m` that act `n` sent is no close, though a packet with the client's close had opened.
pub proof fn lemma_after_theirs_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, m: int, x: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        last_close(frames_in(h, ls[k].acts.take(n))) is Some,
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && !(ps[m].frames[x] is ConnectionClose),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if theirs_last(h, cfg, ls[k]) {
        assert(only_closes(ls[k].acts[n]->Sent_ps));
    }
}

/// Or it is a second close that tells of no error.
#[verifier::spinoff_prover]
pub proof fn lemma_answers_again_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, m: int, x: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        last_close(frames_in(h, ls[k].acts.take(n))) is Some && closed_by_us(h, ls[k].acts.take(n)) is Some,
        ls[k].acts[n] is Sent,
        0 <= m < ls[k].acts[n]->Sent_ps.len(),
        0 <= x < ls[k].acts[n]->Sent_ps[m].frames.len(),
        tells_nothing(ls[k].acts[n]->Sent_ps[m].frames[x], ls[k].acts[n]->Sent_ps[m].kind),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if theirs_last(h, cfg, ls[k]) {
        lemma_silent_again(h, cfg, ls[k], n, m, x);
    }
}

/// Close frame `f` in a packet of kind `k` tells of no error.
#[verifier::opaque]
pub open spec fn tells_nothing(f: SpecFrame, k: quic::payload::PacketKind) -> bool {
    f matches SpecFrame::ConnectionClose { app, error_code, .. } && (app && error_code == h3::codes::H3_NO_ERROR || !app && (error_code == NO_ERROR
        || error_code == APPLICATION_ERROR && k is OneRtt))
}

/// Of a life that `theirs_last` accepts.
#[verifier::spinoff_prover]
proof fn lemma_silent_again(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, m: int, x: int)
    requires
        theirs_last(h, cfg, l),
        0 <= n < l.acts.len(),
        last_close(frames_in(h, l.acts.take(n))) is Some && closed_by_us(h, l.acts.take(n)) is Some,
        l.acts[n] is Sent,
        0 <= m < l.acts[n]->Sent_ps.len(),
        0 <= x < l.acts[n]->Sent_ps[m].frames.len(),
        tells_nothing(l.acts[n]->Sent_ps[m].frames[x], l.acts[n]->Sent_ps[m].kind),
    ensures false,
{
    hide(close_in_front);
    hide(frames_in);
    hide(last_close);
    hide(closed_by_us);
    hide(theirs_last);
    reveal(tells_nothing);
 crate::theirs::lemma_again_named(h, cfg, l, n, l.acts.take(n), l.acts[n]->Sent_ps, m, x);
 let ps = l.acts[n]->Sent_ps;
 crate::theirs::lemma_no_error_no_reason(h, cfg, l, l.acts.take(n), ps[m].kind, ps[m].frames[x]->ConnectionClose_app, ps[m].frames[x]->ConnectionClose_error_code);
}

/// Once it refused a packet, took in a frame that must end it, or TLS failed, a life that sends anything but a close is refused.
pub proof fn lemma_goes_on_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, i: int, n: int, m: int, x: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        0 <= i < n && ls[k].acts[i] is Refused || act_ends(h, cfg, ls[k].acts.take(n), i) || tls(h, cfg, ls[k], ls[k].acts.take(n)).2 is Some,
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && !(ps[m].frames[x] is ConnectionClose),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[k].acts.take(n);
    if errors_end(h, cfg, ls[k]) {
        if 0 <= i < n && ls[k].acts[i] is Refused {
            assert(a[i] is Refused);
        }
        assert(must_end(h, cfg, ls[k], a));
        assert(only_closes(ls[k].acts[n]->Sent_ps));
    }
}

/// The bytes the client sent on a request stream break a rule of HTTP/3's while the
/// server needs them (RFC 9114 §4.1), and the life then sends anything but a close.
pub proof fn lemma_request_goes_on_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, id: u64, c: u64, m: int, x: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        id % 4 == 0 && h3_read(ls[k].acts.take(n), id).0 > 0,
        rfc_h3_close(h3_seen(h, ls[k], ls[k].acts.take(n)), id, h3_read(ls[k].acts.take(n), id).1, c),
        request_ends(h, ls[k], ls[k].acts.take(n), id),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && !(ps[m].frames[x] is ConnectionClose),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[k].acts.take(n);
    if errors_end(h, cfg, ls[k]) {
        assert(req_ends(h, ls[k], a));
        assert(must_end(h, cfg, ls[k], a));
        assert(only_closes(ls[k].acts[n]->Sent_ps));
    }
}

/// MM-133 left out the SHOULDs alone: a life that took in data past the credit of a stream (RFC 9000 §4.1), which had no final size
/// yet, and then sends anything but a close is refused, whatever else the client had broken.
pub proof fn lemma_past_credit_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, i: int, j: int, n: int, m: int, x: int)
    requires
        0 <= k < ls.len(),
        0 <= i < n < ls[k].acts.len(),
        ls[k].acts[i] is Opened,
        ({
            let a = ls[k].acts.take(n);
            let g = frames_in(h, a.take(i + 1));
            let s = frames_out(h, a.take(i));
            &&& frames_in(h, a.take(i)).len() <= j < g.len()
            &&& g[j].f matches SpecFrame::Stream { stream_id, offset, data, .. } && {
                &&& stream_id % 4 == 0 && offset + data.len() > max_stream_data(s, stream_id, cfg.params@.initial_max_stream_data_bidi_remote)
                &&& forall|z: nat| !#[trigger] final_size(g.take(j), stream_id, z)
            }
        }),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && !(ps[m].frames[x] is ConnectionClose),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[k].acts.take(n);
    let g = frames_in(h, a.take(i + 1));
    lemma_credit_ends(cfg, first_scid(a).len() == 0, g.take(j), frames_out(h, a.take(i)), g[j]);
    assert(act_ends(h, cfg, a, i));
    lemma_goes_on_rejects(h, cfg, ls, k, i, n, m, x);
}

/// Nor does MM-133 let a server go on after a STOP_SENDING for a stream it never opens (RFC 9000 §19.5): past `MAX_OWN_UNI` none is created.
pub proof fn lemma_stop_of_no_stream_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, i: int, j: int, n: int, m: int, x: int)
    requires
        0 <= k < ls.len(),
        0 <= i < n < ls[k].acts.len(),
        ls[k].acts[i] is Opened,
        ({
            let a = ls[k].acts.take(n);
            let g = frames_in(h, a.take(i + 1));
            &&& frames_in(h, a.take(i)).len() <= j < g.len()
            &&& g[j].f matches SpecFrame::StopSending { stream_id, .. } && stream_id % 4 == 3 && stream_id / 4 >= quic::stream_id::MAX_OWN_UNI
                && never_opened(frames_out(h, a.take(i)), stream_id)
        }),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && !(ps[m].frames[x] is ConnectionClose),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[k].acts.take(n);
    let (g, s) = (frames_in(h, a.take(i + 1)), frames_out(h, a.take(i)));
    assert(frame_broken(cfg, first_scid(a).len() == 0, g.take(j), s, g[j], STREAM_STATE_ERROR));
    assert(frame_ends(cfg, first_scid(a).len() == 0, g.take(j), s, g[j]));
    assert(act_ends(h, cfg, a, i));
    lemma_goes_on_rejects(h, cfg, ls, k, i, n, m, x);
}

} // verus!
