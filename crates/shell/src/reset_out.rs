//! The client's Stateless Reset over the lives, of the history alone (RFC 9000 §10.3.1): a datagram whose first bytes name no connection there and whose
//! last 16 bytes are the reset token of an ID that a life has sent to, and not retired, ends that life at once (`reset_heard`). `client_reset.rs` has the
//! converse, that nothing else does. Two ways out, each for a client that broke the RFC first: it gave the ID in a frame that contradicts another of its
//! own (§19.15), or two connections were given the one token (§10.3.1). docs/areas/cl-recv.md.
#![allow(unused_imports)]
use vstd::prelude::*;
use crate::woven::whole;
use crate::moved_over::over_moved;

use crate::credit::bare;
use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::excused_run::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::received::{at_read, lemma_as_read, lemma_lives_then};
use crate::taken::{lemma_added, took};
use crate::theorem::*;
use crate::whys::*;
use crate::token_table::*;
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::cid::LOCAL_CID_LEN;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::rfc_cids::contradicts;
use quic::rfc_conn::{frames_of as rx_specs, rx_of};
use quic::rfc_resets::{reset_by as token_by, told_alone, told_alone_on};
use quic::datagram::PathId;
use crate::path_link::{sent_to, slot_path};
use crate::slot_paths::addrs_apart;
use quic::route::{find_key, ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_link::{pkts_told, rx_pkts};
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// ---- the statement -------------------------------------------------------------------------------------------------------

/// Life `l` had done `m` acts when `h[at]` came: all it did before that turn, and since the turn's clock read it received nothing.
pub open spec fn there_by(h: Seq<Ev>, l: Life, at: int, m: int) -> bool {
    &&& at_read(h, l, at).len() <= m <= l.acts.len()
    &&& forall|i: int| at_read(h, l, at).len() <= i < m ==> !is_rx(#[trigger] l.acts[i]) && !(l.acts[i] is Tick)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// Frame `i` of those received in `a` gave the ID whose token ends `d`; we have sent to it, at `to`, and have not retired it; and no frame of the client's
/// contradicts it.
pub open spec fn token_at(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr, i: int) -> bool {
    let g = frames_in(h, a);
    0 <= i < g.len() && (g[i].f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && reset_token == d.skip(d.len() - 16) && !we_retired(h, a, seq)
        && (exists|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to)) && !contradicts(first_scid(a), bare(g), seq, cid, reset_token))
}

/// Datagram `d` from `to` is a Stateless Reset for the life with the acts `a`.
#[verifier::opaque]
pub open spec fn token_alone(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr) -> bool {
    d.len() >= 21 && exists|i: int| #[trigger] token_at(h, a, d, to, i)
}

/// Every datagram that the acts `a` sent went under an ID that the client had given by them: its first, or one of a frame received.
#[verifier::opaque]
pub open spec fn sent_known(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|n: int, c: Seq<u8>, to: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, to) ==> theirs(frames_in(h, a), a, c)
}

/// The acts `a` have no token in `d` to take for a Stateless Reset, and it is not for want of the frame behind an ID they sent to.
pub open spec fn token_not(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr) -> bool {
    !token_alone(h, a, d, to) && sent_known(h, a)
}

/// The first bytes of `h[at]` name no connection there.
pub open spec fn names_nobody(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    dcid_of(ev_data(h[at])) matches Some(x) ==> forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) ==> x != ls[j].odcid && !issued_id(h, ls[j], x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# If the last 16 bytes of the datagram are identical in value to a
//# stateless reset token, the endpoint MUST enter the draining period
//# and not send any further packets on this connection.
/// Life `l`, there when the turn of `h[at]` began and when it came, and not over: if the datagram is a Stateless Reset for it, that ended it.
#[verifier::opaque]
pub open spec fn reset_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, y: Life, at: int) -> bool {
    until_tick(l, tick_of(h, at)) is Some && !gone_by(l, at) ==> exists|m: int| #[trigger]
        there_by(h, l, at, m) && had_by(l, at, m) && (over_moved(h, cfg, l, y, m, at) || token_not(h, l.acts.take(m), ev_data(h[at]), ev_peer(h[at]))
            || reset_then(l, m, at))
}

/// After its first `m` acts `l` was reset by `h[at]`.
pub open spec fn reset_then(l: Life, m: int, at: int) -> bool {
    exists|e: int| m <= e < l.acts.len() && #[trigger] l.acts[e] == (Act::Reset { at })
}

/// Every datagram of the history that names nobody, by every life.
#[verifier::opaque]
pub open spec fn all_resets_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && names_nobody(h, ls, at)
        ==> unlucky_turn(h, ls, at) || given_to_another(h, ls, at, j) || reset_heard(h, cfg, ls[j], ms[j], at)
}

// ---- the token, by the logs ----------------------------------------------------------------------------------------------

proof fn lemma_sent_log(a: Seq<Act>, n: int) -> (x: int)
    requires
        0 <= n < a.len(),
        a[n] is Sent,
    ensures
        0 <= x < sents(a).len(),
        sents(a)[x] == a[n]->Sent_ps,
    decreases a.len(),
{
    let b = a.drop_last();
    if n == a.len() - 1 {
        sents(a).len() - 1
    } else {
        assert(b[n] == a[n]);
        let x = lemma_sent_log(b, n);
        assert(sents(a)[x] == sents(b)[x]);
        x
    }
}

proof fn lemma_no_times(fs: Seq<Fr>, f: SpecFrame, i: int)
    requires
        0 <= i < fs.len(),
        fs[i].f == f,
    ensures
        times_in(fs, f) > 0,
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_no_times(fs.drop_last(), f, i);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// The connection of slot `s` looks for `t` in what comes from `from`: a path of its has that address, and on each that does the
/// token is one looked for.
pub open spec fn held_at(s: SpecSlot, t: Seq<u8>, from: Addr) -> bool {
    &&& holds_addr(s, from)
    &&& forall|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from ==> s.q.h3s.conn.v_reset_matches_on(t, p)
}

/// The `x`th datagram sent is that of act `n`, and went to the address of the datagram it answers.
proof fn lemma_sent_at(h: Seq<Ev>, a: Seq<Act>, n: int) -> (x: int)
    requires
        0 <= n < a.len(),
        a[n] is Sent,
    ensures
        0 <= x < sents(a).len(),
        x < sent_to(h, a).len(),
        sents(a)[x] == a[n]->Sent_ps,
        sent_to(h, a)[x] == ev_peer(h[a[n]->Sent_at]),
        sents(a).len() == sent_to(h, a).len(),
    decreases a.len(),
{
    let b = a.drop_last();
    crate::path_link::lemma_sent_counts(h, a);
    crate::path_link::lemma_sent_counts(h, b);
    if n == a.len() - 1 {
        sents(a).len() - 1
    } else {
        assert(b[n] == a[n]);
        let x = lemma_sent_at(h, b, n);
        assert(sents(a)[x] == sents(b)[x]);
        assert(sent_to(h, a)[x] == sent_to(h, b)[x]);
        x
    }
}

/// The `x`th datagram sent is that of an act, and went to the address of the datagram that act answers.
proof fn lemma_sent_from(h: Seq<Ev>, a: Seq<Act>, x: int) -> (n: int)
    requires
        0 <= x < sents(a).len(),
    ensures
        0 <= n < a.len(),
        a[n] is Sent,
        x < sent_to(h, a).len(),
        sents(a)[x] == a[n]->Sent_ps,
        sent_to(h, a)[x] == ev_peer(h[a[n]->Sent_at]),
    decreases a.len(),
{
    let b = a.drop_last();
    crate::path_link::lemma_sent_counts(h, a);
    crate::path_link::lemma_sent_counts(h, b);
    if a.last() is Sent && x == sents(a).len() - 1 {
        a.len() - 1
    } else {
        let n = lemma_sent_from(h, b, x);
        assert(a[n] == b[n]);
        assert(sents(a)[x] == sents(b)[x]);
        assert(sent_to(h, a)[x] == sent_to(h, b)[x]);
        n
    }
}

/// What the acts have of the token the connection's logs have, and on the path of the address it was sent to.
#[verifier::spinoff_prover]
proof fn lemma_acts_told(h: Seq<Ev>, a: Seq<Act>, s0: SpecSlot, d: Seq<u8>, to: Addr)
    requires
        slot_path(h, a, s0),
        addrs_apart(s0.addrs),
        bare(frames_in(h, a)) == rx_specs(rx_of(s0.q.h3s.conn.rx_log)),
        sents(a) == sent_log(s0.q),
        quic::rfc_conn::ends_of(s0.q.h3s.conn).cs == first_scid(a),
        token_alone(h, a, d, to),
    ensures
        told_alone(s0.q.h3s.conn, d.skip(d.len() - 16)),
        holds_addr(s0, to),
        forall|p: PathId| #[trigger] s0.addrs.contains_key(p) && s0.addrs[p] == to ==> told_alone_on(s0.q.h3s.conn, d.skip(d.len() - 16), p),
{
    reveal(holds_addr);
    reveal(token_alone);
    let (v, t, fs) = (s0.q.h3s.conn, d.skip(d.len() - 16), frames_in(h, a));
    let (g, out) = (rx_specs(rx_of(v.rx_log)), v.out_log);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    let i = choose|i: int| #[trigger] token_at(h, a, d, to, i);
    let (s, c) = (fs[i].f->NewConnectionId_seq, fs[i].f->NewConnectionId_cid);
    assert(bare(fs)[i] == fs[i].f);
    crate::credit::lemma_out_log(h, a, out);
    let f = SpecFrame::RetireConnectionId(s);
    let outs = frames_out(h, a);
    if quic::rfc_conn::log_frames(out).contains(f) {
        let k = choose|k: int| 0 <= k < bare(outs).len() && bare(outs)[k] == f;
        assert(outs[k].f == f);
        lemma_no_times(outs, f, k);
        assert(false);
    }
    crate::frame_ends::lemma_seqs(fs);
    assert(!told_to_retire(fs, s));
    let n = choose|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, to);
    let x = lemma_sent_log(a, n);
    assert(sent_log(s0.q)[x] == out[x].packets);
    assert(quic::cid_went::gone_under(out, c));
    assert(token_by(g, out, i, s, c, t));
    let y = lemma_sent_at(h, a, n);
    let p0 = out[y].path;
    assert(sent_log(s0.q)[y] == out[y].packets);
    assert(s0.addrs.contains_key(p0) && s0.addrs[p0] == to);
    assert forall|p: PathId| #[trigger] s0.addrs.contains_key(p) && s0.addrs[p] == to implies told_alone_on(v, t, p) by {
        assert(p == p0);
        assert(quic::cid_went::gone_on(out, c, p));
        assert(quic::rfc_resets::reset_by(g, out, i, s, c, t));
    }
}

/// An open connection's life sent under the client's IDs alone.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sent_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot)
    requires
        view_known(h, cfg, l, s),
        slot_sound(s.q),
        s.q.h3s.conn.v_phase_spec() is Open,
    ensures
        sent_known(h, l.acts),
{
    let q = s.q;
    reveal(view_known);
    crate::dropped::lemma_sound_fit(q);
    assert(quictls::api_spec::qs_opens::opens_ready(q)) by {
        reveal(slot_sound);
        quictls::api_spec::qs_opens::lemma_opens_ready(q);
    }
    lemma_slot_facts(h, cfg, l, q);
    assert(quic::rfc_conn::ends_of(q.h3s.conn).cs == first_scid(l.acts)) by {
        reveal(crate::reason_ids::slot_facts);
    }
    crate::credit::lemma_in_log(h, cfg.chains, l, q.log);
    assert(bare(frames_in(h, l.acts)) == rx_specs(rx_of(q.h3s.conn.rx_log))) by {
        reveal(pkts_told);
        quictls::api_spec::qs_credit::lemma_rx_plain(q.h3s.conn.rx_log);
    }
    assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
        reveal(slot_sound);
    }
    lemma_acts_known(h, l.acts, q);
}

/// What the connection's logs have of the IDs it sent under, the acts have.
#[verifier::spinoff_prover]
proof fn lemma_acts_known(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        bare(frames_in(h, a)) == rx_specs(rx_of(q.h3s.conn.rx_log)),
        sents(a) == sent_log(q),
        quic::rfc_conn::ends_of(q.h3s.conn).cs == first_scid(a),
        quic::api::conn::conn_inv(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        sent_known(h, a),
{
    reveal(sent_known);
    let (v, fs) = (q.h3s.conn, frames_in(h, a));
    let (g, out) = (rx_specs(rx_of(v.rx_log)), v.out_log);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    quic::rfc_resets::lemma_sent_given(v);
    assert forall|n: int, c: Seq<u8>, to: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, to) implies theirs(fs, a, c) by {
        let x = lemma_sent_log(a, n);
        assert(sent_log(q)[x] == out[x].packets);
        assert(out[x].packets.len() > 0 && out[x].packets[0].dcid == c);
        if c != first_scid(a) {
            let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches SpecFrame::NewConnectionId { cid, .. } && cid == c);
            assert(bare(fs)[i] == fs[i].f);
        }
    }
}

/// An open connection whose life the datagram is a reset for has registered the token.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_token_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, d: Seq<u8>, to: Addr)
    requires
        slot_path(h, l.acts, s),
        addrs_apart(s.addrs),
        view_known(h, cfg, l, s),
        slot_sound(s.q),
        s.q.h3s.conn.v_phase_spec() is Open,
        s.q.v_conn_spec().v_tokens_in_sync(),
        token_alone(h, l.acts, d, to),
    ensures
        held_token(s.q, d.skip(d.len() - 16)),
        held_at(s, d.skip(d.len() - 16), to),
{
    let q = s.q;
    reveal(view_known);
    crate::dropped::lemma_sound_fit(q);
    assert(quictls::api_spec::qs_opens::opens_ready(q)) by {
        reveal(slot_sound);
        quictls::api_spec::qs_opens::lemma_opens_ready(q);
    }
    lemma_slot_facts(h, cfg, l, q);
    assert(quic::rfc_conn::ends_of(q.h3s.conn).cs == first_scid(l.acts)) by {
        reveal(crate::reason_ids::slot_facts);
    }
    crate::credit::lemma_in_log(h, cfg.chains, l, q.log);
    assert(bare(frames_in(h, l.acts)) == rx_specs(rx_of(q.h3s.conn.rx_log))) by {
        reveal(pkts_told);
        quictls::api_spec::qs_credit::lemma_rx_plain(q.h3s.conn.rx_log);
    }
    lemma_acts_told(h, l.acts, s, d, to);
    assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
        reveal(slot_sound);
    }
    let t = d.skip(d.len() - 16);
    quic::rfc_resets::lemma_told_matches(q.h3s.conn, t);
    lemma_match_held(q, t);
    assert forall|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == to implies q.h3s.conn.v_reset_matches_on(t, p) by {
        quic::rfc_resets::lemma_told_matches_on(q.h3s.conn, t, p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_match_held(q: SpecQuicServer, t: Seq<u8>)
    requires
        q.v_conn_spec().v_tokens_in_sync(),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_reset_matches(t),
    ensures
        held_token(q, t),
{
    let v = q.v_conn_spec();
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches(v, t);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tokens_in_sync(v);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(v);
    let e = v.cids.peer_cids.entries();
    let k = choose|k: int| 0 <= k < e.len() && (#[trigger] e[k]).4 != 0 && quic::cid::tok_is(e[k].2, t);
    let x = e[k].2->0;
    assert(x@ == t);
    assert(v.cids.tokens_registered.contains(x));
}

// ---- the unit ------------------------------------------------------------------------------------------------------------

/// A life for which a datagram from `to` is a Stateless Reset sent there. Apart from `lemma_token_addr`, which is at the cap with it
/// in the whole crate.
#[verifier::spinoff_prover]
proof fn lemma_token_went(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, to: Addr) -> (n: int)
    requires
        token_alone(h, a, d, to),
    ensures
        0 <= n < a.len(),
        a[n] is Sent,
        ev_peer(h[a[n]->Sent_at]) == to,
{
    reveal(token_alone);
    let i = choose|i: int| #[trigger] token_at(h, a, d, to, i);
    let cid = frames_in(h, a)[i].f->NewConnectionId_cid;
    choose|n: int| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], cid, to)
}

/// An address that the life of a slot sent to is one of the slot's paths'.
#[verifier::spinoff_prover]
proof fn lemma_slot_sent(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId, n: int)
    requires
        crate::amps::amps_told(h, s, w),
        w.who.contains_key(c),
        0 <= n < w.ls[w.who[c]].acts.len(),
        w.ls[w.who[c]].acts[n] is Sent,
    ensures
        !crate::amps::addr_free(s.slots[c].addrs, ev_peer(h[w.ls[w.who[c]].acts[n]->Sent_at])),
{
    assert(crate::amps::slot_amp(h, s, w, c)) by {
        reveal(crate::amps::amps_told);
    }
    crate::amps::lemma_sent_holds(h, w.owner, w.who[c], s.hist.len() as int, w.ls[w.who[c]].acts, s.slots[c].q, s.slots[c].addrs, n);
}

/// A datagram that is a Stateless Reset for a life, by the address it came from, came from an address of one of its connection's paths.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_token_addr(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, d: Seq<u8>, to: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, d, to),
    ensures
        holds_addr(run[k].slots[c], to),
        k < units.len() && units[k] is Datagram && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open && d.len() >= 16 ==> takes_token(run[k].slots[c], d, to),
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_token_went_to(h, cfg, run, units, k, c, j, d, to);
    if k < units.len() && units[k] is Datagram && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open && d.len() >= 16 {
        lemma_token_takes(h, cfg, run, units, k, c, j, d, to);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_token_went_to(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, d: Seq<u8>, to: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, d, to),
    ensures
        holds_addr(run[k].slots[c], to),
{
    let (s, w) = (run[k], led_of(run, units, k).0);
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    let n = lemma_token_went(h, w.ls[j].acts, d, to);
    lemma_slot_sent(h, s, w, c, n);
    reveal(holds_addr);
}


/// What `lemma_token_held` asks of an open connection, at a view.
#[verifier::spinoff_prover]
proof fn lemma_known_and_placed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].slots.contains_key(c),
    ensures
        ({
            let l = led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]];
            &&& view_known(h, cfg, l, run[k].slots[c])
            &&& slot_path(h, l.acts, run[k].slots[c])
            &&& addrs_apart(run[k].slots[c].addrs)
            &&& slot_sound(run[k].slots[c].q)
            &&& run[k].slots[c].q.v_conn_spec().v_tokens_in_sync()
        }),
{
    hide(server_ok_run);
    let s = run[k];
    assert(unit_ok(s, units[k], run[k + 1]) && unit_turn(s, units[k]));
    assert(slot_sound(s.slots[c].q) && s.slots[c].q.v_conn_spec().v_tokens_in_sync()) by {
        reveal(slots_sound);
        reveal(tokens_synced);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    lemma_view_known(h, cfg, run, units, k, c);
    crate::path_link::lemma_slot_paths(h, cfg, run, units, k, c);
}

/// ... and, open, its connection takes the token from there, so the table's `Reset` for it is the shell's (`shell_route`).
#[verifier::spinoff_prover]
proof fn lemma_token_takes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, d: Seq<u8>, to: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, d, to),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        d.len() >= 16,
    ensures
        takes_token(run[k].slots[c], d, to),
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_known_and_placed(h, cfg, run, units, k, c);
    lemma_token_held(h, cfg, led_of(run, units, k).0.ls[j], run[k].slots[c], d, to);
    lemma_held_takes(run[k].slots[c], d, to);
}

/// What `held_at` looks for, the slot takes.
pub(crate) proof fn lemma_held_takes(s: SpecSlot, d: Seq<u8>, from: Addr)
    requires
        d.len() >= 16,
        held_at(s, d.skip(d.len() - 16), from),
    ensures
        takes_token(s, d, from),
{
    reveal(takes_token);
    reveal(holds_addr);
    let p = choose|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from;
    assert(d.skip(d.len() - 16) =~= d.subrange(d.len() - 16, d.len() as int));
    assert(s.q.h3s.conn.v_reset_matches_on(d.skip(d.len() - 16), p));
}

/// A datagram whose ID the table leads nowhere is not routed by it to a connection by ID.
pub(crate) proof fn lemma_nobody_route(s: SpecServer, d: Seq<u8>)
    requires
        dcid_of(d) matches Some(x) ==> find_key(s.route.cids, x) is None,
    ensures
        !(route_spec(s.route, d) is Existing),
{
}

/// Some slot that takes `d` from `from` is the first to.
proof fn lemma_first_exists(s: SpecServer, d: Seq<u8>, from: Addr, c: ConnId) -> (i: ConnId)
    requires
        taker(s, d, from, c),
    ensures
        first_taker(s, d, from, i),
    decreases c,
{
    if exists|x: ConnId| x < c && #[trigger] taker(s, d, from, x) {
        let x = choose|x: ConnId| x < c && #[trigger] taker(s, d, from, x);
        lemma_first_exists(s, d, from, x)
    } else {
        c
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// A datagram that names no connection ID of ours and that some connection takes goes to one that takes it as its Stateless Reset.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_token_goes(s: SpecServer, d: Seq<u8>, from: Addr, c: ConnId) -> (i: ConnId)
    requires
        !(route_spec(s.route, d) is Existing),
        tokens_tied(s),
        d.len() >= 21,
        taker(s, d, from, c),
    ensures
        shell_route(s, d, from) == SpecRoute::Reset(i),
        taker(s, d, from, i),
{
    if let SpecRoute::Reset(t) = route_spec(s.route, d) {
        crate::token_table::lemma_reset_held(s, d, t);
        assert(s.slots.contains_key(t));
        if takes_token(s.slots[t], d, from) {
            return t;
        }
    }
    let i = lemma_first_exists(s, d, from, c);
    reveal(crate::theorem::token_owner);
    let x = choose|x: ConnId| first_taker(s, d, from, x);
    assert(x == i) by {
        if x < i {
            assert(!taker(s, d, from, x));
        }
        if i < x {
            assert(!taker(s, d, from, i));
        }
    }
    i
}

/// And drains it, with no close from either side.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reset_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, now: u64)
    requires
        unit_ok(old, u, new),
        u is Datagram,
        shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Reset(c),
        holds_addr(old.slots[c], u->Datagram_from),
        old.slots.contains_key(c),
        slot_sound(old.slots[c].q),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        held_at(old.slots[c], u->Datagram_d.skip(u->Datagram_d.len() - 16), u->Datagram_from),
        u->Datagram_d.len() >= 21,
    ensures
        new.slots.contains_key(c),
        reset_now(Some(old.slots[c].q), new.slots[c].q, ev_data(new.hist[old.hist.len() as int])),
        new.hist.len() == old.hist.len() + 1 && new.hist.last() is Recv,
{
    let (d, from, t, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, t, rnd, new));
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let tail = d.subrange(d.len() - 16, d.len() as int);
    assert(d.skip(d.len() - 16) =~= tail);
    let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, t, q, ev) && reset_on_path(old.slots[c], from, tail, t, q, ev);
    let path = choose|path: PathId| #[trigger] old.slots[c].addrs.contains_key(path) && old.slots[c].addrs[path] == from
        && quictls::api::qs_reset_at(p, tail, path, t, q, ev);
    assert(quic::api::conn::conn_inv(p.h3s.conn)) by {
        reveal(slot_sound);
    }
    quictls::resets::lemma_reset_quiet(p, tail, path, t, q, ev);
}

/// So the life has the act.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_reset_act(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId, j: int)
    requires
        world_ok(old, r.0),
        world_ok(new, led_next(old, u, new, p, r).0),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        sends_new(old, new, r.0, led_next(old, u, new, p, r).0),
        u is Datagram,
        r.0.who.contains_key(c) && r.0.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        reset_now(Some(old.slots[c].q), new.slots[c].q, ev_data(new.hist[old.hist.len() as int])),
        new.hist.len() == old.hist.len() + 1 && new.hist.last() is Recv,
    ensures
        reset_then(led_next(old, u, new, p, r).0.ls[j], r.0.ls[j].acts.len() as int, old.hist.len() as int),
{
    let (w, w2, m) = (r.0, led_next(old, u, new, p, r).0, moved_next(old, u, new, r.0));
    let z = acts_next(old, u, new, w);
    assert(z.ls.len() == w2.ls.len() && z.who == w2.who && z.ls[j].acts == w2.ls[j].acts) by {
        reveal(led_next);
    }
    assert(z == said_next(old, u, new, m) && z.who == m.who) by {
        reveal(acts_next);
    }
    assert(w2.who.dom().contains(c));
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    assert(led(m, j));
    let d = leader(m, j);
    assert(w2.who.contains_key(d) && w2.who[d] == j);
    assert(d == c);
    let at = old.hist.len() as int;
    assert(taken_up(old, u, new) == Some((at, ev_data(new.hist[at]))));
    let x = said_acts(conn_in(old, c), new.slots[c].q, m.ls[j].acts, Some((at, ev_data(new.hist[at]))));
    assert(x == seq![Act::Reset { at }]);
    let (a, b) = (m.ls[j].acts, w2.ls[j].acts);
    assert(b == a + x);
    let e = b.len() - 1;
    assert(b[e] == x[0]);
    assert(life_grows(w.ls[j], w2.ls[j]));
    if e < w.ls[j].acts.len() {
        lemma_no_reset_yet(old, w, w2.ls[j], j, e, at);
    }
}

/// So has one told of another's datagram (`Unit::Told`), at the place of the datagram the history ends in.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_told_act(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId, j: int)
    requires
        world_ok(old, r.0),
        world_ok(new, led_next(old, u, new, p, r).0),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        sends_new(old, new, r.0, led_next(old, u, new, p, r).0),
        u is Told,
        r.0.who.contains_key(c) && r.0.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.hist.len() > 0 && old.hist.last() is Recv,
        reset_now(Some(old.slots[c].q), new.slots[c].q, ev_data(old.hist.last())),
    ensures
        reset_then(led_next(old, u, new, p, r).0.ls[j], r.0.ls[j].acts.len() as int, old.hist.len() - 1),
{
    let (w, w2, m) = (r.0, led_next(old, u, new, p, r).0, moved_next(old, u, new, r.0));
    let z = acts_next(old, u, new, w);
    assert(z.ls.len() == w2.ls.len() && z.who == w2.who && z.ls[j].acts == w2.ls[j].acts) by {
        reveal(led_next);
    }
    assert(z == said_next(old, u, new, m) && z.who == m.who) by {
        reveal(acts_next);
    }
    assert(m.who.contains_key(c) && m.who[c] == j && m.ls[j].acts.len() >= w.ls[j].acts.len()) by {
        reveal(moved_next);
    }
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    assert(led(m, j));
    let d = leader(m, j);
    assert(w2.who.contains_key(d) && w2.who[d] == j);
    assert(d == c);
    let at = old.hist.len() - 1;
    assert(taken_up(old, u, new) == Some((at, ev_data(old.hist.last()))));
    let x = said_acts(conn_in(old, c), new.slots[c].q, m.ls[j].acts, Some((at, ev_data(old.hist.last()))));
    assert(x == seq![Act::Reset { at }]);
    let (a, b) = (m.ls[j].acts, w2.ls[j].acts);
    assert(b == a + x);
    let e = b.len() - 1;
    assert(b[e] == x[0]);
}

/// An act by `h[at]` is none of those before it.
proof fn lemma_no_reset_yet(old: SpecServer, w: World, l: Life, j: int, e: int, at: int)
    requires
        world_ok(old, w),
        at == old.hist.len(),
        0 <= j < w.ls.len(),
        life_grows(w.ls[j], l),
        0 <= e < w.ls[j].acts.len(),
        l.acts[e] == (Act::Reset { at }),
    ensures
        false,
{
    let a = w.ls[j].acts;
    assert(l.acts.take(a.len() as int)[e] == a[e]);
    assert(owns(old.hist, w.owner, w.ls[j], j));
    assert(takes(a[e], at));
}

// ---- one datagram --------------------------------------------------------------------------------------------------------

#[verifier::spinoff_prover]
proof fn lemma_there_by(h: Seq<Ev>, l: Life, z: Life, at: int)
    requires
        life_grows(l, z),
        at_read(h, z, at).is_prefix_of(l.acts),
        forall|i: int| at_read(h, z, at).len() <= i < l.acts.len() ==> !is_rx(#[trigger] l.acts[i]) && !(l.acts[i] is Tick),
    ensures
        there_by(h, z, at, l.acts.len() as int),
        z.acts.take(l.acts.len() as int) == l.acts,
{
    hide(at_read);
    assert(z.acts.take(l.acts.len() as int) =~= l.acts);
    assert forall|i: int| at_read(h, z, at).len() <= i < l.acts.len() implies !is_rx(#[trigger] z.acts[i]) && !(z.acts[i] is Tick) by {
        assert(z.acts[i] == l.acts[i]);
    }
}

/// The slot that leads life `j` when unit `k` takes the datagram up.
#[verifier::spinoff_prover]
proof fn lemma_slot_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
        !gone_by(ls[j], at),
    ensures
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots.contains_key(c),
        0 <= j < led_of(run, units, k).0.ls.len(),
        !over(led_of(run, units, k).0.ls[j]),
        life_grows(led_of(run, units, k).0.ls[j], ls[j]),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let r = crate::reaches::lemma_datagram_turn(h, cfg, run, units, k);
    lemma_led_step(h, cfg, run, units, k);
    crate::named::lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    crate::reaches::lemma_led_there(s, w, h, ls, j, r - 1)
}

/// The slot that leads life `j` when unit `k` takes the datagram up, and its acts then.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_there_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, j: int, at: int) -> (c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        ticks_ok(h, ls[j]),
        until_tick(ls[j], tick_of(h, at)) is Some,
        !gone_by(ls[j], at),
    ensures
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots.contains_key(c),
        0 <= j < led_of(run, units, k).0.ls.len(),
        there_by(h, ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        had_by(ls[j], at, led_of(run, units, k).0.ls[j].acts.len() as int),
        ls[j].acts.take(led_of(run, units, k).0.ls[j].acts.len() as int) == led_of(run, units, k).0.ls[j].acts,
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let c = lemma_slot_then(h, cfg, run, units, ls, k, j, at);
    lemma_as_read(h, cfg, run, units, ls, k, j);
    lemma_there_by(h, w.ls[j], ls[j], at);
    assert(had_by(ls[j], at, w.ls[j].acts.len() as int)) by {
        lemma_led_step(h, cfg, run, units, k);
        crate::named::lemma_later(h, cfg, run, units, k, units.len() as int);
        reveal(lives_are);
        crate::tokens_here::lemma_had(run[k], w, h, ls, j);
    }
    c
}

#[verifier::spinoff_prover]
proof fn lemma_all_grow(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
    ensures
        grows(led_of(run, units, k).0.ls, ls),
{
    hide(server_ok_run);
    crate::named::lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    reveal(crate::named::later);
}

/// Every life's clock reads are the history's (`lives::ticks_ok`), under one name: unfolded under the quantifier it takes its users past the solver's limit.
#[verifier::opaque]
pub open spec fn all_ticked(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j])
}

/// A connection that takes `d` from `from` was given its token with an ID sent to there, before the datagram came.
#[verifier::spinoff_prover]
proof fn lemma_slot_given(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, s: SpecSlot, d: Seq<u8>, from: Addr, at: int)
    requires
        view_known(h, cfg, l, s),
        slot_sound(s.q),
        slot_path(h, l.acts, s),
        addrs_apart(s.addrs),
        takes_token(s, d, from),
        d.len() >= 21,
        d == ev_data(h[at]),
        from == ev_peer(h[at]),
        had_by(z, at, l.acts.len() as int),
        z.acts.take(l.acts.len() as int) == l.acts,
    ensures
        exists|n: int, f: int| #[trigger] token_given_at(h, z, at, n, f),
{
    let (q, v, a) = (s.q, s.q.h3s.conn, l.acts);
    let t = d.subrange(d.len() - 16, d.len() as int);
    assert(t =~= d.skip(d.len() - 16));
    reveal(takes_token);
    let p = choose|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from && v.v_reset_matches_on(t, p);
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(slot_sound);
    }
    assert(quic::rfc_tokens::tokens_given(v) && v.cids.peer_cids.wf() && quic::rfc_resets::used_sent(v));
    let (i, j, sq, c) = quic::rfc_tokens::lemma_held_given_on(v, t, p);
    reveal(view_known);
    assert(pkts_told(q)) by {
        reveal(crate::why_run::led_ok);
    }
    crate::credit::lemma_in_log(h, cfg.chains, l, q.log);
    reveal(pkts_told);
    reveal(told_by);
    crate::credit::lemma_pkts_norm(raw(h, a));
    crate::credit::lemma_pkts_norm(q.log);
    let ps = rx_pkts(v);
    assert(ps[i] == v.rx_log[i].p);
    let g = quictls::drawn::lemma_frame_in(ps, i, j);
    let fs = frames_in(h, a);
    assert(bare(fs)[g] == fs[g].f);
    let x = crate::answers::lemma_frame_from(h, a, g);
    // the datagram that went under the ID on a path of the address
    let out = v.out_log;
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    let y = choose|y: int| 0 <= y < out.len() && (#[trigger] out[y]).packets.len() > 0 && out[y].packets[0].dcid == c && out[y].path % 16 == p % 16;
    assert(sent_log(q)[y] == out[y].packets);
    let p0 = out[y].path;
    assert(s.addrs.contains_key(p0) && sent_to(h, a)[y] == s.addrs[p0]);
    assert(p0 == p) by {
        assert(p0 < quic::path::MAX_PATHS && p < quic::path::MAX_PATHS);
    }
    let m = lemma_sent_from(h, a, y);
    assert(sent_with(h, a[m], c, from));
    assert(z.acts.take(a.len() as int)[x.0] == a[x.0]);
    assert(z.acts.take(a.len() as int)[m] == a[m]);
    assert(token_given_at(h, z, at, x.0, x.1));
}

/// Slot `s` looks for the last bytes of `d` on path `p`, which is `from`'s or free, and each datagram it sent is on a path with its address.
#[verifier::opaque]
pub open spec fn path_held(h: Seq<Ev>, a: Seq<Act>, s: SpecSlot, d: Seq<u8>, from: Addr, p: PathId) -> bool {
    &&& d.len() >= 21
    &&& slot_sound(s.q)
    &&& slot_path(h, a, s)
    &&& addrs_apart(s.addrs)
    &&& s.q.h3s.conn.v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), p)
    &&& p < quic::path::MAX_PATHS
    &&& s.addrs.contains_key(p) ==> s.addrs[p] == from
    &&& !s.addrs.contains_key(p) ==> forall|q: PathId| #[trigger] s.addrs.contains_key(q) ==> s.addrs[q] != from
}

/// The facts of `path_held`, put under its name where nothing else is in scope.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_path_hold(h: Seq<Ev>, a: Seq<Act>, s: SpecSlot, d: Seq<u8>, from: Addr, p: PathId)
    requires
        d.len() >= 21,
        slot_sound(s.q),
        slot_path(h, a, s),
        addrs_apart(s.addrs),
        s.q.h3s.conn.v_reset_matches_on(d.subrange(d.len() - 16, d.len() as int), p),
        p < quic::path::MAX_PATHS,
        s.addrs.contains_key(p) ==> s.addrs[p] == from,
        !s.addrs.contains_key(p) ==> forall|q: PathId| #[trigger] s.addrs.contains_key(q) ==> s.addrs[q] != from,
    ensures
        path_held(h, a, s, d, from, p),
{
    reveal(path_held);
}

/// ... so it takes `d` from `from` as a reset.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_path_takes(h: Seq<Ev>, a: Seq<Act>, s: SpecSlot, d: Seq<u8>, from: Addr, p: PathId)
    requires
        path_held(h, a, s, d, from, p),
    ensures
        takes_token(s, d, from),
        d.len() >= 21,
{
    reveal(path_held);
    let v = s.q.h3s.conn;
    let t = d.subrange(d.len() - 16, d.len() as int);
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(slot_sound);
    }
    assert(quic::rfc_tokens::tokens_given(v) && v.cids.peer_cids.wf() && quic::rfc_resets::used_sent(v));
    let (i, j, sq, c) = quic::rfc_tokens::lemma_held_given_on(v, t, p);
    let out = v.out_log;
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    let y = choose|y: int| 0 <= y < out.len() && (#[trigger] out[y]).packets.len() > 0 && out[y].packets[0].dcid == c && out[y].path % 16 == p % 16;
    let p0 = out[y].path;
    assert(s.addrs.contains_key(p0));
    assert(p0 == p) by {
        assert(p0 < quic::path::MAX_PATHS && p < quic::path::MAX_PATHS);
    }
    reveal(takes_token);
}

/// The life of a slot that takes the datagram was given its token with an ID sent to the address it came from.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_taker_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        at == run[k].hist.len(),
        at < h.len(),
        run[k].slots.contains_key(c),
        takes_token(run[k].slots[c], ev_data(h[at]), ev_peer(h[at])),
        ev_data(h[at]).len() >= 21,
    ensures
        ({
            let i = led_of(run, units, k).0.who[c];
            &&& led_of(run, units, k).0.who.contains_key(c)
            &&& 0 <= i < ls.len()
            &&& exists|n: int, f: int| #[trigger] token_given_at(h, ls[i], at, n, f)
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    assert(unit_ok(s, units[k], run[k + 1]) && unit_turn(s, units[k]));
    assert(slot_sound(s.slots[c].q)) by {
        reveal(slots_sound);
    }
    lemma_view_known(h, cfg, run, units, k, c);
    crate::path_link::lemma_slot_paths(h, cfg, run, units, k, c);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    crate::named::lemma_later(h, cfg, run, units, k, units.len() as int);
    reveal(lives_are);
    let i = w.who[c];
    lemma_all_grow(h, cfg, run, units, ls, k);
    reveal(all_ticked);
    assert(!over(w.ls[i]));
    crate::tokens_here::lemma_had(s, w, h, ls, i);
    assert(ls[i].acts.take(w.ls[i].acts.len() as int) == w.ls[i].acts);
    lemma_slot_given(h, cfg, w.ls[i], ls[i], s.slots[c], ev_data(h[at]), ev_peer(h[at]), at);
}

/// The connection takes it: it is the first that does, or the client gave the token to another connection too.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_owner_or_twice(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        at == run[k].hist.len(),
        at < h.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        takes_token(run[k].slots[c], ev_data(h[at]), ev_peer(h[at])),
        ev_data(h[at]).len() >= 21,
    ensures
        token_owner(run[k], ev_data(h[at]), ev_peer(h[at])) == Some(c) || given_to_another(h, ls, at, j),
{
    hide(server_ok_run);
    let (s, d, from) = (run[k], ev_data(h[at]), ev_peer(h[at]));
    let i = lemma_first_exists(s, d, from, c);
    assert(token_owner(s, d, from) == Some(i)) by {
        reveal(crate::theorem::token_owner);
        let t = choose|t: ConnId| first_taker(s, d, from, t);
        assert(!taker(s, d, from, t) || !(i < t));
        assert(!taker(s, d, from, i) || !(t < i));
    }
    if i != c {
        lemma_taker_given(h, cfg, run, units, ls, k, i, at);
        let w = led_of(run, units, k).0;
        crate::wrote::lemma_led_heard(h, cfg, run, units, k);
        assert(w.who.contains_key(c));
        assert(w.who[i] != j);
        let (n, f) = choose|n: int, f: int| #[trigger] token_given_at(h, ls[w.who[i]], at, n, f);
        assert(token_given_at(h, ls[w.who[i]], at, n, f));
    }
}

/// Another slot than `c`'s takes it: its client gave the token too, so it was given to a life that is not `c`'s.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_other_takes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, i: ConnId, c: ConnId,
    j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        at == run[k].hist.len(),
        at < h.len(),
        i != c,
        run[k].slots.contains_key(i),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        takes_token(run[k].slots[i], ev_data(h[at]), ev_peer(h[at])),
        ev_data(h[at]).len() >= 21,
    ensures
        given_to_another(h, ls, at, j),
{
    hide(server_ok_run);
    lemma_taker_given(h, cfg, run, units, ls, k, i, at);
    let w = led_of(run, units, k).0;
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    assert(w.who.contains_key(c));
    assert(w.who[i] != j);
    let (n, f) = choose|n: int, f: int| #[trigger] token_given_at(h, ls[w.who[i]], at, n, f);
    assert(token_given_at(h, ls[w.who[i]], at, n, f));
}

/// The connection takes it: the datagram goes to it, or to another whose client gave the token too, for the same address.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_goes_or_twice(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        at == run[k].hist.len(),
        at < h.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        takes_token(run[k].slots[c], ev_data(h[at]), ev_peer(h[at])),
        ev_data(h[at]).len() >= 21,
        !(route_spec(run[k].route, ev_data(h[at])) is Existing),
    ensures
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) == SpecRoute::Reset(c) || given_to_another(h, ls, at, j),
{
    hide(server_ok_run);
    let (s, d, from) = (run[k], ev_data(h[at]), ev_peer(h[at]));
    assert(tokens_tied(s)) by {
        assert(k < run.len()) by {
            reveal(server_ok_run);
        }
        crate::token_table::lemma_tokens_tied(h, cfg, run, units, k);
    }
    let i = lemma_token_goes(s, d, from, c);
    if i != c {
        lemma_taker_given(h, cfg, run, units, ls, k, i, at);
        let w = led_of(run, units, k).0;
        crate::wrote::lemma_led_heard(h, cfg, run, units, k);
        assert(w.who.contains_key(c));
        assert(w.who[i] != j);
        let (n, f) = choose|n: int, f: int| #[trigger] token_given_at(h, ls[w.who[i]], at, n, f);
        assert(token_given_at(h, ls[w.who[i]], at, n, f));
    }
}

/// The unit that took it up reset the life: at its end.
#[verifier::spinoff_prover]
proof fn lemma_reset_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        units[k]->Datagram_d.len() >= 21,
        run[k].slots.contains_key(c),
        slot_sound(run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        held_at(run[k].slots[c], units[k]->Datagram_d.skip(units[k]->Datagram_d.len() - 16), units[k]->Datagram_from),
        shell_route(run[k], units[k]->Datagram_d, units[k]->Datagram_from) == SpecRoute::Reset(c),
        holds_addr(run[k].slots[c], units[k]->Datagram_from),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
        reset_then(led_of(run, units, k + 1).0.ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, run[k].hist.len() as int),
{
    hide(server_ok_run);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, p) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    lemma_led_step(h, cfg, run, units, k);
    lemma_reset_unit(old, u, new, c, u->Datagram_now);
    assert(r2 == led_next(old, u, new, p, r));
    lemma_reset_act(old, u, new, p, r, c, j);
}

/// The unit that took it up reset the life.
#[verifier::spinoff_prover]
proof fn lemma_reset_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        units[k]->Datagram_d.len() >= 21,
        run[k].slots.contains_key(c),
        slot_sound(run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        held_at(run[k].slots[c], units[k]->Datagram_d.skip(units[k]->Datagram_d.len() - 16), units[k]->Datagram_from),
        shell_route(run[k], units[k]->Datagram_d, units[k]->Datagram_from) == SpecRoute::Reset(c),
        holds_addr(run[k].slots[c], units[k]->Datagram_from),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, run[k].hist.len() as int),
{
    hide(server_ok_run);
    lemma_reset_step(h, cfg, run, units, k, c, j);
    lemma_lives_then(h, cfg, run, units, ls, k + 1, j);
    lemma_then_on(led_of(run, units, k + 1).0.ls[j], ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, run[k].hist.len() as int);
}

pub(crate) proof fn lemma_then_on(l: Life, z: Life, m: int, at: int)
    requires
        life_grows(l, z),
        0 <= m,
        reset_then(l, m, at),
    ensures
        reset_then(z, m, at),
{
    let e = choose|e: int| m <= e < l.acts.len() && #[trigger] l.acts[e] == (Act::Reset { at });
    assert(z.acts.take(l.acts.len() as int)[e] == l.acts[e]);
    assert(z.acts[e] == (Act::Reset { at }));
}

/// The names of the table are those of the lives there.
#[verifier::spinoff_prover]
proof fn lemma_unowned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        names_nobody(h, ls, at),
    ensures
        dcid_of(ev_data(h[at])) matches Some(x) ==> find_key(run[k].route.cids, x) is None,
{
    hide(server_ok_run);
    if let Some(x) = dcid_of(ev_data(h[at])) {
        if let Some(b) = find_key(run[k].route.cids, x) {
            crate::answers::lemma_named_slot(h, cfg, run, units, ls, k, b, x);
        }
    }
}

/// The connection was open, and the datagram a reset for it.
#[verifier::spinoff_prover]
proof fn lemma_open_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        all_ticked(h, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        at == run[k].hist.len(),
        at < h.len(),
        units[k]->Datagram_d == ev_data(h[at]),
        units[k]->Datagram_from == ev_peer(h[at]),
        names_nobody(h, ls, at),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        0 <= j < led_of(run, units, k).0.ls.len(),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        token_alone(h, led_of(run, units, k).0.ls[j].acts, ev_data(h[at]), ev_peer(h[at])),
    ensures
        given_to_another(h, ls, at, j) || reset_then(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int, at),
{
    hide(server_ok_run);
    let (s, d) = (run[k], ev_data(h[at]));
    let q = s.slots[c].q;
    assert(unit_ok(s, units[k], run[k + 1]) && unit_turn(s, units[k]));
    assert(slot_sound(q) && q.v_conn_spec().v_tokens_in_sync()) by {
        reveal(slots_sound);
        reveal(tokens_synced);
    }
    lemma_view_known(h, cfg, run, units, k, c);
    crate::path_link::lemma_slot_paths(h, cfg, run, units, k, c);
    lemma_token_held(h, cfg, led_of(run, units, k).0.ls[j], s.slots[c], d, ev_peer(h[at]));
    assert(d.len() >= 21) by {
        reveal(token_alone);
    }
    lemma_unowned(h, cfg, run, units, ls, k, at);
    lemma_nobody_route(s, d);
    lemma_held_takes(s.slots[c], d, ev_peer(h[at]));
    lemma_goes_or_twice(h, cfg, run, units, ls, k, c, j, at);
    if !given_to_another(h, ls, at, j) {
        lemma_token_addr(h, cfg, run, units, k, c, j, d, ev_peer(h[at]));
        lemma_reset_led(h, cfg, run, units, ls, k, c, j);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_match(q: SpecQuicServer, t: Seq<u8>)
    requires
        q.v_conn_spec().v_tokens_in_sync(),
        held_token(q, t),
    ensures
        q.h3s.conn.v_reset_matches(t),
{
    let v = q.v_conn_spec();
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_reset_matches(v, t);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tokens_in_sync(v);
}

/// `lemma_sent_known` of the life that an open slot leads when unit `k` takes its datagram up.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_known_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.is_prefix_of(h),
        run[k].cfg == cfg,
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        sent_known(h, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
{
    hide(server_ok_run);
    let s = run[k];
    assert(unit_ok(s, units[k], run[k + 1]) && unit_turn(s, units[k]));
    assert(slot_sound(s.slots[c].q) && s.slots[c].q.v_conn_spec().v_tokens_in_sync()) by {
        reveal(slots_sound);
        reveal(tokens_synced);
    }
    lemma_view_known(h, cfg, run, units, k, c);
    lemma_sent_known(h, cfg, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], s.slots[c]);
}

/// One datagram, one life.
#[verifier::spinoff_prover]
proof fn lemma_one_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= j < ls.len(),
        names_nobody(h, ls, at),
    ensures
        unlucky_turn(h, ls, at) || given_to_another(h, ls, at, j) || reset_heard(h, cfg, ls[j], whole(run, units, ls)[j], at),
{
    hide(server_ok_run);
    assert(all_ticked(h, ls)) by {
        reveal(all_ticked);
    }
    let k = lemma_added(h, cfg, run, units, at);
    let (s, u) = (run[k], units[k]);
    assert(s.hist.is_prefix_of(h));
    if u is Dropped {
        let r = crate::unlucky::lemma_dropped_unlucky(h, cfg, run, units, ls, k, at);
        assert(unlucky(h, ls, r));
        return;
    }
    if until_tick(ls[j], tick_of(h, at)) is Some && !gone_by(ls[j], at) {
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        let c = lemma_there_then(h, cfg, run, units, ls, k, j, at);
        let m = led_of(run, units, k).0.ls[j].acts.len() as int;
        if !(s.slots[c].q.h3s.conn.v_phase_spec() is Open) {
            crate::moved_over::lemma_over_moved(h, cfg, run, units, ls, k, c, j);
        } else if token_alone(h, ls[j].acts.take(m), ev_data(h[at]), ev_peer(h[at])) {
            lemma_open_reset(h, cfg, run, units, ls, k, c, j, at);
        } else {
            lemma_known_at(h, cfg, run, units, k, c);
        }
        assert(there_by(h, ls[j], at, m));
    }
    reveal(reset_heard);
}

/// Every one.
#[verifier::spinoff_prover]
pub proof fn lemma_all_resets_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
    ensures
        all_resets_heard(h, cfg, ls, whole(run, units, ls)),
{
    hide(server_ok_run);
    reveal(all_resets_heard);
    assert forall|at: int, j: int| #![trigger h[at], ls[j]] 1 <= at < h.len() && h[at] is Recv && 0 <= j < ls.len() && names_nobody(h, ls, at) implies unlucky_turn(
        h, ls, at) || given_to_another(h, ls, at, j) || reset_heard(h, cfg, ls[j], whole(run, units, ls)[j], at) by {
        lemma_one_reset(h, cfg, run, units, ls, at, j);
    }
}

} // verus!
