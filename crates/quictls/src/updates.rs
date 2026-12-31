//! RFC 9001 §6.1, §6.2 over a connection's life: what every `QuicServerApi` step but `transmit` does to the generation of its 1-RTT
//! keys, open or not (`kp_went`): nothing, or one update that the client began in the datagram given.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::*;
use crate::api_spec::qs_view::*;
use crate::api_spec::qs_walk::*;
use crate::glue::TlsCall;
use h3::message::SpecResponse;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::conn_step::*;
use quic::api_spec::p4d::*;
use quic::aead::SpecKeyPair;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::p4d_pipe::*;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::CidUpdate;
use tls::flight::Level;

verus! {

/// The key phase as RFC 9001 §6 counts it: its generation, the first packet sent in it, and whether the client's update that began it is
/// yet to be acknowledged. Before the keys are installed, the first with nothing sent.
pub open spec fn kp_sum(kp: Option<SpecKeyPhase>) -> (nat, Option<u64>, bool) {
    match kp {
        Some(k) => (k.gen, k.first_tx, k.unacked_update is Some),
        None => (0, None, false),
    }
}

/// The client's update took `a` to `b`.
pub open spec fn sum_turned(a: (nat, Option<u64>, bool), b: (nat, Option<u64>, bool)) -> bool {
    !a.2 && b == (a.0 + 1, None::<u64>, true)
}

/// The 1-RTT packets that opened in the key phase, each its number and that of its keys.
pub open spec fn kp_rx(kp: Option<SpecKeyPhase>) -> Seq<(u64, nat)> {
    match kp {
        Some(k) => k.rx,
        None => Seq::empty(),
    }
}

/// The packet `z` is one of `rx`, or came in `d`.
pub open spec fn came_by(rx: Seq<(u64, nat)>, log: Seq<TlsCall>, d: Option<Seq<u8>>, z: (u64, nat)) -> bool {
    rx.contains(z) || d is Some && came_as(log, d->Some_0, z.1, z.0)
}

/// From the key phase `a`, by `d`: the packet `pn` under the keys of number `g` is one of the phase after a client's update that we have not
/// acknowledged, which `a` holds or `d` began; or it comes after one opened with older keys and numbered above it (`early_of`).
pub open spec fn early_by(a: Option<SpecKeyPhase>, log: Seq<TlsCall>, d: Option<Seq<u8>>, g: nat, pn: u64) -> bool {
    ||| kp_sum(a).2 && g == top_gen(a) + 1
    ||| g > top_gen(a) + 1 && d is Some && began(log, d->Some_0, (g - 1) as nat)
    ||| exists|z: (u64, nat)| #[trigger] came_by(kp_rx(a), log, d, z) && z.1 < g && z.0 > pn
}

/// The entry `e`, added to `la` on the way to `lb`, if refused with KEY_UPDATE_ERROR, is so; and never once the keys are forgotten.
pub open spec fn early_went(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, lb: Seq<TlsCall>, d: Option<Seq<u8>>, e: TlsCall) -> bool {
    e matches TlsCall::Bad { d: x, gen, code, p, .. } ==> code == quic::codes::KEY_UPDATE_ERROR ==> p.kind is OneRtt && d == Some(x) && (a is Some
        || !installed(la, Level::OneRtt)) && early_by(a, lb, d, gen, p.pn)
}

/// A packet refused came.
pub proof fn lemma_bad_came(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, i: int)
    requires
        acts_ok(cfg, tp, log),
        0 <= i < log.len(),
        log[i] matches TlsCall::Bad { p, .. } && p.kind is OneRtt,
    ensures
        came_as(log, log[i]->Bad_d, log[i]->Bad_gen, log[i]->Bad_p.pn),
{
    let a = log.take(i);
    assert(log_ext(a, log)) by {
        reveal(log_ext);
    }
    if let TlsCall::Bad { d, off, gen, seen, code, p } = log[i] {
        assert(may_follow(cfg, tp, a, log[i])) by {
            reveal(acts_ok);
        }
        lemma_bad_as(cfg, tp, a, d, off, gen, seen, code, p);
        lemma_came_ext(a, log, d, gen, p.pn);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_bad_as(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, code: u64, p: SpecPlain)
    requires
        bad_ok(cfg, tp, a, d, off, gen, seen, code, p),
        p.kind is OneRtt,
    ensures
        came_as(a, d, gen, p.pn),
{
    hide(removed);
    hide(key_is);
    hide(gone);
    hide(done_at);
    reveal(bad_ok);
    reveal(may_take);
    reveal(came_as);
    let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, a, d, off, gen, seen, p, key) && is_bad(removed(a, d, off, seen, p.kind, key), gen, code, p);
    assert(came_at(a, d, gen, p.pn, off, seen, key));
}

/// From the key phase `a` and the log `la` to `b` and `lb`, by the datagram `d` if any: the generation is the same or the client began the
/// next in `d`, and each packet taken was under keys no newer; the keys are installed once.
#[verifier::opaque]
pub open spec fn kp_went(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>, d: Option<Seq<u8>>) -> bool {
    &&& log_ext(la, lb)
    &&& a is None && b is Some ==> !installed(la, Level::OneRtt) && installed(lb, Level::OneRtt)
    &&& b is Some ==> kp_sum(b) == kp_sum(a) || sum_turned(kp_sum(a), kp_sum(b)) && d is Some && began(lb, d->Some_0, top_gen(b))
    &&& b is Some || !installed(lb, Level::OneRtt) ==> gens_by(la, lb, top_gen(b))
    &&& forall|z: (u64, nat)| #[trigger] kp_rx(b).contains(z) ==> came_by(kp_rx(a), lb, d, z)
    &&& forall|i: int| la.len() <= i < lb.len() ==> early_went(a, la, lb, d, #[trigger] lb[i])
    &&& kp_low(a) ==> kp_low(b)
}

/// `came_by` over two steps.
proof fn lemma_came_trans(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>, lc: Seq<TlsCall>,
    d: Option<Seq<u8>>, z: (u64, nat))
    requires
        kp_went(a, la, b, lb, d),
        log_ext(lb, lc),
        came_by(kp_rx(b), lc, d, z),
    ensures
        came_by(kp_rx(a), lc, d, z),
{
    reveal(kp_went);
    if kp_rx(b).contains(z) && !kp_rx(a).contains(z) {
        lemma_came_ext(lb, lc, d->Some_0, z.1, z.0);
    }
}

/// An entry of the first step, or of the second, in terms of what came before both.
proof fn lemma_early_trans(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>, c: Option<SpecKeyPhase>,
    lc: Seq<TlsCall>, d: Option<Seq<u8>>, i: int)
    requires
        a is Some ==> installed(la, Level::OneRtt),
        kp_went(a, la, b, lb, d),
        kp_went(b, lb, c, lc, d),
        la.len() <= i < lc.len(),
    ensures
        early_went(a, la, lc, d, lc[i]),
{
    if let TlsCall::Bad { gen, code, p, .. } = lc[i] {
        if code == quic::codes::KEY_UPDATE_ERROR {
            reveal(kp_went);
            assert(log_ext(lb, lc) && log_ext(la, lb));
            if i < lb.len() {
                assert(lc[i] == lb[i]) by {
                    reveal(log_ext);
                }
                assert(early_went(a, la, lb, d, lb[i]));
                if g_began(a, lb, d, gen) {
                    lemma_began_ext(lb, lc, d->Some_0, (gen - 1) as nat);
                } else if exists|z: (u64, nat)| #[trigger] came_by(kp_rx(a), lb, d, z) && z.1 < gen && z.0 > p.pn {
                    let z = choose|z: (u64, nat)| #[trigger] came_by(kp_rx(a), lb, d, z) && z.1 < gen && z.0 > p.pn;
                    if !kp_rx(a).contains(z) {
                        lemma_came_ext(lb, lc, d->Some_0, z.1, z.0);
                    }
                    assert(came_by(kp_rx(a), lc, d, z));
                }
            } else {
                assert(early_went(b, lb, lc, d, lc[i]));
                if installed(la, Level::OneRtt) {
                    lemma_ext_installed(la, lb, Level::OneRtt);
                }
                if exists|z: (u64, nat)| #[trigger] came_by(kp_rx(b), lc, d, z) && z.1 < gen && z.0 > p.pn {
                    let z = choose|z: (u64, nat)| #[trigger] came_by(kp_rx(b), lc, d, z) && z.1 < gen && z.0 > p.pn;
                    lemma_came_trans(a, la, b, lb, lc, d, z);
                } else if kp_sum(b) != kp_sum(a) && kp_sum(b).2 {
                    lemma_began_ext(lb, lc, d->Some_0, top_gen(b));
                }
            }
        }
    }
}

spec fn g_began(a: Option<SpecKeyPhase>, log: Seq<TlsCall>, d: Option<Seq<u8>>, g: nat) -> bool {
    g > top_gen(a) + 1 && d is Some && began(log, d->Some_0, (g - 1) as nat)
}

/// One step after another.
pub proof fn lemma_went_trans(a: Option<SpecKeyPhase>, la: Seq<TlsCall>, b: Option<SpecKeyPhase>, lb: Seq<TlsCall>, c: Option<SpecKeyPhase>,
    lc: Seq<TlsCall>, d: Option<Seq<u8>>)
    requires
        a is Some ==> installed(la, Level::OneRtt),
        kp_went(a, la, b, lb, d),
        kp_went(b, lb, c, lc, d),
    ensures
        kp_went(a, la, c, lc, d),
{
    reveal(kp_went);
    lemma_ext_trans(la, lb, lc);
    if installed(la, Level::OneRtt) {
        lemma_ext_installed(la, lb, Level::OneRtt);
    }
    if installed(lb, Level::OneRtt) {
        lemma_ext_installed(lb, lc, Level::OneRtt);
    }
    if b is Some && d is Some && began(lb, d->Some_0, top_gen(b)) {
        lemma_began_ext(lb, lc, d->Some_0, top_gen(b));
    }
    if c is Some || !installed(lc, Level::OneRtt) {
        assert(top_gen(b) <= top_gen(c));
        lemma_gens_cat(la, lb, lc, top_gen(b), top_gen(c));
    }
    assert forall|z: (u64, nat)| #[trigger] kp_rx(c).contains(z) implies came_by(kp_rx(a), lc, d, z) by {
        assert(came_by(kp_rx(b), lc, d, z));
        lemma_came_trans(a, la, b, lb, lc, d, z);
    }
    assert forall|i: int| la.len() <= i < lc.len() implies early_went(a, la, lc, d, #[trigger] lc[i]) by {
        lemma_early_trans(a, la, b, lb, c, lc, d, i);
    }
}

pub proof fn lemma_gens_cat(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>, t: nat, u: nat)
    requires
        gens_by(a, b, t),
        gens_by(b, c, u),
        t <= u,
        log_ext(b, c),
    ensures
        gens_by(a, c, u),
{
    reveal(gens_by);
    reveal(log_ext);
    assert forall|i: int| a.len() <= i < c.len() implies gen_by(#[trigger] c[i], u) by {
        if i < b.len() {
            assert(c[i] == b[i]);
            assert(gen_by(b[i], t));
        }
    }
}

pub proof fn lemma_went_refl(a: Option<SpecKeyPhase>, l: Seq<TlsCall>, d: Option<Seq<u8>>)
    ensures
        kp_went(a, l, a, l, d),
{
    reveal(kp_went);
    reveal(gens_by);
    lemma_ext_refl(l);
}

/// A step that opens nothing: the keys are kept, forgotten, or installed.
proof fn lemma_went_glue(a: SpecQuicServer, b: SpecQuicServer, d: Option<Seq<u8>>)
    requires
        qs_kp_glue(a, b),
    ensures
        kp_went(a.kp, a.log, b.kp, b.log, d),
{
    reveal(kp_went);
    reveal(gens_by);
    reveal(no_rx);
    reveal(log_ext);
    if a.kp is None && b.kp is Some {
        reveal(one_rtt_from);
        reveal(installed);
    }
}

/// The packets of `d`.
proof fn lemma_went_rx(a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        rx_logged(a, b, d),
    ensures
        kp_went(a.kp, a.log, b.kp, b.log, Some(d)),
{
    crate::qsg::logrx::lemma_rx_ext(a, b, d);
    reveal(kp_went);
    reveal(rx_logged);
    let (la, lb) = (a.log, b.log);
    assert forall|z: (u64, nat)| #[trigger] kp_rx(b.kp).contains(z) implies came_by(kp_rx(a.kp), lb, Some(d), z) by {
        let (x, y) = (kp_rx(a.kp), kp_rx(b.kp));
        let i = choose|i: int| 0 <= i < y.len() && y[i] == z;
        if y != x && i < x.len() {
            assert(x[i] == z);
        }
    }
    assert forall|i: int| la.len() <= i < lb.len() implies early_went(a.kp, la, lb, Some(d), #[trigger] lb[i]) by {
        lemma_rest_early(a, b, i);
        if let TlsCall::Bad { gen, code, p, .. } = lb[i] {
            if code == quic::codes::KEY_UPDATE_ERROR {
                assert(rx_from(lb[i], d)) by {
                    reveal(rx_ext);
                }
                let k = a.kp->Some_0;
                if exists|z: (u64, nat)| #[trigger] k.rx.contains(z) && z.1 < gen && z.0 > p.pn {
                    let z = choose|z: (u64, nat)| #[trigger] k.rx.contains(z) && z.1 < gen && z.0 > p.pn;
                    assert(came_by(kp_rx(a.kp), lb, Some(d), z));
                }
            }
        }
    }
}

proof fn lemma_rest_early(a: SpecQuicServer, b: SpecQuicServer, i: int)
    requires
        crate::api_spec::qs_rest::rest_logged(a.kp, b.kp, b.h3s.conn, a.log, b.log),
        a.log.len() <= i < b.log.len(),
    ensures
        crate::api_spec::qs_rest::early_entry(a.kp, b.log[i]),
{
    reveal(crate::api_spec::qs_rest::rest_logged);
    let gn = choose|gn: nat| #[trigger] crate::api_spec::qs_rest::rest_new(a.kp, b.kp, b.h3s.conn, gn, a.log, b.log);
    assert(crate::api_spec::qs_rest::rest_entry(a.kp, b.kp, b.h3s.conn, gn, b.log[i]));
}

/// A step from `a` to `b` given the datagram `d`.
pub open spec fn updates_by(a: SpecQuicServer, b: SpecQuicServer, d: Option<Seq<u8>>) -> bool {
    (a.kp is Some ==> installed(a.log, Level::OneRtt)) ==> kp_went(a.kp, a.log, b.kp, b.log, d)
}

/// After what came before, a step that opens nothing.
proof fn lemma_went_next(o: SpecQuicServer, a: SpecQuicServer, b: SpecQuicServer, d: Option<Seq<u8>>)
    requires
        o.kp is Some ==> installed(o.log, Level::OneRtt),
        kp_went(o.kp, o.log, a.kp, a.log, d),
        qs_kp_glue(a, b),
    ensures
        kp_went(o.kp, o.log, b.kp, b.log, d),
{
    hide(qs_kp_glue);
    lemma_went_glue(a, b, d);
    lemma_went_trans(o.kp, o.log, a.kp, a.log, b.kp, b.log, d);
}

/// After what came before, the packets of `d`.
proof fn lemma_went_more(o: SpecQuicServer, a: SpecQuicServer, b: SpecQuicServer, d: Seq<u8>)
    requires
        o.kp is Some ==> installed(o.log, Level::OneRtt),
        kp_went(o.kp, o.log, a.kp, a.log, Some(d)),
        rx_logged(a, b, d),
    ensures
        kp_went(o.kp, o.log, b.kp, b.log, Some(d)),
{
    lemma_went_rx(a, b, d);
    lemma_went_trans(o.kp, o.log, a.kp, a.log, b.kp, b.log, Some(d));
}

/// AEAD_LIMIT_REACHED's close keeps the key phase and the log.
proof fn lemma_close_same(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        qs_aead_close(a, b, now) || qs_poll_close(a, b, now),
    ensures
        b.kp == a.kp,
        b.log == a.log,
{
    crate::qsg::kp::lemma_aead_close_kept(a, b, now);
}

/// After what came before (`o` to `a`), the packets of `d` if `refed`, then a step that opens nothing.
#[verifier::opaque]
pub open spec fn part_ok(refed: bool, d: Seq<u8>, a: SpecQuicServer, m: SpecQuicServer, b: SpecQuicServer) -> bool {
    if refed { rx_logged(a, m, d) && qs_kp_glue(m, b) } else { b == a }
}

proof fn lemma_part(o: SpecQuicServer, refed: bool, d: Seq<u8>, a: SpecQuicServer, m: SpecQuicServer, b: SpecQuicServer)
    requires
        o.kp is Some ==> installed(o.log, Level::OneRtt),
        kp_went(o.kp, o.log, a.kp, a.log, Some(d)),
        part_ok(refed, d, a, m, b),
    ensures
        kp_went(o.kp, o.log, b.kp, b.log, Some(d)),
{
    hide(qs_kp_glue);
    reveal(part_ok);
    if refed {
        lemma_went_more(o, a, m, d);
        lemma_went_next(o, m, b, Some(d));
    }
}

/// The close and what follows it.
proof fn lemma_end_part(o: SpecQuicServer, d: Option<Seq<u8>>, a: SpecQuicServer, c: SpecQuicServer, now: u64, b: SpecQuicServer)
    requires
        o.kp is Some ==> installed(o.log, Level::OneRtt),
        kp_went(o.kp, o.log, a.kp, a.log, d),
        c.kp == a.kp && c.log == a.log,
        qs_kp_glue(c, b),
    ensures
        kp_went(o.kp, o.log, b.kp, b.log, d),
{
    hide(qs_kp_glue);
    lemma_went_next(o, c, b, d);
}

/// `receive_mid_kp`'s steps that bear on the key phase.
pub proof fn lemma_receive_front(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer) -> (refed: bool)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        rx_logged(old, s1, d),
        qs_kp_glue(s1, s2),
        part_ok(refed, d, s2, s2b, s3),
        qs_aead_close(s3, s3c, now),
        qs_kp_glue(s3c, new),
{
    reveal(part_ok);
    !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
}

/// `receive`.
#[verifier::spinoff_prover]
proof fn lemma_receive_updates(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        updates_by(old, new, Some(d)),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let refed = lemma_receive_front(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    if old.kp is Some ==> installed(old.log, Level::OneRtt) {
        lemma_went_rx(old, s1, d);
        lemma_end_part(old, Some(d), s1, s1, now, s2);
        lemma_part(old, refed, d, s2, s2b, s3);
        lemma_close_same(s3, s3c, now);
        lemma_end_part(old, Some(d), s3, s3c, now, new);
    }
}

/// `pump_mid_kp`'s.
pub proof fn lemma_pump_front(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
    s3: SpecQuicServer, s3c: SpecQuicServer) -> (refed: bool)
    requires
        pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c),
    ensures
        refed ==> old.stash is Some,
        qs_kp_glue(old, s2),
        part_ok(refed, old.stash->Some_0.0, s2, s2b, s3),
        s3c.kp == s3.kp && s3c.log == s3.log,
        qs_kp_glue(s3c, new),
{
    reveal(part_ok);
    if pump_refeeds(old, s2) {
        lemma_close_same(s3, s3c, now);
    }
    pump_refeeds(old, s2)
}

/// `pump_backlog`: the stash's.
#[verifier::spinoff_prover]
proof fn lemma_pump_updates(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        updates_by(old, new, stashed(old)),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    let refed = lemma_pump_front(old, now, r, new, s2, s2b, s3, s3c);
    let d = stashed(old);
    if old.kp is Some ==> installed(old.log, Level::OneRtt) {
        lemma_went_glue(old, s2, d);
        if refed {
            lemma_part(old, refed, d->Some_0, s2, s2b, s3);
        } else {
            reveal(part_ok);
        }
        lemma_end_part(old, d, s3, s3c, now, new);
    }
}

/// The datagram kept until the handshake completes.
pub open spec fn stashed(v: SpecQuicServer) -> Option<Seq<u8>> {
    match v.stash {
        Some(s) => Some(s.0),
        None => None,
    }
}

/// The key phase kept, or forgotten with the 1-RTT keys.
proof fn lemma_kept_updates(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b.log == a.log,
        b.kp is None || kp_sum(b.kp) == kp_sum(a.kp) && kp_rx(b.kp) == kp_rx(a.kp) && a.kp is Some && b.kp->Some_0.first_rx
            == a.kp->Some_0.first_rx,
    ensures
        updates_by(a, b, None),
{
    reveal(kp_went);
    reveal(gens_by);
    lemma_ext_refl(a.log);
}

proof fn lemma_only_updates(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_h3s_only(a, b),
    ensures
        updates_by(a, b, None),
{
    if b.kp is None || a.kp is Some {
        lemma_kept_updates(a, b);
    }
}

proof fn lemma_timeout_updates(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        updates_by(old, new, None),
{
    reveal(timeout_step);
    lemma_kept_updates(old, new);
}

/// Every step but `transmit` (`keys_run::lemma_key_step`'s steps).
pub proof fn lemma_update_step(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> updates_by(old, new, Some(d)),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) ==> updates_by(old, new, None),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> updates_by(old, new, stashed(old)),
        qs_h3s_only(old, new) ==> updates_by(old, new, None),
        forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) ==> updates_by(old, new, None),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> updates_by(old, new, None),
        qs_retire_step(old, new) ==> updates_by(old, new, None),
        forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) ==> updates_by(old, new, None),
        forall|now: u64| #[trigger] qs_end_step(old, new, now) ==> updates_by(old, new, None),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> updates_by(old, new, None),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> updates_by(old, new, None),
{
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies updates_by(old, new, Some(d)) by {
        lemma_receive_updates(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) implies updates_by(old, new, None) by {
        lemma_timeout_updates(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies updates_by(old, new, stashed(old)) by {
        lemma_pump_updates(old, now, r, new, ev, p);
    }
    if qs_h3s_only(old, new) {
        lemma_only_updates(old, new);
    }
    assert forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) implies updates_by(old, new, None) by {
        reveal(qs_reset_step);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies updates_by(old, new, None) by {
        reveal(respond_step);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies updates_by(old, new, None) by {
        reveal(send_body_step);
    }
}

// ---- transmit ------------------------------------------------------------------------------------------------------------

/// A datagram polled of a connection whose handshake is complete has 1-RTT packets alone.
proof fn lemma_polled_1rtt(m: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, new, r, out),
        r is Some,
        m.h3s.conn.v_live(PacketKind::OneRtt),
        !m.h3s.conn.v_live(PacketKind::Initial) && !m.h3s.conn.v_live(PacketKind::Handshake),
    ensures
        forall|i: int| 0 <= i < new.h3s.conn.v_out_log().last().packets.len() ==> (#[trigger] new.h3s.conn.v_out_log().last().packets[i]).kind is OneRtt,
{
    reveal(qs_tx_kp);
    let l = new.h3s.conn.v_out_log().last();
    assert(v_transmit_ok(m.h3s.conn, new.h3s.conn, l));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(m.h3s.conn, new.h3s.conn, l);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_keyed(m.h3s.conn, PacketKind::Initial);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_keyed(m.h3s.conn, PacketKind::Handshake);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_live(m.h3s.conn, PacketKind::Initial);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_tx_live(m.h3s.conn, PacketKind::Handshake);
    assert forall|i: int| 0 <= i < l.packets.len() implies (#[trigger] l.packets[i]).kind is OneRtt by {
        assert(m.h3s.conn.v_tx_keyed(l.packets[i].kind) || l.packets[i].kind is OneRtt);
    }
}

/// A datagram polled holds a packet, and a 1-RTT packet only as its last (RFC 9000 §12.2), whatever the connection's phase.
pub proof fn lemma_transmit_shape(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(p), out),
    ensures
        ({
            let ps = new.h3s.conn.v_out_log().last().packets;
            ps.len() > 0 && quic::conn::one_rtt_last(ps)
        }),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, true);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, Some(p), out);
    reveal(qs_tx_kp);
    let l = new.h3s.conn.v_out_log().last();
    assert(v_transmit_ok(m.h3s.conn, new.h3s.conn, l));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(m.h3s.conn, new.h3s.conn, l);
}

/// `tx_turned` of a transmit from `old`: AEAD_LIMIT_REACHED's close when due (`m0`), the key update (`m`), the poll.
pub proof fn lemma_tx_turned(old: SpecQuicServer, now: u64, m0: SpecQuicServer, m: SpecQuicServer, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        qs_complete_ok(old),
        quic::api::conn::conn_inv(old.h3s.conn),
        crate::api_spec::qs_link::rx_pkts(old.h3s.conn) == got_pkts(old.log),
        old.h3s.conn.v_live(PacketKind::OneRtt) ==> !old.h3s.conn.v_live(PacketKind::Initial) && !old.h3s.conn.v_live(PacketKind::Handshake),
        qs_poll_close(old, m0, now),
        m.h3s == m0.h3s,
        qs_tx_kp(m, now, new, r, out),
    ensures
        crate::api_spec::qs_sealed::tx_turned(old, now, new, r is Some),
{
    reveal(crate::api_spec::qs_sealed::tx_turned);
    if r is Some && qs_updated(old, now, true).kp != old.kp {
        assert(old.h3s.conn.v_live(PacketKind::OneRtt));
        let n = crate::api_spec::qs_sealed::lemma_may_acked(old, now);
        lemma_close_live(old, m0, now);
        lemma_polled_1rtt(m, now, new, r, out);
    }
}

/// AEAD_LIMIT_REACHED's close keeps the spaces.
proof fn lemma_close_live(a: SpecQuicServer, b: SpecQuicServer, now: u64)
    requires
        qs_poll_close(a, b, now),
    ensures
        b.h3s.conn.v_live(PacketKind::OneRtt) == a.h3s.conn.v_live(PacketKind::OneRtt),
        b.h3s.conn.v_live(PacketKind::Initial) ==> a.h3s.conn.v_live(PacketKind::Initial),
        b.h3s.conn.v_live(PacketKind::Handshake) ==> a.h3s.conn.v_live(PacketKind::Handshake),
{
    crate::qsg::kp::lemma_aead_close_kept(a, b, now);
    crate::api_spec::qs_keyed::lemma_live3(a.h3s.conn);
    crate::api_spec::qs_keyed::lemma_live3(b.h3s.conn);
}

/// The key phase after the packets `ps` were sealed: the same generation, and the same altogether if none was a 1-RTT packet.
#[verifier::spinoff_prover]
pub proof fn lemma_sealed_sum(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    ensures
        ({
            let z = protect_keyed_kp(ps, keys, k).1;
            &&& z.gen == k.gen
            &&& (forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt)) ==> z == k
            &&& first_by(k.first_tx, z.first_tx, ps)
        }),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        lemma_sealed_sum(q, keys, k);
        assert(ps.last() == ps[ps.len() - 1]);
        if forall|i: int| 0 <= i < ps.len() ==> !((#[trigger] ps[i]).kind is OneRtt) {
            assert forall|i: int| 0 <= i < q.len() implies !((#[trigger] q[i]).kind is OneRtt) by {
                assert(q[i] == ps[i]);
            }
        }
        let (m, z) = (protect_keyed_kp(q, keys, k).1, protect_keyed_kp(ps, keys, k).1);
        if m.first_tx != k.first_tx {
            let i = choose|i: int| 0 <= i < q.len() && (#[trigger] q[i]).kind is OneRtt && m.first_tx == Some(q[i].pn);
            assert(ps[i] == q[i]);
        }
    }
}

/// The first packet sent in a key phase, `a` before the packets `ps` were sealed and `b` after: once there it stays, and else it is one of them.
pub open spec fn first_by(a: Option<u64>, b: Option<u64>, ps: Seq<SpecOutPacket>) -> bool {
    b == a || a is None && (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt && b == Some(ps[i].pn))
}

/// Some packet of `ps` is a 1-RTT one.
pub open spec fn has_1rtt(ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt
}

/// What `transmit` does to the key phase of a connection, open or not. `v` is the one its packets are sealed in: the one held, or, once a
/// packet of that was sent, the next, which seals 1-RTT packets alone. `ps` are its packets, if it gave any.
pub open spec fn tx_went(a: Option<SpecKeyPhase>, v: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, ps: Option<Seq<SpecOutPacket>>) -> bool {
    &&& kp_sum(v) == kp_sum(a) || kp_sum(a).1 is Some && top_gen(v) == top_gen(a) + 1 && (ps matches Some(x) && (x.len() > 0 ==> has_1rtt(x)))
    &&& b is Some ==> top_gen(b) == top_gen(v) && (ps is None || !has_1rtt(ps->Some_0) ==> kp_sum(b) == kp_sum(v)) && (ps matches Some(x)
        ==> first_by(kp_sum(v).1, kp_sum(b).1, x))
    // the packet that an update of ours begins has none before it in its phase
    &&& kp_sum(v) != kp_sum(a) ==> kp_sum(v).1 is None
}

/// What `transmit` does to an update of the client's that is not acknowledged yet: it stays so only if no 1-RTT packet of `ps` acknowledges a
/// packet numbered as the first of its phase or above.
pub open spec fn tx_early(a: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, ps: Option<Seq<SpecOutPacket>>) -> bool {
    b matches Some(y) ==> (a matches Some(x) && y.rx == x.rx && (y.unacked_update is Some ==> x.unacked_update is Some && y.gen == x.gen && y.first_rx
        == x.first_rx && (ps matches Some(s) ==> (x.first_rx matches Some(f) ==> none_from(s, f)))))
}

pub open spec fn none_from(s: Seq<SpecOutPacket>, f: u64) -> bool {
    forall|j: int| 0 <= j < s.len() && (#[trigger] s[j]).kind is OneRtt ==> !acks_from(s[j].frames, f)
}

/// The packets `ps`, sealed in the key phase `k`, a 1-RTT packet as their last alone.
#[verifier::spinoff_prover]
proof fn lemma_sealed_early(ps: Seq<SpecOutPacket>, keys: Seq<Option<SpecKeyPair>>, k: SpecKeyPhase)
    requires
        ps.len() > 0,
        quic::conn::one_rtt_last(ps),
        ps.last().kind is OneRtt ==> k.sent < protect_keyed_kp(ps, keys, k).1.sent,
    ensures
        tx_early(Some(k), Some(protect_keyed_kp(ps, keys, k).1), Some(ps)),
{
    hide(rfc_protect_kp);
    hide(quic::protect::rfc_protect);
    hide(acks_from);
    let q = ps.drop_last();
    assert forall|i: int| 0 <= i < q.len() implies !((#[trigger] q[i]).kind is OneRtt) by {
        assert(q[i] == ps[i]);
    }
    lemma_sealed_sum(q, keys, k);
    assert(protect_keyed_kp(q, keys, k).1 == k);
    let z = protect_keyed_kp(ps, keys, k).1;
    assert(z == k || ps.last().kind is OneRtt && z == kp_tx_next(k, ps.last()));
    if k.first_rx is Some && protect_keyed_kp(ps, keys, k).1.unacked_update is Some {
        assert forall|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind is OneRtt implies !acks_from(ps[j].frames, k.first_rx->Some_0) by {
            assert(j < q.len() ==> q[j] == ps[j]);
        }
    }
}

/// `transmit`: an update comes no earlier than it may.
#[verifier::spinoff_prover]
proof fn lemma_sent_early(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        tx_early(old.kp, new.kp, match p {
            Some(_) => Some(new.h3s.conn.v_out_log().last().packets),
            None => None,
        }),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    lemma_close_same(i, m, now);
    reveal(qs_tx_kp);
    if p is Some && new.kp is Some {
        let ps = new.h3s.conn.v_out_log().last().packets;
        lemma_transmit_shape(old, now, new, p->Some_0, out);
        reveal(crate::api_spec::qs_sealed::tx_sealed);
        assert(ps.last().kind is OneRtt ==> crate::api_spec::qs_sealed::tx_counted(i, new, ps, out));
        assert(ps.last().kind is OneRtt ==> crate::api_spec::qs_sealed::has_one_rtt(ps)) by {
            assert(ps.last() == ps[ps.len() - 1]);
        }
        lemma_sealed_early(ps, m.keys, m.kp->Some_0);
    }
}

/// `transmit`.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_early(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        tx_early(old.kp, new.kp, match p {
            Some(_) => Some(new.h3s.conn.v_out_log().last().packets),
            None => None,
        }),
        kp_low(old.kp) ==> kp_low(new.kp),
{
    lemma_sent_early(old, now, new, p, out);
    if kp_low(old.kp) {
        let i = qs_updated(old, now, p is Some);
        lemma_transmit_went(old, now, new, p, out);
        lemma_low_sent(old.kp, i.kp, new.kp, match p {
            Some(_) => Some(new.h3s.conn.v_out_log().last().packets),
            None => None,
        });
    }
}

/// An update that is not acknowledged keeps `kp_low` over a transmit: the record stays, and the generation does not fall.
proof fn lemma_low_sent(a: Option<SpecKeyPhase>, v: Option<SpecKeyPhase>, b: Option<SpecKeyPhase>, ps: Option<Seq<SpecOutPacket>>)
    requires
        kp_low(a),
        tx_early(a, b, ps),
        tx_went(a, v, b, ps),
    ensures
        kp_low(b),
{
}

/// `transmit`.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_went(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
    ensures
        new.log == old.log && new.stash == old.stash,
        new.kp is Some ==> old.kp is Some,
        kp_sum(qs_updated(old, now, p is Some).kp) != kp_sum(old.kp) ==> old.tls.hs.phase is Complete && exists|n: u64| #[trigger]
            crate::api_spec::qs_sealed::acked_since(old, n),
        tx_went(old.kp, qs_updated(old, now, p is Some).kp, new.kp, match p {
            Some(_) => Some(new.h3s.conn.v_out_log().last().packets),
            None => None,
        }),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    lemma_close_same(i, m, now);
    lemma_went_sealed(m, now, new, p, out);
    if i.kp != old.kp {
        reveal(crate::api_spec::qs_sealed::tx_turned);
        let ps = new.h3s.conn.v_out_log().last().packets;
        assert(ps.len() > 0 ==> ps[0].kind is OneRtt);
    }
}

proof fn lemma_went_sealed(m: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        qs_tx_kp(m, now, new, p, out),
    ensures
        new.log == m.log && new.stash == m.stash,
        new.kp is Some ==> {
            let ps = new.h3s.conn.v_out_log().last().packets;
            &&& m.kp is Some && top_gen(new.kp) == top_gen(m.kp)
            &&& p is None || !has_1rtt(ps) ==> kp_sum(new.kp) == kp_sum(m.kp)
            &&& p is Some ==> first_by(kp_sum(m.kp).1, kp_sum(new.kp).1, ps)
        },
{
    reveal(qs_tx_kp);
    if p is Some && m.kp is Some {
        lemma_sealed_sum(new.h3s.conn.v_out_log().last().packets, m.keys, m.kp->Some_0);
    }
}

// ---- accept --------------------------------------------------------------------------------------------------------------

/// The log has no packet refused with KEY_UPDATE_ERROR.
pub open spec fn none_early(log: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> !(#[trigger] log[i] matches TlsCall::Bad { code, .. } && code == quic::codes::KEY_UPDATE_ERROR)
}

/// So of a connection just accepted.
pub proof fn lemma_accept_early(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        none_early(new.log),
{
    hide(qs_kp_glue);
    let (s1, s2) = lemma_accept_mid(d, path, now, r, tp, new, ev);
    lemma_went_glue(s1, s2, None);
    lemma_went_glue(s2, new, None);
    lemma_went_trans(s1.kp, s1.log, s2.kp, s2.log, new.kp, new.log, None);
    reveal(kp_went);
    assert(none_early(new.log)) by {
        assert forall|i: int| 0 <= i < new.log.len() implies !(#[trigger] new.log[i] matches TlsCall::Bad { code, .. } && code
            == quic::codes::KEY_UPDATE_ERROR) by {
            if i < s1.log.len() {
                assert(new.log[i] == s1.log[i]) by {
                    reveal(log_ext);
                }
            } else {
                assert(early_went(s1.kp, s1.log, new.log, None, new.log[i]));
            }
        }
    }
}

/// A connection just accepted: nothing taken under a newer generation than the first, which nothing was sent in.
pub proof fn lemma_accept_gens(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
        new.kp is Some || !installed(new.log, Level::OneRtt),
    ensures
        kp_sum(new.kp) == (0nat, None::<u64>, false),
        gens_by(Seq::empty(), new.log, 0),
        kp_rx(new.kp) == Seq::<(u64, nat)>::empty(),
        kp_low(new.kp),
{
    hide(qs_kp_glue);
    reveal(accepted_ok);
    let (s1, s2) = lemma_accept_mid(d, path, now, r, tp, new, ev);
    lemma_went_glue(s1, s2, None);
    lemma_went_glue(s2, new, None);
    lemma_went_trans(s1.kp, s1.log, s2.kp, s2.log, new.kp, new.log, None);
    reveal(kp_went);
    assert(kp_rx(new.kp) =~= Seq::<(u64, nat)>::empty()) by {
        if kp_rx(new.kp).len() > 0 {
            assert(kp_rx(new.kp).contains(kp_rx(new.kp)[0]));
        }
    }
    lemma_born_gens(s1.log, new, d);
    lemma_gens_cat(Seq::empty(), s1.log, new.log, 0, 0);
}

proof fn lemma_born_early(n: SpecQuicServer, d: Seq<u8>)
    requires
        born_logged(n, d),
    ensures
        none_early(n.log),
{
    reveal(born_logged);
    reveal(rx_ext);
    reveal(log_ext);
    reveal(crate::api_spec::qs_rest::rest_logged);
    let a = seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }];
    let c = n.h3s.conn;
    let gn = choose|gn: nat| #[trigger] crate::api_spec::qs_rest::rest_new(None, None, c, gn, a, n.log);
    assert forall|i: int| 0 <= i < n.log.len() implies !(#[trigger] n.log[i] matches TlsCall::Bad { code, .. } && code == quic::codes::KEY_UPDATE_ERROR) by {
        if i == 0 {
            assert(n.log[0] == a[0]);
        } else {
            assert(crate::api_spec::qs_rest::rest_entry(None, None, c, gn, n.log[i]));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_accept_mid(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, new: SpecQuicServer, ev: Seq<AppEvent>) -> (s: (
    SpecQuicServer,
    SpecQuicServer,
))
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        s.0.kp is None,
        none_early(s.0.log),
        exists|e: TlsCall| rx_ext(#[trigger] seq![e], s.0.log, d) && e is Born,
        qs_kp_glue(s.0, s.1),
        qs_kp_glue(s.1, new),
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
{
    hide(qs_kp_glue);
    reveal(accepted_ok);
    reveal(accept_mid_kp);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: quic::api_spec::conn_view::SpecConn, s1: SpecQuicServer, s2: SpecQuicServer| #[trigger]
        accept_mid_kp(d, path, now, r, tp, new, ev, k, c, s1, s2);
    assert(rx_ext(seq![TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }], s1.log, d)) by {
        reveal(born_logged);
    }
    assert(none_early(s1.log)) by {
        lemma_born_early(s1, d);
    }
    assert(acts_ok(new.tls.cfg, new.tls.tp, new.log)) by {
        reveal(qs_kp_glue);
    }
    (s1, s2)
}

/// No 1-RTT packet is taken before the keys are installed (RFC 9001 §5.7).
proof fn lemma_born_gens(a: Seq<TlsCall>, new: SpecQuicServer, d: Seq<u8>)
    requires
        exists|e: TlsCall| rx_ext(#[trigger] seq![e], a, d) && e is Born,
        log_ext(a, new.log),
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
    ensures
        gens_by(Seq::empty(), a, 0),
{
    let b = new.log;
    let e = choose|e: TlsCall| rx_ext(#[trigger] seq![e], a, d) && e is Born;
    reveal(log_ext);
    reveal(gens_by);
    assert forall|i: int| 0 <= i < a.len() implies !(#[trigger] a[i] is Installed) by {
        reveal(rx_ext);
        if i == 0 {
            assert(a[0] == seq![e][0]);
        } else {
            assert(rx_from(a[i], d));
        }
    }
    assert forall|i: int| 0 <= i < a.len() implies gen_by(#[trigger] a[i], 0) by {
        assert(b[i] == a[i]);
        if let TlsCall::Got { d: x, off, gen, seen, p } = a[i] {
            if p.kind is OneRtt {
                let j = lemma_got_keyed(new.tls.cfg, new.tls.tp, b, i);
                assert(b[j] == a[j]);
            }
        }
    }
}

/// A 1-RTT packet taken came after the keys' install.
proof fn lemma_got_keyed(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, b: Seq<TlsCall>, i: int) -> (j: int)
    requires
        acts_ok(cfg, tp, b),
        0 <= i < b.len(),
        b[i] matches TlsCall::Got { p, .. } && p.kind is OneRtt,
    ensures
        0 <= j < i && b[j] is Installed,
{
    let y = b.take(i);
    assert(may_follow(cfg, tp, y, b[i])) by {
        reveal(acts_ok);
    }
    if let TlsCall::Got { d, off, gen, seen, p } = b[i] {
        lemma_got_key(cfg, tp, y, d, off, gen, seen, p);
    }
    let j = choose|j: int| #[trigger] installs(y, j, Level::OneRtt);
    j
}

proof fn lemma_got_key(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, y: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        got_ok(cfg, tp, y, d, off, gen, seen, p),
        p.kind is OneRtt,
    ensures
        exists|j: int| #[trigger] installs(y, j, Level::OneRtt),
{
    reveal(got_ok);
    let key = choose|key: SpecKeyPair| #[trigger] may_take(cfg, tp, y, d, off, gen, seen, p, key);
    lemma_take_key(cfg, tp, y, d, off, gen, seen, p, key);
}

proof fn lemma_take_key(cfg: Seq<tls::config::SpecCertChain>, tp: Seq<u8>, y: Seq<TlsCall>, d: Seq<u8>, off: nat, gen: nat, seen: nat, p: SpecPlain,
    key: SpecKeyPair)
    requires
        may_take(cfg, tp, y, d, off, gen, seen, p, key),
        p.kind is OneRtt,
    ensures
        exists|j: int| #[trigger] installs(y, j, Level::OneRtt),
{
    reveal(may_take);
}

} // verus!
