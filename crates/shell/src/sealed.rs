//! What each datagram's bytes are (master clause B2, `master::dgrams_sealed`; RFC 9001 §5.3, §6.1): the packets the life's act names, each
//! under the keys that the acts before it give for the packet's level and the generation the act names. quictls says it of each transmit in
//! the terms of the connection's log (`tx_sealed`); a life received what its log did (`told_by`), so its keys are the log's.
//!
//! The generations are those of the states the unit passed through (`unit_gens`), so an act names no other.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::numbers::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::recovered::chain_of;
use crate::theorem::*;
use crate::wrote::*;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_protect_g;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{gone, key_is};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::qs_updated;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_sealed::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::recs::last_dgram;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

// =====================================================================================================================
// The generations
// =====================================================================================================================

/// The generations of the keys that the packets `ps` are sealed under by a transmit from `q` at `now`.
pub open spec fn gens_from(q: SpecQuicServer, now: u64, ps: Seq<SpecOutPacket>) -> Seq<nat> {
    Seq::new(ps.len(), |m: int| gen_now(qs_updated(q, now, true).kp, ps[m].kind))
}

/// Those of each datagram of a transmit unit, from the states it passed through.
pub open spec fn unit_gens(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> Seq<Seq<nat>> {
    let ch = chain_of(old, slot, now, new).0;
    Seq::new((new.hist.len() - old.hist.len()) as nat, |i: int| gens_from(ch[i], now, last_dgram(ch[i + 1]).packets))
}

// =====================================================================================================================
// One datagram
// =====================================================================================================================

/// The seal under the keys held is `wire`, when the acts give those keys.
#[verifier::spinoff_prover]
proof fn lemma_wire(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>, v: SpecQuicServer)
    requires
        gens.len() == ps.len(),
        forall|j: int| 0 <= j < ps.len() ==> #[trigger] gens[j] == gen_now(v.kp, ps[j].kind),
        forall|j: int| 0 <= j < ps.len() ==> keys_of(h, cfg, l, a, (#[trigger] ps[j]).kind, gens[j]) == Some(pair_now(v, ps[j].kind)),
    ensures
        sealed_all(ps, v) == wire(h, cfg, l, a, ps, gens),
    decreases ps.len(),
{
    hide(keys_of);
    if ps.len() > 0 {
        let (p, g) = (ps.drop_last(), gens.drop_last());
        assert forall|j: int| 0 <= j < p.len() implies keys_of(h, cfg, l, a, (#[trigger] p[j]).kind, g[j]) == Some(pair_now(v, p[j].kind)) by {
            assert(p[j] == ps[j] && g[j] == gens[j]);
        }
        lemma_wire(h, cfg, l, a, p, g, v);
        let n = ps.len() - 1;
        assert(ps[n] == ps.last() && gens[n] == gens.last());
    }
}

/// The bytes `d` are the packets under the keys of the log.
proof fn lemma_bytes_wired(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, log: Seq<TlsCall>, v: SpecQuicServer)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, log),
        ev_data(h[at]) == sealed_all(ps, v),
        sealed_under(log, ps, v),
        gens.len() == ps.len(),
        forall|j: int| 0 <= j < ps.len() ==> #[trigger] gens[j] == gen_now(v.kp, ps[j].kind),
    ensures
        wired_ok(h, cfg, l, a, at, ps, gens),
{
    lemma_keys_all(h, cfg, l, a, log, ps, v, gens);
    lemma_wire(h, cfg, l, a, ps, gens, v);
}

/// One transmit of a life whose log is `q.log`.
#[verifier::spinoff_prover]
proof fn lemma_one_sealed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, q: SpecQuicServer, now: u64, q2: SpecQuicServer, path: PathId)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == l.tp,
        q2.log == q.log,
        transmit_step(q, now, q2, Some(path), ev_data(h[at])),
        gens_led(h, cfg, l, a, last_dgram(q2).packets, gens_from(q, now, last_dgram(q2).packets)),
    ensures
        sealed_ok(h, cfg, l, a, at, last_dgram(q2).packets, gens_from(q, now, last_dgram(q2).packets)),
{
    let ps = last_dgram(q2).packets;
    let gens = gens_from(q, now, ps);
    quictls::api_spec::qs_step::lemma_step_sealed(q, now, q2, path, ev_data(h[at]));
    lemma_bytes_wired(h, cfg, l, a, at, ps, gens, q.log, qs_updated(q, now, true));
    lemma_used_all(h, cfg, l, a, q, ps);
}

/// Its keys in use are the acts'.
#[verifier::spinoff_prover]
proof fn lemma_used_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, ps: Seq<SpecOutPacket>)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, q.log),
        q.tls.cfg == cfg.chains,
        q.tls.tp == l.tp,
        sealed_in_use(ps, q),
    ensures
        forall|j: int| 0 <= j < ps.len() ==> !space_done(h, cfg, l, a, (#[trigger] ps[j]).kind),
{
    hide(quictls::api_spec::qs_acts::gone);
    hide(discarded);
    assert(norm(raw(h, a)) == norm(q.log)) by {
        reveal(told_by);
    }
    assert forall|j: int| 0 <= j < ps.len() implies !space_done(h, cfg, l, a, (#[trigger] ps[j]).kind) by {
        let k = ps[j].kind;
        assert(!quictls::api_spec::qs_nums::behind(q, k));
        crate::heard_fold::lemma_in_use(h, cfg, l, a, q.log, k);
        let m = Life { acts: a, ..l };
        crate::ran::lemma_tls_told(h, cfg, m, q.log);
        lemma_tls_life(h, cfg, m, l, a);
    }
}

/// The keys of the log are those of the acts.
proof fn lemma_keys_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, log: Seq<TlsCall>, ps: Seq<SpecOutPacket>, v: SpecQuicServer, gens: Seq<nat>)
    requires
        told_by(h, cfg.chains, Life { acts: a, ..l }, log),
        sealed_under(log, ps, v),
        gens.len() == ps.len(),
        forall|j: int| 0 <= j < ps.len() ==> #[trigger] gens[j] == gen_now(v.kp, ps[j].kind),
    ensures
        forall|j: int| 0 <= j < ps.len() ==> keys_of(h, cfg, l, a, (#[trigger] ps[j]).kind, gens[j]) == Some(pair_now(v, ps[j].kind)),
{
    hide(keys_of);
    reveal(told_by);
    let n = log.len() as int;
    assert(log.take(n) =~= log);
    assert(n > 0) by {
        reveal(quictls::api_spec::qs_acts::acts_ok);
    }
    assert forall|j: int| 0 <= j < ps.len() implies keys_of(h, cfg, l, a, (#[trigger] ps[j]).kind, gens[j]) == Some(pair_now(v, ps[j].kind)) by {
        assert(gens[j] == gen_now(v.kp, ps[j].kind));
        crate::heard_fold::lemma_keys(h, cfg, l, a, log, n, ps[j].kind, gens[j], pair_now(v, ps[j].kind));
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The log of a state of a chain stays in those after it.
pub proof fn lemma_chain_kept(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, m: int, i: int)
    requires
        0 <= m <= i <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
    ensures
        chain[m].h3s.conn.v_out_log().is_prefix_of(chain[i].h3s.conn.v_out_log()),
    decreases i,
{
    if m < i {
        lemma_chain_kept(h, n0, s0, now, paths, chain, k, m, i - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        lemma_sent_transmit(chain[i - 1], now, chain[i], Some(paths[i - 1]), ev_data(h[n0 + i - 1]));
        let (a, b, c) = (chain[m].h3s.conn.v_out_log(), chain[i - 1].h3s.conn.v_out_log(), chain[i].h3s.conn.v_out_log());
        assert(a =~= c.take(a.len() as int)) by {
            assert forall|j: int| 0 <= j < a.len() implies a[j] == c[j] by {
                assert(a[j] == b.take(a.len() as int)[j]);
            }
        }
    }
}

/// Act `m` of a transmit unit names the packets of the unit's datagram `m`.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_dgram(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m < new.hist.len() - old.hist.len(),
    ensures
        ({
            let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
            &&& sent_acts(n, old.slots[c].q, new.slots[c].q, k, unit_gens(old, c, now, new))[m]->Sent_ps == last_dgram(chain[m + 1]).packets
            &&& chain[m].log == old.slots[c].q.log && chain[m + 1].log == old.slots[c].q.log && chain[m].tls == old.slots[c].q.tls
        }),
{
    let (h, n, k) = (new.hist, old.hist.len() as int, new.hist.len() - old.hist.len());
    let s = old.slots[c];
    lemma_chain_log(h, n, s, now, paths, chain, k, m);
    lemma_chain_log(h, n, s, now, paths, chain, k, m + 1);
    lemma_chain_kept(h, n, s, now, paths, chain, k, m + 1, k);
    if chain[k + 1] != chain[k] {
        lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
    }
    let (a, b) = (chain[m + 1].h3s.conn.v_out_log(), chain[k].h3s.conn.v_out_log());
    assert(new.slots[c].q.h3s.conn.v_out_log() == b);
    assert(a[a.len() - 1] == b.take(a.len() as int)[a.len() - 1]);
}

/// The datagrams of a transmit unit, over a history `h` that goes on from the unit's.
#[verifier::spinoff_prover]
proof fn lemma_unit_sealed(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, c: ConnId, now: u64, new: SpecServer, l: Life, m: int)
    requires
        sent_ok(old, c, now, new),
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
        one_clock(h),
        slot_told(old.hist, cfg, l, old.slots[c].q),
        ticks_ok(old.hist, l),
        !over(l),
        crate::came::all_came(old.hist, cfg, l),
        crate::gens::gens_told(old.hist, l.acts, old.slots[c].q),
        0 <= m < new.hist.len() - old.hist.len(),
        sents(l.acts) == sent_log(old.slots[c].q),
    ensures
        ({
            let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
            let xs = sent_acts(n, old.slots[c].q, new.slots[c].q, k, unit_gens(old, c, now, new));
            went_ok(h, cfg, l, l.acts + xs.take(m), n + m, xs[m]->Sent_ps, xs[m]->Sent_gens)
        }),
{
    hide(gens_led);
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let xs = sent_acts(n, old.slots[c].q, new.slots[c].q, k, unit_gens(old, c, now, new));
    let (chain, paths) = chain_of(old, c, now, new);
    assert(sends_chain(old, c, now, new, chain, paths)) by {
        let (x, y) = choose|x: Seq<SpecQuicServer>, y: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, x, y);
        let z = (x, y);
        assert(sends_chain(old, c, now, new, z.0, z.1));
    }
    lemma_chain_dgram(old, c, now, new, chain, paths, m);
    let a = l.acts + xs.take(m);
    let l2 = Life { acts: a, ..l };
    assert(old.hist.is_prefix_of(h)) by {
        assert(old.hist =~= h.take(n)) by {
            assert forall|i: int| 0 <= i < n implies old.hist[i] == h[i] by {
                assert(old.hist[i] == new.hist.take(n)[i]);
                assert(new.hist[i] == h.take(new.hist.len() as int)[i]);
            }
        }
    }
    assert(l.acts =~= a.take(l.acts.len() as int));
    lemma_told_idle(old.hist, h, cfg.chains, l, l2, old.slots[c].q.log);
    assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m));
    assert(new.hist[n + m] == h.take(new.hist.len() as int)[n + m]);
    crate::gens::lemma_unit_led(h, cfg, old, c, now, new, l, m);
    lemma_one_sealed(h, cfg, l, a, n + m, chain[m], now, chain[m + 1], paths[m]);
    crate::spent::lemma_chain_sent(old, c, now, new, chain, paths, l.acts, m);
    quictls::api_spec::qs_step::lemma_step_sealed(chain[m], now, chain[m + 1], paths[m], ev_data(h[n + m]));
    crate::spent::lemma_unspent(h, cfg, l, a, chain[m]);
    lemma_unit_spun(old, c, now, new, chain, paths, l.acts, m);
}

/// The `m`th datagram of a transmit unit agrees in its spin bits with all sent before it.
#[verifier::spinoff_prover]
proof fn lemma_unit_spun(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, past: Seq<Act>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m < new.hist.len() - old.hist.len(),
        sents(past) == sent_log(old.slots[c].q),
    ensures
        ({
            let xs = sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), unit_gens(old, c, now, new));
            spins_agree(sents(past + xs.take(m)).push(xs[m]->Sent_ps))
        }),
{
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let xs = sent_acts(n, old.slots[c].q, new.slots[c].q, k, unit_gens(old, c, now, new));
    assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, m));
    crate::spent::lemma_chain_sent(old, c, now, new, chain, paths, past, m + 1);
    let (a, b) = (past + xs.take(m), past + xs.take(m + 1));
    assert(b.drop_last() =~= a && b.last() == xs[m]);
    assert(xs[m] is Sent);
    assert(sents(b) == sents(a).push(xs[m]->Sent_ps));
    quictls::api_spec::qs_step::lemma_step_spun(chain[m], now, chain[m + 1], Some(paths[m]), ev_data(new.hist[n + m]));
    lemma_log_agrees(chain[m + 1]);
}

/// One drawn bit, one spin bit per destination connection ID.
proof fn lemma_log_agrees(q: SpecQuicServer)
    requires
        quic::conn::log_spun(q.h3s.conn.v_out_log(), q.h3s.conn.paths.spin),
    ensures
        spins_agree(sent_log(q)),
{
    reveal(quic::conn::log_spun);
    reveal(spins_agree);
    let (log, s) = (q.h3s.conn.v_out_log(), sent_log(q));
    assert forall|i: int, k: int, j: int, n: int|
        0 <= i < s.len() && 0 <= k < s[i].len() && 0 <= j < s.len() && 0 <= n < s[j].len() && (#[trigger] s[i][k]).kind is OneRtt && (#[trigger] s[j][n]).kind is OneRtt
            && s[i][k].dcid == s[j][n].dcid implies s[i][k].spin == s[j][n].spin by {
        assert(s[i] == log[i].packets && s[j] == log[j].packets);
        assert(log[i].packets[k].kind is OneRtt);
        assert(log[j].packets[n].kind is OneRtt);
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// Every datagram of the lives, over the history `h`.
#[verifier::opaque]
pub open spec fn lives_sealed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> dgrams_went(h, cfg, #[trigger] ls[j])
}

/// What each datagram of a life has: its bytes, and that no space in use was spent (`spent`).
pub open spec fn went_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    sealed_ok(h, cfg, l, a, at, ps, gens) && crate::spent::unspent(h, cfg, l, a) && spins_agree(sents(a).push(ps))
}

pub open spec fn dgrams_went(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, gens } ==> went_ok(h, cfg, l, l.acts.take(i), at, ps, gens))
}

/// The two clauses apart.
#[verifier::spinoff_prover]
pub proof fn lemma_went_parts(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        dgrams_went(h, cfg, l),
    ensures
        dgrams_sealed(h, cfg, l),
        crate::spent::dgrams_unspent(h, cfg, l),
        dgrams_spun(l),
{
    hide(sealed_ok);
    hide(crate::spent::unspent);
    reveal(dgrams_spun);
    assert forall|i: int, k: int, j: int, n: int|
        #[trigger] one_rtt_at(l.acts, i, k) && #[trigger] one_rtt_at(l.acts, j, n) && l.acts[i]->Sent_ps[k].dcid == l.acts[j]->Sent_ps[n].dcid implies l.acts[i]->Sent_ps[k].spin
        == l.acts[j]->Sent_ps[n].spin by {
        let z = if i < j { j } else { i };
        let b = l.acts.take(z + 1);
        assert(b.drop_last() =~= l.acts.take(z) && b.last() == l.acts[z]);
        assert(went_ok(h, cfg, l, l.acts.take(z), l.acts[z]->Sent_at, l.acts[z]->Sent_ps, l.acts[z]->Sent_gens));
        assert(sents(b) == sents(l.acts.take(z)).push(l.acts[z]->Sent_ps));
        let x = lemma_sent_among(b, i);
        let y = lemma_sent_among(b, j);
        reveal(spins_agree);
        assert(sents(b)[x][k].kind is OneRtt && sents(b)[y][n].kind is OneRtt);
    }
}

/// The packets of a `Sent` act are among those sent.
proof fn lemma_sent_among(a: Seq<Act>, i: int) -> (x: int)
    requires
        0 <= i < a.len(),
        a[i] is Sent,
    ensures
        0 <= x < sents(a).len(),
        sents(a)[x] == a[i]->Sent_ps,
    decreases a.len(),
{
    if i == a.len() - 1 {
        sents(a.drop_last()).len() as int
    } else {
        let x = lemma_sent_among(a.drop_last(), i);
        assert(a.drop_last()[i] == a[i]);
        x
    }
}

/// Acts that send nothing.
pub open spec fn unsent(xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> !(#[trigger] xs[i] is Sent)
}

/// `went_ok` reads a life's `tp` and `odcid`, and no act but those given.
proof fn lemma_sealed_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        went_ok(h, cfg, l, a, at, ps, gens),
        m.tp == l.tp && m.odcid == l.odcid,
    ensures
        went_ok(h, cfg, m, a, at, ps, gens),
{
    lemma_bytes_life(h, cfg, l, m, a, at, ps, gens);
    lemma_unspent_life(h, cfg, l, m, a);
}

#[verifier::spinoff_prover]
proof fn lemma_bytes_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        sealed_ok(h, cfg, l, a, at, ps, gens),
        m.tp == l.tp && m.odcid == l.odcid,
    ensures
        sealed_ok(h, cfg, m, a, at, ps, gens),
{
    hide(keys_of);
    lemma_keys_life(h, cfg, l, m, a);
    lemma_wire_life(h, cfg, l, m, a, ps, gens);
    lemma_tls_life(h, cfg, l, m, a);
    lemma_led_life(h, cfg, l, m, a, ps, gens);
}

proof fn lemma_unspent_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>)
    requires
        crate::spent::unspent(h, cfg, l, a),
        m.tp == l.tp && m.odcid == l.odcid,
    ensures
        crate::spent::unspent(h, cfg, m, a),
{
    hide(keys_of);
    lemma_keys_life(h, cfg, l, m, a);
    lemma_tls_life(h, cfg, l, m, a);
}

proof fn lemma_led_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        gens_led(h, cfg, l, a, ps, gens),
        m.tp == l.tp && m.odcid == l.odcid,
    ensures
        gens_led(h, cfg, m, a, ps, gens),
{
    hide(keys_of);
    lemma_keys_life(h, cfg, l, m, a);
    lemma_tls_life(h, cfg, l, m, a);
    assert forall|j: int| 0 <= j < ps.len() implies gen_ok(h, cfg, m, a, #[trigger] ps[j], gens[j]) by {
        assert(gen_ok(h, cfg, l, a, ps[j], gens[j]));
        let g = gens[j];
        if exists|at: int, off: nat, seen: nat| #[trigger] authentic(h, cfg, l, a, at, off, seen, g) {
            let (at, off, seen) = choose|at: int, off: nat, seen: nat| #[trigger] authentic(h, cfg, l, a, at, off, seen, g);
            assert(authentic(h, cfg, m, a, at, off, seen, g));
        }
    }
}

pub(crate) proof fn lemma_keys_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>)
    requires
        m.tp == l.tp && m.odcid == l.odcid,
    ensures
        forall|k: quic::payload::PacketKind, g: nat| #[trigger] keys_of(h, cfg, m, a, k, g) == keys_of(h, cfg, l, a, k, g),
{
    hide(tls);
    lemma_tls_life(h, cfg, l, m, a);
}

pub proof fn lemma_tls_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>)
    requires
        m.tp == l.tp,
    ensures
        tls(h, cfg, m, a) == tls(h, cfg, l, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_tls_life(h, cfg, l, m, a.drop_last());
    }
}

proof fn lemma_wire_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        forall|k: quic::payload::PacketKind, g: nat| #[trigger] keys_of(h, cfg, m, a, k, g) == keys_of(h, cfg, l, a, k, g),
    ensures
        wire(h, cfg, m, a, ps, gens) == wire(h, cfg, l, a, ps, gens),
    decreases ps.len(),
{
    hide(keys_of);
    if ps.len() > 0 && gens.len() == ps.len() {
        lemma_wire_life(h, cfg, l, m, a, ps.drop_last(), gens.drop_last());
    }
}

/// A life that did more: the new acts are what is left to show.
proof fn lemma_sealed_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, xs: Seq<Act>)
    requires
        dgrams_went(h, cfg, l),
        forall|i: int| 0 <= i < xs.len() ==> ((#[trigger] xs[i]) matches Act::Sent { at, ps, gens } ==> went_ok(h, cfg, l, l.acts + xs.take(i), at, ps, gens)),
    ensures
        dgrams_went(h, cfg, more(l, xs)),
{
    hide(went_ok);
    let m = more(l, xs);
    let n = l.acts.len() as int;
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, gens } ==> went_ok(h, cfg, m, m.acts.take(i), at, ps, gens)) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            if i < n {
                assert(m.acts[i] == l.acts[i]);
                assert(m.acts.take(i) =~= l.acts.take(i));
            } else {
                assert(m.acts[i] == xs[i - n]);
                assert(m.acts.take(i) =~= l.acts + xs.take(i - n));
            }
            lemma_sealed_life(h, cfg, l, m, m.acts.take(i), at, ps, gens);
        }
    }
}

/// Acts that add nothing to what was sent.
proof fn lemma_unsent(xs: Seq<Act>)
    requires
        sents(xs).len() == 0,
    ensures
        unsent(xs),
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(!(xs.last() is Sent));
        lemma_unsent(xs.drop_last());
        assert forall|i: int| 0 <= i < xs.len() implies !(#[trigger] xs[i] is Sent) by {
            assert(i < xs.len() - 1 ==> xs[i] == xs.drop_last()[i]);
        }
    }
}

/// A unit that sent nothing.
proof fn lemma_quiet_sealed(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Life>, b: Seq<Life>)
    requires
        lives_sealed(h, cfg, a),
        grows(a, b),
        none_sent(a, b),
    ensures
        lives_sealed(h, cfg, b),
{
    hide(went_ok);
    reveal(lives_sealed);
    assert forall|j: int| 0 <= j < b.len() implies dgrams_went(h, cfg, #[trigger] b[j]) by {
        if j < a.len() {
            let (l, m) = (a[j], b[j]);
            assert(life_grows(l, m));
            let xs = m.acts.skip(l.acts.len() as int);
            assert(m.acts =~= l.acts + xs);
            lemma_sents_more(l.acts, xs);
            lemma_unsent(xs);
            lemma_sealed_more(h, cfg, l, xs);
            lemma_went_as(h, cfg, more(l, xs), m);
        } else {
            lemma_unsent(b[j].acts);
        }
    }
}

/// `dgrams_went` reads a life's acts, `tp` and `odcid`.
pub proof fn lemma_went_as(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        dgrams_went(h, cfg, l),
        m.acts == l.acts && m.tp == l.tp && m.odcid == l.odcid,
    ensures
        dgrams_went(h, cfg, m),
{
    hide(went_ok);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, gens } ==> went_ok(h, cfg, m, m.acts.take(i), at, ps, gens)) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            assert(l.acts[i] == m.acts[i]);
            lemma_sealed_life(h, cfg, l, m, m.acts.take(i), at, ps, gens);
        }
    }
}

/// One transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_transmit_sealed(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        u is Transmit,
        world_ok(old, w),
        heard_ok(old, w),
        old.cfg == cfg,
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
        lives_sealed(h, cfg, w.ls),
        one_clock(h),
        crate::gens::slots_led(old, w),
        logs_ok(old, w),
    ensures
        lives_sealed(h, cfg, acts_next(old, u, new, w).ls),
{
    hide(went_ok);
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
    let (c, now) = (u->Transmit_slot, u->Transmit_now);
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let gs = unit_gens(old, c, now, new);
    let xs = sent_acts(n, old.slots[c].q, new.slots[c].q, k, gs);
    let j = w.who[c];
    assert(w.who.contains_key(c)) by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    let l = w.ls[j];
    assert(slot_told(old.hist, cfg, l, old.slots[c].q) && life_told(old.hist, cfg, l)) by {
        reveal(heard_ok);
    }
    assert(crate::gens::gens_told(old.hist, l.acts, old.slots[c].q)) by {
        reveal(crate::gens::slots_led);
    }
    assert(dgrams_went(h, cfg, l)) by {
        reveal(lives_sealed);
    }
    assert forall|i: int| 0 <= i < xs.len() implies ((#[trigger] xs[i]) matches Act::Sent { at, ps, gens } ==> went_ok(h, cfg, l, l.acts + xs.take(i), at, ps, gens)) by {
        lemma_unit_sealed(h, cfg, old, c, now, new, l, i);
    }
    lemma_sealed_more(h, cfg, l, xs);
    let w2 = acts_next(old, u, new, w);
    assert(w2.ls == w.ls.update(j, more(l, xs)));
    reveal(lives_sealed);
}

/// At every view of a run.
pub proof fn lemma_sealed_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        0 <= k <= units.len(),
    ensures
        lives_sealed(h, cfg, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        lemma_sealed_upto(h, cfg, run, units, k - 1);
        lemma_sealed_next(h, cfg, run, units, k - 1);
    } else {
        reveal(lives_sealed);
    }
}

proof fn lemma_sealed_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        0 <= i < units.len(),
        lives_sealed(h, cfg, led_of(run, units, i).0.ls),
    ensures
        lives_sealed(h, cfg, led_of(run, units, i + 1).0.ls),
{
    let (old, u, new, w) = (run[i], units[i], run[i + 1], led_of(run, units, i).0);
    lemma_led_step(h, cfg, run, units, i);
    assert(run_ok(h, cfg, run, units));
    crate::taken::lemma_prefix(h, cfg, run, units, i + 1);
    crate::compose::lemma_run_cfg(h, cfg, run, units, i);
    lemma_unit_next(h, cfg, run, units, i, old, u, new, w);
}

/// The step, the run out of sight.
#[verifier::spinoff_prover]
proof fn lemma_unit_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        0 <= i < units.len(),
        old == run[i] && u == units[i] && new == run[i + 1] && w == led_of(run, units, i).0,
        old.cfg == cfg,
        world_ok(old, w),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        new.hist == h.take(new.hist.len() as int) && new.hist.len() <= h.len(),
        grows(w.ls, led_of(run, units, i + 1).0.ls),
        lives_sealed(h, cfg, w.ls),
    ensures
        lives_sealed(h, cfg, led_of(run, units, i + 1).0.ls),
{
    hide(server_ok_run);
    let w2 = acts_next(old, u, new, w);
    let ls = led_of(run, units, i + 1).0.ls;
    assert(ls.len() == w2.ls.len() && forall|j: int| 0 <= j < ls.len() ==> #[trigger] ls[j].acts == w2.ls[j].acts && ls[j].tp == w2.ls[j].tp && ls[j].odcid
        == w2.ls[j].odcid) by {
        reveal(led_next);
    }
    if u is Transmit {
        lemma_wrote_upto(h, cfg, run, units, i);
        assert(heard_ok(old, w)) by { reveal(led_at) }
        assert(logs_ok(old, w)) by {
            crate::begun::lemma_sends_at(h, cfg, run, units, i);
        }
        crate::gens::lemma_slots_upto(h, cfg, run, units, i);
        lemma_transmit_sealed(h, cfg, old, u, new, w);
        reveal(lives_sealed);
        assert forall|j: int| 0 <= j < ls.len() implies dgrams_went(h, cfg, #[trigger] ls[j]) by {
            assert(ls[j].acts == w2.ls[j].acts);
            lemma_went_as(h, cfg, w2.ls[j], ls[j]);
        }
    } else {
        lemma_unit_silent(old, u, new, w);
        assert(none_sent(w.ls, ls)) by {
            assert forall|j: int| 0 <= j < ls.len() implies sents((#[trigger] ls[j]).acts) == if j < w.ls.len() {
                sents(w.ls[j].acts)
            } else {
                Seq::<Seq<SpecOutPacket>>::empty()
            } by {
                assert(ls[j].acts == w2.ls[j].acts);
            }
        }
        lemma_quiet_sealed(h, cfg, w.ls, ls);
    }
}

} // verus!
