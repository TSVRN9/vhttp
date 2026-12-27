//! No wait of an open connection goes past its idle timeout (RFC 9000 §10.1), as `Duty::Wake` has it (`idle_at`, the latest reading): the slot's
//! own idle term is `idle_end` of the acts (`slept::lemma_slot_wakes`), which goes by the client's one address, and `idle_at` by the
//! longest probe timeout of all the addresses, so it is no earlier.
#![allow(unused_imports)]
use quic::api_spec::conn_paths::tp_rest;
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_ack::stands;
use crate::home_pto::{lemma_seen_all, lemma_view_in, seen_all};
use crate::home_rtt::*;
use crate::home_unit::*;
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::answers;
use vstd::arithmetic::power2::pow2;

verus! {

/// Three probe timeouts of the path to `x`.
#[verifier::opaque]
spec fn thrice_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> int {
    3 * rtt_base(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt)
}

/// `y` is of a packet from `x`.
spec fn act_from(h: Seq<Ev>, y: Act, x: Addr) -> bool {
    match y {
        Act::Opened { at, .. } | Act::Refused { at, .. } => ev_peer(h[at]) == x,
        _ => false,
    }
}

/// One step of `longest_ptos`.
#[verifier::spinoff_prover]
proof fn lemma_long_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr)
    requires
        0 < n <= a.len(),
    ensures
        longest_ptos(h, cfg, l, a, n) >= longest_ptos(h, cfg, l, a, (n - 1) as nat),
        act_from(h, a[n - 1], x) ==> longest_ptos(h, cfg, l, a, n) >= thrice_to(h, cfg, l, a, x),
{
    hide(rtt);
    hide(tls);
    hide(their_mad);
    hide(rtt_base);
    reveal(thrice_to);
}

/// The longest of the addresses' is that of any one of them, or longer.
#[verifier::spinoff_prover]
proof fn lemma_long_has(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr)
    requires
        0 < n <= a.len(),
        act_from(h, a[0], x),
    ensures
        longest_ptos(h, cfg, l, a, n) >= thrice_to(h, cfg, l, a, x),
    decreases n,
{
    hide(longest_ptos);
    lemma_long_step(h, cfg, l, a, n, x);
    if n > 1 {
        lemma_long_has(h, cfg, l, a, (n - 1) as nat, x);
    }
}

/// Three probe timeouts of the one path are no more than the longest.
#[verifier::spinoff_prover]
proof fn lemma_three_long(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        homebody(h, a, x),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
    ensures
        three_ptos(h, cfg, l, a) <= longest_ptos(h, cfg, l, a, a.len()),
{
    hide(rtt);
    hide(tls);
    hide(their_mad);
    hide(rtt_base);
    hide(longest_ptos);
    hide(three_ptos);
    hide(current_path);
    lemma_home_path(h, cfg, l, a, x);
    crate::gone_waited::lemma_three(h, cfg, l, a, x);
    assert(home_act(h, a[0], x)) by {
        reveal(homebody);
    }
    lemma_long_has(h, cfg, l, a, a.len(), x);
    reveal(thrice_to);
}

proof fn lemma_backed(p: int, q: int, n: int)
    requires
        p <= q,
        0 <= n,
    ensures
        p * n <= q * n,
{
    assert(p * n <= q * n) by (nonlinear_arith)
        requires
            p <= q,
            0 <= n,
    ;
}

/// Of a client that stayed at one address, the idle timeout is no later than the latest it may be taken to be.
#[verifier::spinoff_prover]
proof fn lemma_idle_no_later(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        three_ptos(h, cfg, l, a) <= longest_ptos(h, cfg, l, a, a.len()),
        idle_at(h, cfg, l, a, true) == Some(t),
    ensures
        idle_end(h, cfg, l, a) matches Some(u) && u <= t,
{
    hide(tls);
    hide(their_tp);
    hide(longest_ptos);
    hide(three_ptos);
    hide(pto_count);
    hide(last_active);
    lemma_backed(three_ptos(h, cfg, l, a), longest_ptos(h, cfg, l, a, a.len()), pow2(pto_count(h, cfg, l, a)) as int);
}

/// The connection counts its idle time by the parameters that the acts tell, as `slept::lemma_view_tps` has it at the end of the run.
#[verifier::spinoff_prover]
proof fn lemma_view_theirs(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>, ls: Seq<Life>, c: ConnId, x: Addr)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        tps_as(w, ls),
        w.who.contains_key(c),
        tp_rest(s.slots[c].q.h3s.conn.hs.local_tp@, cfg.params@),
        crate::dropped::slot_sound(s.slots[c].q),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w, w.who[c], x),
    ensures
        tps_seen(h, cfg, ls[w.who[c]], fs[w.who[c]], s.slots[c].q),
{
    hide(their_tp);
    hide(their_mad);
    let j = w.who[c];
    let (q, l) = (s.slots[c].q, ls[j]);
    assert(0 <= j < w.ls.len() && l.tp == w.ls[j].tp);
    lemma_before_unit(h, cfg, l, s, w, fs, c, x);
    assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
        reveal(heard_ok);
    }
    assert(tls(h, cfg, l, fs[j]).1 == answers(q.log) && quictls::api_spec::qs_tls::params_ok(q.log, q.tls)) by {
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
    lemma_sound_told(q);
    lemma_theirs(q);
    reveal(tps_seen);
}

/// At view `k`, where a wait until `until` began.
#[verifier::spinoff_prover]
pub proof fn lemma_view_idle(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, until: Option<u64>, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        crate::settled::clocked_ok(run[k], Some(until)),
        run[k].slots.contains_key(c),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        hs_at(run[k].slots[c]),
        tp_rest(run[k].slots[c].q.h3s.conn.hs.local_tp@, cfg.params@),
        idle_at(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], true) == Some(t),
    ensures
        until matches Some(u) && u <= t,
{
    hide(server_ok_run);
    hide(tps_as);
    hide(led_of);
    hide(whole_of);
    hide(crate::slot_paths::slot_on_paths);
    hide(hs_at);
    hide(idle_at);
    hide(idle_end);
    hide(three_ptos);
    hide(longest_ptos);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k]);
    let j = w.who[c];
    let (l, a) = (ls[j], fs[j]);
    lemma_read_seen(h, cfg, run, units, k);
    lemma_view_in(h, cfg, run, units, k);
    lemma_view_theirs(h, cfg, s, w, fs, ls, c, x);
    lemma_read_times(h, cfg, run, units, k, c);
    lemma_read_counts(h, cfg, run, units, ls, k, c, x);
    assert(wait_seen(h, cfg, l, s, c, a, until, x)) by {
        reveal(wait_seen);
    }
    lemma_slot_wakes(h, cfg, l, s, c, a, until, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    assert(homebody(h, a, x) && a.len() > 0 && (a[0] is Opened || a[0] is Refused)) by {
        reveal(seen_all);
        reveal(stands);
    }
    lemma_three_long(h, cfg, l, a, x);
    lemma_idle_no_later(h, cfg, l, a, t);
    reveal(wakes_for);
}

} // verus!
