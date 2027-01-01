//! A unit's packets in the life of a client that stays at one address: after each entry of the log, the acts of the whole life so far
//! have the round trip that the connection's recovery has where the entry's steps end (`level`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::home_near::*;
use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::heard_step::act_of;
use crate::home::*;
use crate::home_ack::*;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::ruling::*;
use crate::late::*;
use crate::home_wait::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::lossless;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
use quic::datagram::{PathId, SpecOutPacket, SpecPlain};
use quic::codes::KEY_UPDATE_ERROR;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, tls_fold};
use quictls::glue::TlsCall;

verus! {

// =====================================================================================================================
// The marks
// =====================================================================================================================

/// Step `j` is where the steps stand once `c` ACK frames have begun since step `i`: the next to begin is the first from there.
pub proof fn lemma_nth_from(s: Seq<LdStep>, i: int, j: int, c: nat)
    requires
        0 <= i <= j <= s.len(),
        nameds(s.take(j)) == nameds(s.take(i)) + c,
    ensures
        nth_mark(s, false, i, c) == nth_mark(s, false, j, 0),
        j <= nth_mark(s, false, i, c) <= s.len(),
    decreases j - i,
{
    if i == j {
        lemma_nth_mono(s, false, j, 0, 0);
    } else {
        assert(s.take(i + 1).drop_last() =~= s.take(i));
        assert(s.take(i + 1).last() == s[i]);
        lemma_nameds_on(s, i + 1, j);
        if s[i].act is Named {
            lemma_nth_from(s, i + 1, j, (c - 1) as nat);
        } else {
            lemma_nth_from(s, i + 1, j, c);
        }
    }
}

/// Up to the next ACK frame's beginning, none begins.
pub proof fn lemma_nth_first(s: Seq<LdStep>, j: int, v: int)
    requires
        0 <= j <= v < nth_mark(s, false, j, 0),
        j <= s.len(),
    ensures
        v < s.len(),
        !(s[v].act is Named),
    decreases s.len() - j,
{
    lemma_nth_mono(s, false, j, 0, 0);
    if j < s.len() && v > j {
        lemma_nth_first(s, j + 1, v);
    }
}

// =====================================================================================================================
// The unit
// =====================================================================================================================

/// A unit that heard: the history `r` after it went from step `o` by calm steps to `m`'s end, then by the entries of `log` from the `n0`th,
/// at time `now`, the datagram `h[at]` and TLS's draw `h[rd]`; `b` are the acts before it, of the life `l`, `cnt` of them not recovery's.
pub struct Rx {
    pub h: Seq<Ev>,
    pub cfg: SpecConfig,
    pub l: Life,
    pub r: LdRun,
    pub addrs: Map<PathId, Addr>,
    pub p: PathId,
    pub x: Addr,
    pub o: int,
    pub b: Seq<Act>,
    pub m: LdRun,
    pub log: Seq<TlsCall>,
    pub n0: nat,
    pub at: int,
    pub rd: int,
    pub cnt: nat,
    pub now: u64,
}

impl Rx {
    /// The acts of the entries before the `k`th.
    pub open spec fn xs(&self, k: int) -> Seq<Act> {
        log_acts(self.log, self.n0 as int, k, self.at, self.rd, self.cnt)
    }

    pub open spec fn all(&self) -> Seq<Act> {
        self.xs(self.log.len() as int)
    }

    /// The acts of the whole life up to them.
    pub open spec fn laid(&self, k: int) -> Seq<Act> {
        weave(self.r, self.addrs, false, self.o, self.b, self.all(), self.xs(k).len() as int)
    }

    pub open spec fn z(&self) -> PathId {
        path_slot(self.p)
    }

    pub open spec fn time(&self) -> u64 {
        clamped(self.now, self.r.at(self.o).clock)
    }

    /// What the acts before the unit are to the history before it.
    #[verifier::opaque]
    pub open spec fn begun(&self) -> bool {
        &&& sync(self.h, self.cfg, self.l, self.b, self.r.at(self.o), self.z(), self.x)
        &&& given_too(self.h, self.cfg, self.l, self.b, self.r.at(self.o))
        &&& all_judged(self.h, self.b)
        &&& agrees(self.b, self.r, self.o)
        &&& tied(sents(self.r.steps), flights(self.h, self.b), self.addrs)
        &&& sents(self.r.steps.take(self.o)) == sents(self.r.steps)
        &&& apart_all(pkts(self.h, self.b))
        &&& homebody(self.h, self.b, self.x)
        &&& self.b.len() > 0 ==> (self.b[0] is Opened || self.b[0] is Refused) && time_of(self.h, self.b) == self.time()
        &&& self.b.len() == 0 ==> ev_now(self.h[self.at]) == self.time() && forall|v: int|
            0 <= v < self.m.steps.len() ==> no_frames((#[trigger] self.r.steps[v]).act)
        // a connection's log goes on with a packet
        &&& self.b.len() == 0 ==> self.n0 < self.log.len() && kept(self.log[self.n0 as int]) && !(self.log[self.n0 as int] is Fed)
        &&& tls(self.h, self.cfg, self.l, self.b) == tls_fold(self.cfg.chains, self.l.tp, self.log.take(self.n0 as int))
    }

    /// The history, and the log.
    #[verifier::opaque]
    pub open spec fn rx_runs(&self) -> bool {
        &&& ld_ok(self.r)
        &&& homed(self.r, self.z())
        &&& unreset(self.r)
        &&& one_addr(self.addrs, self.p, self.x)
        &&& 0 <= self.o <= self.m.steps.len() <= self.r.steps.len()
        &&& self.r.grew(self.m)
        &&& forall|v: int| self.o <= v < self.m.steps.len() ==> !((#[trigger] self.r.steps[v]).act is Named) && !(self.r.steps[v].act is Sample)
            && !(self.r.steps[v].act is Acked)
        &&& lossless(self.m, self.o)
        &&& self.n0 <= self.log.len()
        &&& acts_ok(self.cfg.chains, self.l.tp, self.log)
        &&& forall|k: int| 0 <= k <= self.log.len() ==> tls_fold(self.cfg.chains, self.l.tp, #[trigger] self.log.take(k)).1 == answers(self.log.take(k))
        &&& forall|k: int| self.n0 <= k < self.log.len() && (#[trigger] self.log[k]) is Fed ==> self.log[k]->Fed_rand == tls_rand(self.h, self.rd)
        &&& homebody(self.h, self.all(), self.x)
    }

    /// `e` is where the steps of the entries before the `k`th end.
    #[verifier::opaque]
    pub open spec fn cut(&self, k: int, e: LdRun) -> bool {
        &&& self.n0 <= k <= self.log.len()
        &&& log_ran(self.m, e, self.log.take(k), self.n0, self.now)
        &&& self.r.grew(e)
        &&& led_from(self.r, e.steps.len() as int)
    }

    /// What the acts say apart from loss recovery, `a` those up to the `k`th entry.
    #[verifier::opaque]
    pub open spec fn plain(&self, k: int, a: Seq<Act>) -> bool {
        &&& flights(self.h, a) == flights(self.h, self.b)
        &&& pkts(self.h, a) == pkts(self.h, self.b)
        &&& homebody(self.h, a, self.x)
        &&& a.len() > 0 ==> (a[0] is Opened || a[0] is Refused) && time_of(self.h, a) == self.time()
        &&& a.len() == 0 ==> self.b.len() == 0 && k == self.n0
        &&& tls(self.h, self.cfg, self.l, a) == tls_fold(self.cfg.chains, self.l.tp, self.log.take(k))
    }

    /// And of it.
    #[verifier::opaque]
    pub open spec fn level(&self, k: int, a: Seq<Act>, i: int) -> bool {
        &&& self.o <= i <= self.r.steps.len()
        &&& sync(self.h, self.cfg, self.l, a, self.r.at(i), self.z(), self.x)
        &&& all_judged(self.h, a)
        &&& agrees(a, self.r, i)
        &&& a.len() == 0 ==> forall|v: int| 0 <= v < i ==> no_frames((#[trigger] self.r.steps[v]).act)
        &&& nameds(self.r.steps.take(i)) == nameds(self.r.steps.take(self.o)) + marks_in(self.all(), false, self.xs(k).len() as int)
    }
}

// =====================================================================================================================
// The acts' own
// =====================================================================================================================

/// The acts of the entries before one are the first of all.
proof fn lemma_xs_grow(g: Rx, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        g.xs(i).len() <= g.xs(j).len(),
        forall|v: int| 0 <= v < g.xs(i).len() ==> #[trigger] g.xs(i)[v] == g.xs(j)[v],
    decreases j - i,
{
    if i < j {
        lemma_xs_grow(g, i, j - 1);
    }
}

/// Entry `k`'s act, if it is kept.
proof fn lemma_xs_at(g: Rx, k: int)
    requires
        g.n0 <= k < g.log.len(),
    ensures
        kept(g.log[k]) ==> g.xs(k + 1).len() == g.xs(k).len() + 1 && g.xs(k).len() < g.all().len() && g.all()[g.xs(k).len() as int] == act_of(
            g.log[k],
            g.at,
            g.rd,
            seen_acts(g.log, g.n0 as int, g.log[k], g.cnt),
        ),
        !kept(g.log[k]) ==> g.xs(k + 1) == g.xs(k),
{
    lemma_xs_grow(g, k + 1, g.log.len() as int);
    if kept(g.log[k]) {
        assert(g.xs(k + 1)[g.xs(k).len() as int] == act_of(g.log[k], g.at, g.rd, seen_acts(g.log, g.n0 as int, g.log[k], g.cnt)));
    }
}

/// Recovery's acts say nothing else.
proof fn lemma_rec_plain(g: Rx, k: int, a: Seq<Act>, ys: Seq<Act>)
    requires
        g.plain(k, a),
        a.len() > 0,
        forall|v: int| 0 <= v < ys.len() ==> is_rec(#[trigger] ys[v]) && !(ys[v] is Path),
    ensures
        g.plain(k, a + ys),
    decreases ys.len(),
{
    hide(tls::server::spec_on_crypto);
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|v: int| 0 <= v < zs.len() implies is_rec(#[trigger] zs[v]) && !(zs[v] is Path) by {
            assert(zs[v] == ys[v]);
        }
        lemma_rec_plain(g, k, a, zs);
        let (c, y) = (a + zs, ys.last());
        assert(is_rec(ys[ys.len() - 1]) && !(ys[ys.len() - 1] is Path));
        assert(a + ys =~= c.push(y));
        assert(c.push(y).drop_last() =~= c);
        lemma_home_push(g.h, c, y, g.x);
        reveal(Rx::plain);
        assert(flights(g.h, c.push(y)) =~= flights(g.h, c));
        assert(pkts(g.h, c.push(y)) =~= pkts(g.h, c));
    }
}

/// Entry `k` was not kept: TLS does not see it either.
proof fn lemma_skip_plain(g: Rx, k: int, a: Seq<Act>)
    requires
        g.begun(),
        g.plain(k, a),
        g.n0 <= k < g.log.len(),
        !kept(g.log[k]),
    ensures
        g.plain(k + 1, a),
{
    hide(tls::server::spec_on_crypto);
    reveal(Rx::plain);
    if a.len() == 0 {
        reveal(Rx::begun);
    }
    assert(g.log.take(k + 1).drop_last() =~= g.log.take(k));
    assert(g.log.take(k + 1).last() == g.log[k]);
}

/// Entry `k` was, as the act `y`.
#[verifier::spinoff_prover]
proof fn lemma_put_plain(g: Rx, k: int, a: Seq<Act>)
    requires
        g.rx_runs(),
        g.begun(),
        g.plain(k, a),
        g.n0 <= k < g.log.len(),
        kept(g.log[k]),
    ensures
        g.plain(k + 1, put(a, g.all()[g.xs(k).len() as int])),
        put(a, g.all()[g.xs(k).len() as int]) == a.push(moved(a, g.all()[g.xs(k).len() as int])),
        home_act(g.h, moved(a, g.all()[g.xs(k).len() as int]), g.x),
        g.log[k] is Got ==> time_of(g.h, a.push(moved(a, g.all()[g.xs(k).len() as int]))) == g.time(),
{
    hide(tls::server::spec_on_crypto);
    let e = g.log[k];
    let x = g.all()[g.xs(k).len() as int];
    lemma_xs_at(g, k);
    let y = moved(a, x);
    let b = a.push(y);
    assert(b.drop_last() =~= a);
    assert(home_act(g.h, x, g.x)) by {
        reveal(Rx::rx_runs);
        reveal(homebody);
    }
    lemma_home_push(g.h, a, y, g.x);
    assert(g.log.take(k + 1).drop_last() =~= g.log.take(k));
    assert(g.log.take(k + 1).last() == e);
    reveal(Rx::plain);
    assert(flights(g.h, b) =~= flights(g.h, a));
    assert(pkts(g.h, b) =~= pkts(g.h, a));
    assert(e is Fed ==> e->Fed_rand == tls_rand(g.h, g.rd)) by {
        reveal(Rx::rx_runs);
    }
    if a.len() > 0 {
        assert(b[0] == a[0]);
    } else {
        assert(ev_now(g.h[g.at]) == g.time() && !(e is Fed)) by {
            reveal(Rx::begun);
        }
    }
}

// =====================================================================================================================
// The history's
// =====================================================================================================================

/// From where an entry's steps end to the next ACK frame's first, no frame does anything.
proof fn lemma_between(g: Rx, k: int, e: LdRun)
    requires
        g.cut(k, e),
    ensures
        e.steps.len() <= nth_mark(g.r.steps, false, e.steps.len() as int, 0) <= g.r.steps.len(),
        run_acts(g.r, g.addrs, e.steps.len() as int, nth_mark(g.r.steps, false, e.steps.len() as int, 0)) == Seq::<Act>::empty(),
{
    reveal(Rx::cut);
    let j = e.steps.len() as int;
    let t = nth_mark(g.r.steps, false, j, 0);
    lemma_grew_refl(e);
    lemma_steps_kept(e, e, g.r);
    lemma_nth_mono(g.r.steps, false, j, 0, 0);
    assert forall|v: int| j <= v < t implies no_frames((#[trigger] g.r.steps[v]).act) by {
        if !no_frames(g.r.steps[v].act) {
            let n = choose|n: int| j <= n <= v && (#[trigger] g.r.steps[n]).act is Named;
            lemma_nth_first(g.r.steps, j, n);
        }
    }
    lemma_run_idle(g.r, g.addrs, j, t);
}

/// The steps of entry `k`.
proof fn lemma_cut_prev(g: Rx, k: int, e: LdRun) -> (d: LdRun)
    requires
        g.rx_runs(),
        g.cut(k + 1, e),
        g.n0 <= k,
    ensures
        g.cut(k, d),
        e.grew(d),
        entry_ran(d, e, g.log.take(k), g.log[k], g.now),
        g.n0 <= k < g.log.len(),
{
    let c = g.log.take(k + 1);
    assert(g.n0 <= k < g.log.len() && log_ran(g.m, e, c, g.n0, g.now) && g.r.grew(e) && led_from(g.r, e.steps.len() as int)) by {
        reveal(Rx::cut);
    }
    assert(c.drop_last() =~= g.log.take(k));
    assert(c.last() == g.log[k]);
    let d = choose|d: LdRun| log_ran(g.m, d, c.drop_last(), g.n0, g.now) && #[trigger] entry_ran(d, e, c.drop_last(), c.last(), g.now);
    assert(log_ran(g.m, d, c.drop_last(), g.n0, g.now) && entry_ran(d, e, c.drop_last(), c.last(), g.now)) by {
        reveal_with_fuel(log_ran, 1);
    }
    let (i, j) = (d.steps.len() as int, e.steps.len() as int);
    match g.log[k] {
        TlsCall::Got { p, seen, .. } => {
            let xs = of_kind(p.kind, p.frames);
            lemma_got_home(g, k);
            lemma_frames_led(d, e, xs, g.now, ack_tp_in(g.log.take(k).take(seen as int)));
        },
        _ => {
            lemma_idle_grew(d, e);
        },
    }
    lemma_grew_trans(d, e, g.r);
    lemma_steps_kept(d, e, g.r);
    assert(led_from(g.r, i)) by {
        assert forall|q: int| i <= q < g.r.steps.len() && !no_frames((#[trigger] g.r.steps[q]).act) implies exists|n: int|
            i <= n <= q && (#[trigger] g.r.steps[n]).act is Named by {
            if q < j {
                assert(g.r.steps[q] == e.steps[q]);
                if !(g.log[k] is Got) {
                    reveal(ld_idle);
                }
                let n = choose|n: int| i <= n <= q && (#[trigger] e.steps[n]).act is Named;
                assert(g.r.steps[n] == e.steps[n]);
            } else {
                let n = choose|n: int| j <= n <= q && (#[trigger] g.r.steps[n]).act is Named;
            }
        }
    }
    reveal(Rx::cut);
    d
}

/// The steps up to an earlier entry `k0`, a packet's, the last before the `k`th; and its own.
pub(crate) proof fn lemma_cut_back(g: Rx, k: int, e: LdRun, k0: int) -> (r: (LdRun, LdRun))
    requires
        g.rx_runs(),
        g.cut(k, e),
        g.n0 <= k0 < k,
        forall|v: int| k0 < v < k ==> !((#[trigger] g.log[v]) is Got),
    ensures
        g.cut(k0, r.0),
        entry_ran(r.0, r.1, g.log.take(k0), g.log[k0], g.now),
        ld_idle(r.1, e),
    decreases k,
{
    let d = lemma_cut_prev(g, k - 1, e);
    if k - 1 == k0 {
        lemma_idle_refl(e);
        (d, e)
    } else {
        assert(!(g.log[k - 1] is Got));
        let r = lemma_cut_back(g, k - 1, d, k0);
        lemma_idle_cat(r.1, d, e);
        r
    }
}

/// The packet of entry `k` brought no PATH_RESPONSE.
proof fn lemma_got_home(g: Rx, k: int)
    requires
        g.rx_runs(),
        g.n0 <= k < g.log.len(),
        g.log[k] is Got,
    ensures
        no_reply(g.log[k]->Got_p.frames),
        no_answer(of_kind(g.log[k]->Got_p.kind, g.log[k]->Got_p.frames)),
{
    lemma_xs_at(g, k);
    let x = g.all()[g.xs(k).len() as int];
    let p = g.log[k]->Got_p;
    assert(home_act(g.h, x, g.x)) by {
        reveal(Rx::rx_runs);
        reveal(homebody);
    }
    let xs = of_kind(p.kind, p.frames);
    assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]).1 is PathResponse) by {
        assert(!(p.frames[i] is PathResponse));
    }
}

/// Its ACK Delays were read by the parameters that the acts' TLS gave.
proof fn lemma_got_tp(g: Rx, k: int, a: Seq<Act>)
    requires
        g.rx_runs(),
        g.plain(k, a),
        g.n0 <= k < g.log.len(),
        g.log[k] is Got,
    ensures
        tp_is(g.h, g.cfg, g.l, a, ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int))),
{
    hide(tls::server::spec_on_crypto);
    let c = g.log.take(k);
    let s = g.log[k]->Got_seen as int;
    assert(may_follow(g.cfg.chains, g.l.tp, c, g.log[k])) by {
        reveal(Rx::rx_runs);
        reveal(acts_ok);
    }
    let d = g.log[k]->Got_d;
    assert(s <= k && forall|i: int| s <= i < k ==> got_from(#[trigger] c[i], d)) by {
        reveal(got_ok);
        reveal(may_take);
    }
    lemma_answers_got(c, s, d);
    let ev = answers(c);
    assert(tls(g.h, g.cfg, g.l, a).1 == ev) by {
        reveal(Rx::plain);
        reveal(Rx::rx_runs);
        assert(tls_fold(g.cfg.chains, g.l.tp, g.log.take(k)).1 == answers(g.log.take(k)));
    }
    lemma_tp_same(c);
    assert(ack_tp_in(c.take(s)) == ack_tp_in(c)) by {
        reveal(ack_tp_in);
    }
}

/// The parameters of a log and of the events it has.
pub proof fn lemma_tp_same(c: Seq<TlsCall>)
    ensures
        ack_tp_in(c).exp == their_tp(answers(c)).ack_delay_exponent,
        ack_tp_in(c).mad == their_mad(answers(c)),
{
    hide(quic::tp::rfc_transport_params);
    let ev = answers(c);
    crate::credit::lemma_params_same(ev);
    if let Some(b) = peer_params(ev) {
        quic::tp::theorem_peer_tp_wf(b);
    }
    reveal(ack_tp_in);
    let m = tp_in(c).max_ack_delay;
    assert(1u64 << 14 == 16384) by (bit_vector);
    assert(m < 16384);
    assert(quic::lifecycle::spec_ms_to_us(m) == (m * 1000) as u64);
}

pub proof fn lemma_answers_got(c: Seq<TlsCall>, s: int, d: Seq<u8>)
    requires
        0 <= s <= c.len(),
        forall|i: int| s <= i < c.len() ==> got_from(#[trigger] c[i], d),
    ensures
        answers(c.take(s)) == answers(c),
    decreases c.len() - s,
{
    if s == c.len() {
        assert(c.take(s) =~= c);
    } else {
        let b = c.drop_last();
        assert forall|i: int| s <= i < b.len() implies got_from(#[trigger] b[i], d) by {
            assert(b[i] == c[i]);
        }
        lemma_answers_got(b, s, d);
        assert(b.take(s) =~= c.take(s));
        assert(got_from(c[c.len() - 1], d));
        assert(answers(b) + Seq::<tls::flight::SpecTlsEvent>::empty() =~= answers(b));
    }
}

// =====================================================================================================================
// Entry by entry
// =====================================================================================================================

/// Recovery's acts of steps `i` to `j` keep the ledger.
proof fn lemma_judge_on(g: Rx, a: Seq<Act>, i: int, j: int)
    requires
        g.rx_runs(),
        g.begun(),
        flights(g.h, a) == flights(g.h, g.b),
        all_judged(g.h, a),
        agrees(a, g.r, i),
        0 <= i <= j <= g.r.steps.len(),
    ensures
        all_judged(g.h, join(a, run_acts(g.r, g.addrs, i, j))),
        agrees(join(a, run_acts(g.r, g.addrs, i, j)), g.r, j),
{
    let fs = flights(g.h, a);
    let n = g.r.steps.len() as int;
    lemma_sents_grow(g.r.steps, j, n);
    assert(g.r.steps.take(n) =~= g.r.steps);
    assert(fs.take(fs.len() as int) =~= fs);
    assert(ld_ok(g.r)) by {
        reveal(Rx::rx_runs);
    }
    assert(sent_by(g.h, a, g.r, j, fs, g.addrs)) by {
        reveal(Rx::begun);
        reveal(tied);
    }
    lemma_judged_add(g.h, a, g.r, g.addrs, i, j, fs, g.addrs);
}

/// Where the acts stand, in `home_ack`'s words.
pub(crate) proof fn lemma_stands(g: Rx, k: int, a: Seq<Act>, i: int)
    requires
        g.rx_runs(),
        g.begun(),
        g.plain(k, a),
        g.level(k, a, i),
        a.len() > 0,
    ensures
        stands(g.h, a, g.r, i, g.addrs, g.p, g.x),
        slot_addr(g.addrs, g.z()) == g.x,
{
    reveal(Rx::rx_runs);
    reveal(Rx::begun);
    reveal(Rx::plain);
    reveal(Rx::level);
    let n = g.r.steps.len() as int;
    lemma_sents_grow(g.r.steps, g.o, i);
    lemma_sents_grow(g.r.steps, i, n);
    assert(g.r.steps.take(n) =~= g.r.steps);
    assert(sents(g.r.steps.take(i)) =~= sents(g.r.steps)) by {
        let c = sents(g.r.steps.take(i));
        assert(c.take(c.len() as int) =~= c);
        assert(sents(g.r.steps).take(c.len() as int) =~= sents(g.r.steps));
    }
    reveal(stands);
    lemma_slot_addr(g);
}

proof fn lemma_slot_addr(g: Rx)
    requires
        one_addr(g.addrs, g.p, g.x),
    ensures
        slot_addr(g.addrs, g.z()) == g.x,
{
    assert(holds_slot(g.addrs, g.z(), g.p));
}

/// Nothing sent since the unit began, the clock is where it was.
pub(crate) proof fn lemma_clock_same(g: Rx, i: int)
    requires
        g.rx_runs(),
        g.begun(),
        g.o <= i <= g.r.steps.len(),
    ensures
        g.r.at(i).clock == g.r.at(g.o).clock,
{
    reveal(Rx::rx_runs);
    reveal(Rx::begun);
    let s = g.r.steps;
    let n = s.len() as int;
    assert forall|v: int| g.o <= v < i implies !((#[trigger] s[v]).act is Sent) by {
        lemma_sents_grow(s, g.o, v);
        quic::api_spec::ld_fate::lemma_sents_take(s, v);
        lemma_sents_grow(s, v + 1, n);
        assert(s.take(n) =~= s);
    }
    lemma_rest_range(g.r, g.o, i, PacketKind::OneRtt);
}

/// Entry `k` is a packet.
proof fn lemma_got_sync(g: Rx, k: int, d: LdRun, e: LdRun, a: Seq<Act>)
    requires
        g.rx_runs(),
        g.begun(),
        g.cut(k, d),
        g.cut(k + 1, e),
        e.grew(d),
        entry_ran(d, e, g.log.take(k), g.log[k], g.now),
        g.n0 <= k < g.log.len(),
        g.log[k] is Got,
        g.plain(k, a),
        g.level(k, a, d.steps.len() as int),
    ensures
        sync(
            g.h,
            g.cfg,
            g.l,
            a.push(moved(a, g.all()[g.xs(k).len() as int])) + run_acts(g.r, g.addrs, d.steps.len() as int, e.steps.len() as int),
            g.r.at(e.steps.len() as int),
            g.z(),
            g.x,
        ),
{
    let y = moved(a, g.all()[g.xs(k).len() as int]);
    let p = g.log[k]->Got_p;
    let tp = ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int));
    let i = d.steps.len() as int;
    lemma_xs_at(g, k);
    lemma_put_plain(g, k, a);
    lemma_got_home(g, k);
    assert(g.r.grew(e) && ld_ok(g.r) && homed(g.r, g.z()) && one_addr(g.addrs, g.p, g.x) && homebody(g.h, a, g.x)) by {
        reveal(Rx::cut);
        reveal(Rx::rx_runs);
        reveal(Rx::plain);
    }
    lemma_grew_trans(d, e, g.r);
    assert(took(g.r, d, e, y, g.now, tp));
    lemma_slot_addr(g);
    lemma_grew_refl(d);
    lemma_before(d, d, g.r);
    lemma_before(d, e, g.r);
    assert(sync(g.h, g.cfg, g.l, a, g.r.at(i), g.z(), g.x) && all_judged(g.h, a) && g.o <= i <= g.r.steps.len() && (a.len() == 0 ==> forall|v: int|
        0 <= v < i ==> no_frames((#[trigger] g.r.steps[v]).act))) by {
        reveal(Rx::level);
    }
    if exists|v: int| 0 <= v < p.frames.len() && (#[trigger] p.frames[v]) is Ack {
        if a.len() == 0 {
            lemma_steps_kept(d, d, g.r);
            let xs = of_kind(p.kind, p.frames);
            assert forall|v: int| 0 <= v < d.steps.len() implies no_frames((#[trigger] d.steps[v]).act) by {
                assert(g.r.steps[v] == d.steps[v]);
            }
            lemma_first_ackless(d, e, xs, g.now, tp);
            let v = choose|v: int| 0 <= v < p.frames.len() && (#[trigger] p.frames[v]) is Ack;
            assert(xs[v].1 is Ack);
        }
        lemma_stands(g, k, a, i);
        lemma_got_tp(g, k, a);
        lemma_clock_same(g, i);
        lemma_packet_ack(g.h, g.cfg, g.l, a, y, g.r, d, e, g.addrs, g.p, g.x, g.now, tp);
    } else {
        lemma_packet_quiet(g.h, g.cfg, g.l, a, y, g.r, d, e, g.addrs, g.z(), g.x, g.now, tp);
    }
}

/// Entry `k` is none: no step of recovery is a frame's.
#[verifier::spinoff_prover]
proof fn lemma_idle_sync(g: Rx, k: int, d: LdRun, e: LdRun, a: Seq<Act>, ys: Seq<Act>)
    requires
        g.rx_runs(),
        g.cut(k + 1, e),
        ld_idle(d, e),
        sync(g.h, g.cfg, g.l, a, g.r.at(d.steps.len() as int), g.z(), g.x),
        forall|v: int| 0 <= v < ys.len() ==> mute_act(#[trigger] ys[v]) && !(ys[v] is Acked) && !(ys[v] is Sent) && !(ys[v] is Lost)
            && !(ys[v] is Counted),
    ensures
        run_acts(g.r, g.addrs, d.steps.len() as int, e.steps.len() as int) == Seq::<Act>::empty(),
        sync(g.h, g.cfg, g.l, a + ys, g.r.at(e.steps.len() as int), g.z(), g.x),
        forall|v: int| d.steps.len() <= v < e.steps.len() ==> no_frames((#[trigger] g.r.steps[v]).act),
{
    let (i, j) = (d.steps.len() as int, e.steps.len() as int);
    reveal(Rx::cut);
    reveal(Rx::rx_runs);
    lemma_idle_grew(d, e);
    lemma_steps_kept(d, e, g.r);
    assert forall|v: int| i <= v < j implies no_frames((#[trigger] g.r.steps[v]).act) by {
        reveal(ld_idle);
        assert(no_frames(e.steps[v].act));
    }
    lemma_run_idle(g.r, g.addrs, i, j);
    lemma_mute_add(g.h, g.cfg, g.l, a, ys, g.x);
    assert(sync(g.h, g.cfg, g.l, a + ys, g.r.at(i), g.z(), g.x)) by {
        reveal(sync);
        lemma_waits_add(g.h, g.cfg, g.l, a, ys, g.r.at(i));
        lemma_rulings_add(g.h, g.cfg, g.l, g.x, a, ys);
        lemma_nears_add(g.h, g.cfg, g.l, a, ys, g.r.at(i), g.x);
    }
    lemma_slot_addr(g);
    lemma_timely_none(g.h, g.cfg, g.l, a + ys, g.r, i, j);
    lemma_calm_range(g.h, g.cfg, g.l, a + ys, g.r, i, j, g.addrs, g.z(), g.x);
    assert(a + ys + Seq::<Act>::empty() =~= a + ys);
}

/// How many ACK frames began by the end of entry `k`'s steps.
proof fn lemma_entry_count(g: Rx, k: int, d: LdRun, e: LdRun)
    requires
        g.rx_runs(),
        g.cut(k + 1, e),
        e.grew(d),
        entry_ran(d, e, g.log.take(k), g.log[k], g.now),
        g.n0 <= k < g.log.len(),
    ensures
        nameds(g.r.steps.take(e.steps.len() as int)) + marks_in(g.all(), false, g.xs(k).len() as int) == nameds(g.r.steps.take(d.steps.len() as int)) + marks_in(
            g.all(),
            false,
            g.xs(k + 1).len() as int,
        ),
{
    lemma_xs_at(g, k);
    assert(g.r.grew(e)) by {
        reveal(Rx::cut);
    }
    lemma_steps_kept(d, e, g.r);
    assert(g.r.steps.take(e.steps.len() as int) =~= e.steps);
    assert(g.r.steps.take(d.steps.len() as int) =~= d.steps);
    match g.log[k] {
        TlsCall::Got { p, seen, .. } => {
            lemma_got_home(g, k);
            lemma_frames_count(d, e, of_kind(p.kind, p.frames), g.now, ack_tp_in(g.log.take(k).take(seen as int)));
            lemma_acks_count(p.kind, p.frames);
        },
        _ => {
            lemma_idle_count(d, e);
        },
    }
}

/// The acts laid at the steps' ends are the whole life's.
proof fn lemma_laid_next(g: Rx, k: int, d: LdRun, e: LdRun)
    requires
        g.rx_runs(),
        g.cut(k, d),
        g.cut(k + 1, e),
        e.grew(d),
        entry_ran(d, e, g.log.take(k), g.log[k], g.now),
        g.n0 <= k < g.log.len(),
        g.o <= d.steps.len(),
        nameds(g.r.steps.take(d.steps.len() as int)) == nameds(g.r.steps.take(g.o)) + marks_in(g.all(), false, g.xs(k).len() as int),
        kept(g.log[k]),
    ensures
        g.laid(k + 1) == join(
            put(g.laid(k), g.all()[g.xs(k).len() as int]),
            run_acts(g.r, g.addrs, d.steps.len() as int, e.steps.len() as int),
        ),
{
    let (i, j, c) = (d.steps.len() as int, e.steps.len() as int, g.xs(k).len() as int);
    let s = g.r.steps;
    lemma_xs_at(g, k);
    lemma_entry_count(g, k, d, e);
    lemma_between(g, k, d);
    lemma_between(g, k + 1, e);
    assert(g.r.grew(e)) by {
        reveal(Rx::cut);
    }
    lemma_steps_kept(d, e, g.r);
    assert(0 <= g.o) by {
        reveal(Rx::rx_runs);
    }
    let (m0, m1) = (marks_in(g.all(), false, c), marks_in(g.all(), false, c + 1));
    lemma_nth_from(s, g.o, i, m0);
    lemma_nth_from(s, g.o, j, m1);
    let (s0, s1) = (stop(g.r, false, g.o, g.all(), c), stop(g.r, false, g.o, g.all(), c + 1));
    lemma_nth_mono(s, false, g.o, m0, m1);
    lemma_run_split(g.r, g.addrs, i, s0, s1);
    lemma_run_split(g.r, g.addrs, i, j, s1);
    assert(run_acts(g.r, g.addrs, s0, s1) =~= run_acts(g.r, g.addrs, i, j));
}

/// Steps that lose nothing go by any delay.
#[verifier::spinoff_prover]
proof fn lemma_first_delays(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: LdRun, e: LdRun, o: int)
    requires
        0 <= o <= m.steps.len(),
        lossless(m, o),
        r.grew(m),
        ld_idle(m, e),
        forall|v: int| 0 <= v < e.steps.len() ==> (#[trigger] e.steps[v]) == r.steps[v],
    ensures
        crate::late::delays_as(h, cfg, l, a, r, o, e.steps.len() as int),
{
    lemma_grew_refl(m);
    lemma_steps_kept(m, m, r);
    reveal(crate::late::delays_as);
    assert forall|v: int| o <= v < e.steps.len() implies !((#[trigger] r.steps[v]).act is Lost) && !(r.steps[v].act is Evicted) by {
        if v < m.steps.len() {
            reveal(lossless);
            assert(r.steps[v] == m.steps[v]);
        } else {
            reveal(ld_idle);
            assert(r.steps[v] == e.steps[v]);
            assert(no_frames(e.steps[v].act));
        }
    }
}

/// The steps before the first entry lose nothing.
#[verifier::spinoff_prover]
proof fn lemma_first_timely(g: Rx, e: LdRun)
    requires
        g.rx_runs(),
        g.begun(),
        ld_idle(g.m, e),
        g.r.grew(e),
        g.m.steps.len() <= e.steps.len() <= g.r.steps.len(),
        forall|v: int| 0 <= v < e.steps.len() ==> (#[trigger] e.steps[v]) == g.r.steps[v],
    ensures
        timely(g.h, g.cfg, g.l, g.b, g.r, g.o, e.steps.len() as int),
{
    let (o, j, s, m) = (g.o, e.steps.len() as int, g.r.steps, g.m);
    assert forall|v: int| m.steps.len() <= v < j implies no_frames((#[trigger] s[v]).act) by {
        reveal(ld_idle);
        assert(no_frames(e.steps[v].act));
    }
    assert(0 <= o <= m.steps.len() && ld_ok(g.r) && g.r.grew(m) && lossless(m, o)) by {
        reveal(Rx::rx_runs);
    }
    lemma_grew_refl(m);
    lemma_steps_kept(m, m, g.r);
    let t = time_of(g.h, g.b);
    assert forall|v: int| o <= v < j implies ((#[trigger] s[v]).act matches LdAct::Lost { now, .. } ==> now <= t) by {
        if v < m.steps.len() {
            reveal(lossless);
            assert(s[v] == m.steps[v]);
        }
    }
    assert forall|v: int| o <= v < j implies !((#[trigger] s[v]).act is Evicted) by {
        if v < m.steps.len() {
            reveal(lossless);
            assert(s[v] == m.steps[v]);
        } else {
            reveal(ld_idle);
            assert(s[v] == e.steps[v]);
        }
    }
    reveal(Rx::begun);
    lemma_first_delays(g.h, g.cfg, g.l, g.b, g.r, m, e, o);
    lemma_timely(g.h, g.cfg, g.l, g.b, g.r, o, j, flights(g.h, g.b), g.addrs, t);
}

/// Before the first entry.
#[verifier::spinoff_prover]
proof fn lemma_level_first(g: Rx, e: LdRun)
    requires
        g.rx_runs(),
        g.begun(),
        g.cut(g.n0 as int, e),
    ensures
        g.plain(g.n0 as int, g.laid(g.n0 as int)),
        g.level(g.n0 as int, g.laid(g.n0 as int), e.steps.len() as int),
        g.laid(g.n0 as int) == join(g.b, run_acts(g.r, g.addrs, g.o, e.steps.len() as int)),
        forall|v: int| g.o <= v < e.steps.len() ==> !((#[trigger] g.r.steps[v]).act is Lost) && !(g.r.steps[v].act is Evicted),
{
    let (k, j, o) = (g.n0 as int, e.steps.len() as int, g.o);
    let s = g.r.steps;
    assert(ld_idle(g.m, e) && g.r.grew(e)) by {
        reveal(Rx::cut);
        reveal(log_ran);
    }
    lemma_idle_grew(g.m, e);
    lemma_steps_kept(g.m, e, g.r);
    assert(ld_ok(g.r) && homed(g.r, g.z()) && 0 <= o <= g.m.steps.len() <= j && one_addr(g.addrs, g.p, g.x)) by {
        reveal(Rx::rx_runs);
    }
    assert forall|v: int| o <= v < j implies !((#[trigger] s[v]).act is Named) && !(s[v].act is Sample) && !(s[v].act is Reset)
        && !(s[v].act is Acked) by {
        reveal(Rx::rx_runs);
        reveal(unreset);
        if v >= g.m.steps.len() {
            reveal(ld_idle);
            assert(no_frames(e.steps[v].act));
        }
    }
    assert forall|v: int| o <= v < j implies !((#[trigger] s[v]).act is Lost) && !(s[v].act is Evicted) by {
        reveal(Rx::rx_runs);
        reveal(lossless);
        if v >= g.m.steps.len() {
            reveal(ld_idle);
            assert(no_frames(e.steps[v].act));
        } else {
            assert(g.m.steps[v] == s[v]) by {
                reveal(quic::api_spec::ld_run::LdRun::grew);
                assert(g.r.steps.take(g.m.steps.len() as int)[v] == s[v]);
            }
        }
    }
    lemma_nameds_on(s, o, j);
    lemma_nth_from(s, o, j, 0);
    lemma_between(g, k, e);
    let t = stop(g.r, false, o, g.all(), 0);
    lemma_run_split(g.r, g.addrs, o, j, t);
    let ys = run_acts(g.r, g.addrs, o, j);
    assert(run_acts(g.r, g.addrs, o, t) =~= ys);
    let a = g.laid(k);
    assert(a == join(g.b, ys));
    lemma_slot_addr(g);
    assert(sync(g.h, g.cfg, g.l, g.b, g.r.at(o), g.z(), g.x) && all_judged(g.h, g.b) && agrees(g.b, g.r, o)) by {
        reveal(Rx::begun);
    }
    lemma_first_timely(g, e);
    lemma_calm_range(g.h, g.cfg, g.l, g.b, g.r, o, j, g.addrs, g.z(), g.x);
    lemma_judge_on(g, g.b, o, j);
    assert(g.plain(k, g.b)) by {
        reveal(Rx::begun);
        reveal(Rx::plain);
    }
    if g.b.len() == 0 {
        assert forall|v: int| 0 <= v < j implies no_frames((#[trigger] s[v]).act) by {
            reveal(Rx::begun);
            if v >= g.m.steps.len() {
                reveal(ld_idle);
                assert(no_frames(e.steps[v].act));
            }
        }
        lemma_run_idle(g.r, g.addrs, o, j);
        assert(g.b + ys =~= g.b);
    } else {
        lemma_steps_rec(g.r, g.addrs, o, j);
        lemma_rec_plain(g, k, g.b, ys);
    }
    reveal(Rx::level);
}

/// After the entries before the `k`th, whose steps end where `e` does, the acts so far have the round trip that recovery has.
pub proof fn lemma_level(g: Rx, k: int, e: LdRun)
    requires
        g.rx_runs(),
        g.begun(),
        g.cut(k, e),
    ensures
        g.plain(k, g.laid(k)),
        g.level(k, g.laid(k), e.steps.len() as int),
    decreases k,
{
    assert(g.n0 <= k) by {
        reveal(Rx::cut);
    }
    if k == g.n0 {
        lemma_level_first(g, e);
    } else {
        let d = lemma_cut_prev(g, k - 1, e);
        lemma_level(g, k - 1, d);
        if kept(g.log[k - 1]) {
            lemma_level_kept(g, k - 1, d, e);
        } else {
            lemma_level_skip(g, k - 1, d, e);
        }
    }
}

proof fn lemma_level_skip(g: Rx, k: int, d: LdRun, e: LdRun)
    requires
        g.rx_runs(),
        g.begun(),
        g.cut(k, d),
        g.cut(k + 1, e),
        e.grew(d),
        entry_ran(d, e, g.log.take(k), g.log[k], g.now),
        g.n0 <= k < g.log.len(),
        g.plain(k, g.laid(k)),
        g.level(k, g.laid(k), d.steps.len() as int),
        !kept(g.log[k]),
    ensures
        g.plain(k + 1, g.laid(k + 1)),
        g.level(k + 1, g.laid(k + 1), e.steps.len() as int),
{
    let (a, i, j) = (g.laid(k), d.steps.len() as int, e.steps.len() as int);
    lemma_xs_at(g, k);
    lemma_skip_plain(g, k, a);
    lemma_entry_count(g, k, d, e);
    assert(g.r.grew(e)) by {
        reveal(Rx::cut);
    }
    lemma_steps_kept(d, e, g.r);
    reveal(Rx::level);
    lemma_idle_sync(g, k, d, e, a, Seq::empty());
    assert(a + Seq::<Act>::empty() =~= a);
    assert(flights(g.h, a) == flights(g.h, g.b)) by {
        reveal(Rx::plain);
    }
    lemma_judge_on(g, a, i, j);
}

#[verifier::spinoff_prover]
proof fn lemma_level_kept(g: Rx, k: int, d: LdRun, e: LdRun)
    requires
        g.rx_runs(),
        g.begun(),
        g.cut(k, d),
        g.cut(k + 1, e),
        e.grew(d),
        entry_ran(d, e, g.log.take(k), g.log[k], g.now),
        g.n0 <= k < g.log.len(),
        g.plain(k, g.laid(k)),
        g.level(k, g.laid(k), d.steps.len() as int),
        kept(g.log[k]),
    ensures
        g.plain(k + 1, g.laid(k + 1)),
        g.level(k + 1, g.laid(k + 1), e.steps.len() as int),
{
    let (a, i, j) = (g.laid(k), d.steps.len() as int, e.steps.len() as int);
    let x = g.all()[g.xs(k).len() as int];
    let y = moved(a, x);
    let ys = run_acts(g.r, g.addrs, i, j);
    let b = a.push(y);
    assert(g.r.grew(e)) by {
        reveal(Rx::cut);
    }
    lemma_steps_kept(d, e, g.r);
    assert(g.o <= i && sync(g.h, g.cfg, g.l, a, g.r.at(i), g.z(), g.x) && all_judged(g.h, a) && agrees(a, g.r, i) && nameds(g.r.steps.take(i)) == nameds(
        g.r.steps.take(g.o),
    ) + marks_in(g.all(), false, g.xs(k).len() as int)) by {
        reveal(Rx::level);
    }
    lemma_xs_at(g, k);
    lemma_put_plain(g, k, a);
    lemma_entry_count(g, k, d, e);
    lemma_laid_next(g, k, d, e);
    assert(g.laid(k + 1) == b + ys);
    if g.log[k] is Got {
        lemma_got_sync(g, k, d, e, a);
    } else {
        assert(a + seq![y] =~= b);
        lemma_idle_sync(g, k, d, e, a, seq![y]);
        assert(b + ys =~= b);
    }
    lemma_judged_put(g.h, a, x);
    assert(0 <= g.o) by {
        reveal(Rx::rx_runs);
    }
    assert(flights(g.h, b) == flights(g.h, g.b)) by {
        reveal(Rx::plain);
    }
    lemma_judge_on(g, b, i, j);
    lemma_steps_rec(g.r, g.addrs, i, j);
    lemma_rec_plain(g, k + 1, b, ys);
    reveal(Rx::level);
}

/// The whole unit.
pub proof fn lemma_unit_level(g: Rx)
    requires
        g.rx_runs(),
        g.begun(),
        log_ran(g.m, g.r, g.log, g.n0, g.now),
    ensures
        ({
            let a = woven(g.r, g.addrs, false, g.o, g.b, g.all());
            &&& sync(g.h, g.cfg, g.l, a, g.r.now_state(), g.z(), g.x)
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& time_of(g.h, a) == g.time()
        }),
        stop(g.r, false, g.o, g.all(), g.all().len() as int) == g.r.steps.len(),
{
    let (n, len) = (g.log.len() as int, g.r.steps.len() as int);
    assert(g.log.take(n) =~= g.log);
    lemma_grew_refl(g.r);
    assert(g.cut(n, g.r)) by {
        reveal(Rx::rx_runs);
        reveal(Rx::cut);
    }
    lemma_level(g, n, g.r);
    let a = g.laid(n);
    let c = g.all().len() as int;
    assert(0 <= g.o <= len) by {
        reveal(Rx::rx_runs);
    }
    assert(sync(g.h, g.cfg, g.l, a, g.r.at(len), g.z(), g.x) && nameds(g.r.steps.take(len)) == nameds(g.r.steps.take(g.o)) + marks_in(
        g.all(),
        false,
        c,
    )) by {
        reveal(Rx::level);
    }
    lemma_nth_from(g.r.steps, g.o, len, marks_in(g.all(), false, c));
    assert(stop(g.r, false, g.o, g.all(), c) == len);
    assert(a.len() > 0 && (a[0] is Opened || a[0] is Refused) && time_of(g.h, a) == g.time()) by {
        reveal(Rx::plain);
        reveal(Rx::begun);
    }
    assert(run_acts(g.r, g.addrs, len, len) =~= Seq::<Act>::empty());
    assert(a + Seq::<Act>::empty() =~= a);
}

// =====================================================================================================================
// What one look lost
// =====================================================================================================================

/// Steps that lose nothing put no loss.
proof fn lemma_lossless_acts(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Lost) && !(r.steps[v].act is Evicted),
        0 <= i,
    ensures
        forall|u: int| 0 <= u < run_acts(r, addrs, i, j).len() ==> !((#[trigger] run_acts(r, addrs, i, j)[u]) is Lost),
    decreases j - i,
{
    if j <= i || j <= 0 || j > r.steps.len() {
    } else {
        lemma_lossless_acts(r, addrs, i, j - 1);
        let w = j - 1;
        let act = r.steps[w].act;
        assert(!(act is Lost) && !(act is Evicted));
        let y = step_acts(r.at(w), act, r.steps[w].to, addrs);
        assert forall|u: int| 0 <= u < y.len() implies !((#[trigger] y[u]) is Lost) by {
            if act is Pump && u > 0 {
                let v = r.at(w).v;
                let t = r.steps[w].to.v;
                let b = v.backlog[0];
                let q = crate::woven::persist_acts(t, b, addrs, b.next + 1int);
                lemma_persists_only(t, b, addrs, b.next + 1int);
                assert(y[u] == q[u - 1]);
            }
        }
    }
}

proof fn lemma_persists_only(v: quic::api_spec::conn_api::SpecRecovery, b: quic::api_spec::conn_api::SpecRecBatch, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|u: int| 0 <= u < crate::woven::persist_acts(v, b, addrs, n).len() ==> (#[trigger] crate::woven::persist_acts(v, b, addrs, n)[u]) is Persist,
    decreases n,
{
    if n > 0 {
        lemma_persists_only(v, b, addrs, n - 1);
    }
}

/// The unit's datagram keeps a looked and swept list so: what a packet's ACK frames lost of one space by one frame has only losses
/// between, and no other entry loses (`master::lost_together`'s second arm).
#[verifier::spinoff_prover]
pub proof fn lemma_level_looked(g: Rx, k: int, e: LdRun)
    requires
        g.rx_runs(),
        g.begun(),
        g.cut(k, e),
        crate::home_look::looked(g.h, g.cfg, g.l, g.b),
        crate::home_look::swept(g.h, g.cfg, g.l, g.b),
    ensures
        crate::home_look::looked(g.h, g.cfg, g.l, g.laid(k)),
        crate::home_look::swept(g.h, g.cfg, g.l, g.laid(k)),
    decreases k,
{
    hide(tls::server::spec_on_crypto);
    assert(g.n0 <= k) by {
        reveal(Rx::cut);
    }
    assert(0 <= g.o) by {
        reveal(Rx::rx_runs);
    }
    if k == g.n0 {
        lemma_level_first(g, e);
        if g.b.len() > 0 {
            let j = e.steps.len() as int;
            let ys = run_acts(g.r, g.addrs, g.o, j);
            lemma_lossless_acts(g.r, g.addrs, g.o, j);
            lemma_steps_rec(g.r, g.addrs, g.o, j);
            assert forall|u: int| 0 <= u < ys.len() implies !((#[trigger] ys[u]) is Lost) && !(ys[u] is Sent) by {
                assert(is_rec(ys[u]));
            }
            lemma_level(g, k, e);
            assert forall|u: int| 0 <= u < ys.len() implies crate::home_look::inert(#[trigger] ys[u]) by {
                assert(is_rec(ys[u]));
            }
            assert(homebody(g.h, g.b + ys, g.x) && (g.b[0] is Opened || g.b[0] is Refused)) by {
                reveal(Rx::plain);
                reveal(Rx::begun);
            }
            crate::home_look::lemma_looked_inert(g.h, g.cfg, g.l, g.b, ys, g.x);
        }
        return;
    }
    let w = k - 1;
    let d = lemma_cut_prev(g, w, e);
    lemma_level_looked(g, w, d);
    lemma_level(g, w, d);
    lemma_xs_at(g, w);
    if !kept(g.log[w]) {
        assert(g.laid(k) == g.laid(w));
        return;
    }
    let (a, i, j) = (g.laid(w), d.steps.len() as int, e.steps.len() as int);
    let x = g.all()[g.xs(w).len() as int];
    let y = moved(a, x);
    let ys = run_acts(g.r, g.addrs, i, j);
    let b = a.push(y);
    assert(g.r.grew(e)) by {
        reveal(Rx::cut);
    }
    lemma_steps_kept(d, e, g.r);
    assert(g.o <= i && i <= g.r.steps.len() && sync(g.h, g.cfg, g.l, a, g.r.at(i), g.z(), g.x) && nameds(g.r.steps.take(i)) == nameds(g.r.steps.take(g.o))
        + marks_in(g.all(), false, g.xs(w).len() as int) && (a.len() == 0 ==> forall|v: int| 0 <= v < i ==> no_frames((#[trigger] g.r.steps[v]).act))) by {
        reveal(Rx::level);
    }
    lemma_put_plain(g, w, a);
    lemma_entry_count(g, w, d, e);
    lemma_laid_next(g, w, d, e);
    assert(g.laid(k) == b + ys);
    lemma_level(g, k, e);
    assert(homebody(g.h, b + ys, g.x) && ((b + ys)[0] is Opened || (b + ys)[0] is Refused)) by {
        reveal(Rx::plain);
    }
    lemma_steps_rec(g.r, g.addrs, i, j);
    assert(!(y is Lost) && !(y is Sent));
    let mut idle = !(g.log[w] is Got);
    if g.log[w] is Got {
        let p = g.log[w]->Got_p;
        let tp = ack_tp_in(g.log.take(w).take(g.log[w]->Got_seen as int));
        lemma_got_home(g, w);
        assert(g.r.grew(e) && ld_ok(g.r) && homed(g.r, g.z()) && one_addr(g.addrs, g.p, g.x) && homebody(g.h, a, g.x)) by {
            reveal(Rx::rx_runs);
            reveal(Rx::plain);
        }
        lemma_grew_trans(d, e, g.r);
        assert(took(g.r, d, e, y, g.now, tp));
        lemma_slot_addr(g);
        lemma_grew_refl(d);
        lemma_before(d, d, g.r);
        lemma_before(d, e, g.r);
        if exists|v: int| 0 <= v < p.frames.len() && (#[trigger] p.frames[v]) is Ack {
            if a.len() == 0 {
                lemma_steps_kept(d, d, g.r);
                let xs = of_kind(p.kind, p.frames);
                assert forall|v: int| 0 <= v < d.steps.len() implies no_frames((#[trigger] d.steps[v]).act) by {
                    assert(g.r.steps[v] == d.steps[v]);
                }
                lemma_first_ackless(d, e, xs, g.now, tp);
                let v = choose|v: int| 0 <= v < p.frames.len() && (#[trigger] p.frames[v]) is Ack;
                assert(xs[v].1 is Ack);
            }
            lemma_stands(g, w, a, i);
            lemma_got_tp(g, w, a);
            lemma_clock_same(g, i);
            crate::home_ack::lemma_packet_looked(g.h, g.cfg, g.l, a, y, g.r, d, e, g.addrs, g.p, g.x, g.now, tp);
        } else {
            lemma_packet_quiet(g.h, g.cfg, g.l, a, y, g.r, d, e, g.addrs, g.z(), g.x, g.now, tp);
            lemma_idle_lossless(g, d, e);
            lemma_lossless_acts(g.r, g.addrs, i, j);
            lemma_looked_entry(g.h, g.cfg, g.l, a, y, ys, g.x);
        }
    } else {
        assert(ld_idle(d, e));
        lemma_idle_lossless(g, d, e);
        lemma_lossless_acts(g.r, g.addrs, i, j);
        lemma_looked_entry(g.h, g.cfg, g.l, a, y, ys, g.x);
    }
}

/// An entry's act and steps that lose nothing.
proof fn lemma_looked_entry(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, ys: Seq<Act>, x: Addr)
    requires
        crate::home_look::looked(h, cfg, l, a),
        crate::home_look::swept(h, cfg, l, a),
        !(y is Lost) && !(y is Sent) && !(y is Tick) && !(y is Dropped),
        forall|u: int| 0 <= u < ys.len() ==> !((#[trigger] ys[u]) is Lost) && is_rec(ys[u]),
        homebody(h, a.push(y) + ys, x),
        (a.push(y) + ys)[0] is Opened || (a.push(y) + ys)[0] is Refused,
    ensures
        crate::home_look::looked(h, cfg, l, a.push(y) + ys),
        crate::home_look::swept(h, cfg, l, a.push(y) + ys),
{
    let b = a.push(y);
    let z = seq![y] + ys;
    assert forall|u: int| 0 <= u < z.len() implies !((#[trigger] z[u]) is Lost) && !(z[u] is Sent) by {
        if u > 0 {
            assert(z[u] == ys[u - 1]);
            assert(is_rec(ys[u - 1]));
        }
    }
    crate::home_look::lemma_looked_add(h, cfg, l, a, z);
    assert(a + z =~= b + ys);
    assert forall|u: int| 0 <= u < ys.len() implies crate::home_look::inert(#[trigger] ys[u]) by {
        assert(is_rec(ys[u]));
    }
    assert((b + ys)[0] == b[0]);
    crate::home::lemma_home_take(h, b, b + ys, x);
    // the list to the entry's act
    assert(crate::home_look::looked(h, cfg, l, b)) by {
        assert(a + seq![y] =~= b);
        crate::home_look::lemma_looked_add(h, cfg, l, a, seq![y]);
    }
    assert(crate::home_look::swept(h, cfg, l, b)) by {
        if y is Opened {
            crate::home_look::lemma_swept_ended(h, cfg, l, b);
        } else if a.len() == 0 {
            assert(b.drop_last() =~= a);
            assert(pkts(h, b).len() == 0) by {
                reveal_with_fuel(pkts, 2);
            }
        } else {
            let s = seq![y];
            assert(a + s =~= b);
            assert(b[0] == a[0]);
            assert(crate::home_look::inert(s[0]));
            crate::home_look::lemma_looked_inert(h, cfg, l, a, s, x);
        }
    }
    crate::home_look::lemma_looked_inert(h, cfg, l, b, ys, x);
}

/// Steps of no frame's lose nothing.
proof fn lemma_idle_lossless(g: Rx, d: LdRun, e: LdRun)
    requires
        ld_idle(d, e),
        g.r.grew(e),
    ensures
        forall|v: int| d.steps.len() <= v < e.steps.len() ==> !((#[trigger] g.r.steps[v]).act is Lost) && !(g.r.steps[v].act is Evicted),
{
    assert forall|v: int| d.steps.len() <= v < e.steps.len() implies !((#[trigger] g.r.steps[v]).act is Lost) && !(g.r.steps[v].act is Evicted) by {
        reveal(ld_idle);
        reveal(quic::api_spec::ld_run::LdRun::grew);
        assert(no_frames(e.steps[v].act));
        assert(g.r.steps.take(e.steps.len() as int)[v] == g.r.steps[v]);
    }
}

/// ... and so does the whole unit.
pub proof fn lemma_unit_looked(g: Rx)
    requires
        g.rx_runs(),
        g.begun(),
        log_ran(g.m, g.r, g.log, g.n0, g.now),
        crate::home_look::looked(g.h, g.cfg, g.l, g.b),
        crate::home_look::swept(g.h, g.cfg, g.l, g.b),
    ensures
        crate::home_look::looked(g.h, g.cfg, g.l, woven(g.r, g.addrs, false, g.o, g.b, g.all())),
        crate::home_look::swept(g.h, g.cfg, g.l, woven(g.r, g.addrs, false, g.o, g.b, g.all())),
{
    let (n, len) = (g.log.len() as int, g.r.steps.len() as int);
    assert(g.log.take(n) =~= g.log);
    lemma_grew_refl(g.r);
    assert(g.cut(n, g.r)) by {
        reveal(Rx::rx_runs);
        reveal(Rx::cut);
    }
    lemma_unit_level(g);
    lemma_level_looked(g, n, g.r);
    let a = g.laid(n);
    let c = g.all().len() as int;
    assert(g.xs(n) =~= g.all());
    assert(run_acts(g.r, g.addrs, len, len) =~= Seq::<Act>::empty());
    assert(a + Seq::<Act>::empty() =~= a);
}

/// A transmit, or any unit, whose steps lose nothing: the acts stay looked and swept, whatever it sends.
pub proof fn lemma_quiet_looked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, x: Addr)
    requires
        0 <= o <= r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Lost) && !(r.steps[v].act is Evicted),
        forall|u: int| 0 <= u < xs.len() ==> !((#[trigger] xs[u]) is Lost),
        crate::home_look::tidy(h, cfg, l, a),
        all_judged(h, a),
        homebody(h, woven(r, addrs, tx, o, a, xs), x),
        woven(r, addrs, tx, o, a, xs).len() > 0 ==> woven(r, addrs, tx, o, a, xs)[0] is Opened || woven(r, addrs, tx, o, a, xs)[0] is Refused,
        crate::home_ack::apart_all(pkts(h, woven(r, addrs, tx, o, a, xs))),
    ensures
        crate::home_look::tidy(h, cfg, l, woven(r, addrs, tx, o, a, xs)),
{
    let q = |y: Act| !(y is Lost);
    assert(crate::home_full::steps_all(r, addrs, o, q)) by {
        reveal(crate::home_full::steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs).contains(y) implies q(y) by {
            lemma_lossless_acts(r, addrs, v, v + 1);
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
            assert(run_acts(r, addrs, v, v) =~= Seq::<Act>::empty());
            assert(run_acts(r, addrs, v, v + 1) =~= ys);
            let u = choose|u: int| 0 <= u < ys.len() && ys[u] == y;
            assert(!(run_acts(r, addrs, v, v + 1)[u] is Lost));
        }
    }
    assert(crate::home_full::puts_all(xs, q)) by {
        reveal(crate::home_full::puts_all);
        assert forall|i: int, b: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(b, xs[i])) by {
            assert(!(xs[i] is Lost));
        }
    }
    crate::home_full::lemma_on_woven(r, addrs, tx, o, a, xs, q);
    lemma_tidy_goes(h, cfg, l, a, woven(r, addrs, tx, o, a, xs), x);
}

/// What goes on from a list by no loss keeps it so.
pub proof fn lemma_tidy_goes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, g: Seq<Act>, x: Addr)
    requires
        crate::home_look::tidy(h, cfg, l, a),
        all_judged(h, a),
        crate::home_full::goes_on(a, g, |y: Act| !(y is Lost)),
        homebody(h, g, x),
        g.len() > 0 ==> g[0] is Opened || g[0] is Refused,
        crate::home_ack::apart_all(pkts(h, g)),
    ensures
        crate::home_look::tidy(h, cfg, l, g),
{
    let b = g.skip(a.len() as int);
    assert(a + b =~= g && forall|u: int| 0 <= u < b.len() ==> !((#[trigger] b[u]) is Lost)) by {
        reveal(crate::home_full::goes_on);
        assert forall|u: int| 0 <= u < b.len() implies !((#[trigger] b[u]) is Lost) by {
            assert(b[u] == g[a.len() + u]);
        }
        assert(g.take(a.len() as int) == a);
    }
    crate::home_look::lemma_tidy_unlost(h, cfg, l, a, b, x);
}

/// ... and so does what HTTP/3 and the clock put, of a life whose slot is open no more.
pub proof fn lemma_tidy_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        crate::home_look::tidy(h, cfg, l, a),
        all_judged(h, a),
        homebody(h, put_all(a, xs), x),
        put_all(a, xs).len() > 0 ==> put_all(a, xs)[0] is Opened || put_all(a, xs)[0] is Refused,
        crate::home_ack::apart_all(pkts(h, put_all(a, xs))),
    ensures
        crate::home_look::tidy(h, cfg, l, put_all(a, xs)),
{
    let q = |y: Act| !(y is Lost);
    assert(crate::home_full::puts_all(xs, q)) by {
        reveal(crate::home_full::puts_all);
        assert forall|i: int, b: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(b, xs[i])) by {
            assert(!(xs[i] is Lost)) by {
                assert(!is_rec(xs[i]));
            }
        }
    }
    crate::home_full::lemma_on_put_all(a, xs, q);
    lemma_tidy_goes(h, cfg, l, a, put_all(a, xs), x);
}

/// Steps that give nothing up: what goes before goes on.
pub proof fn lemma_quiet_tidy(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, x: Addr)
    requires
        0 <= o <= r.steps.len(),
        forall|u: int| 0 <= u < xs.len() ==> !((#[trigger] xs[u]) is Lost),
        woven(r, addrs, tx, o, a, xs).len() > 0 ==> woven(r, addrs, tx, o, a, xs)[0] is Opened || woven(r, addrs, tx, o, a, xs)[0] is Refused,
    ensures
        crate::home_look::loses_none(r, o) ==> crate::home_look::tidy_on(h, cfg, l, a, woven(r, addrs, tx, o, a, xs), x),
{
    let g = woven(r, addrs, tx, o, a, xs);
    if crate::home_look::loses_none(r, o) && crate::home_look::tidy(h, cfg, l, a) && all_judged(h, a) && homebody(h, g, x) && crate::home_ack::apart_all(pkts(h, g)) {
        assert(forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Lost) && !(r.steps[v].act is Evicted)) by {
            reveal(crate::home_look::loses_none);
        }
        lemma_quiet_looked(h, cfg, l, a, xs, r, addrs, tx, o, x);
    }
    reveal(crate::home_look::tidy_on);
}

} // verus!
