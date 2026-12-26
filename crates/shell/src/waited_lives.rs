//! Clause E2 at a wait, of the server's final lives (`accounts_proved`'s `ls`), in the words of `master::life_ok`: where the history has
//! a wait (`Ev::Clock` with `slept`) and the acts before it are `until_tick(ls[j], at)`, a life whose connection was open then owes no
//! `Tls`, `Read` or `Fin` duty of `asleep_ok`, and each request it had read is answered, cut off or behind earlier output.
//! TLS's messages by those acts are all in the CRYPTO streams of the levels it has (the half of `Crypto` that is TLS's).
//! `used.rs` and `no_reply_lost.rs` say it of the life as it was at that view; here the tick the wait left behind finds that view in
//! the whole life. The hypothesis "was open" is of the run: that a connection not open is `ending` or has `no_path` by its acts is row
//! `owes-lift`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::h3_run::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::no_reply_lost::*;
use crate::owed::*;
use crate::theorem::*;
use crate::used::*;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// The server waited at unit `k` with connection `c` open.
#[verifier::opaque]
pub open spec fn open_wait(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    &&& 0 <= k < units.len() && slept_at(units, k) is Some
    &&& run[k].slots.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
}

proof fn lemma_open(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        open_wait(run, units, k, c),
    ensures
        0 <= k < units.len() && slept_at(units, k) is Some,
        run[k].slots.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    reveal(open_wait);
}

/// The life that `c` leads at view `k`.
pub open spec fn led_by(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> int {
    led_of(run, units, k).0.who[c]
}

/// By the acts `a` of life `l`, connection `q` left no request it read without its answer, but for those cut off, and those behind
/// output that waits.
pub open spec fn replies_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer) -> bool {
    forall|id: u64| #[trigger] owed_reply(h, cfg, a, id) is Some ==> answered(h, cfg, l, a, id) || cut_off(q, id) || q.h3s.pending.len() > 0
}

/// The CRYPTO streams of `q` hold all that TLS said by the acts `a` of life `l`, at each level it still has.
pub open spec fn messages_in(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer) -> bool {
    let x = q.h3s.conn;
    forall|k: PacketKind| !(k is OneRtt) && x.v_live(k) ==> #[trigger] x.v_crypto_written_spec(k) == tls_messages(tls(h, cfg, l, a).1, level_of(k))
}

/// Life `j` of `ls` at the wait `h[at]`, whose connection was `q`.
#[verifier::opaque]
pub open spec fn life_rests(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, at: int, q: SpecQuicServer) -> bool {
    &&& 0 <= j < ls.len() && 0 <= at < h.len()
    &&& h[at] matches Ev::Clock { slept: Some(until), .. } && until_tick(ls[j], at) matches Some(a) && {
        &&& none_unused(h.take(at), cfg, ls[j], a, until)
        &&& replies_done(h.take(at), cfg, ls[j], a, q)
        &&& messages_in(h.take(at), cfg, ls[j], a, q)
    }
}

/// Clause E2 at every wait, of the lives (`story::accounted_by` has it).
#[verifier::opaque]
pub open spec fn lives_rest(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>) -> bool {
    forall|k: int, c: ConnId| #[trigger] open_wait(run, units, k, c) ==> life_rests(
        h, cfg, ls, led_by(run, units, k, c), run[k].hist.len() as int, run[k].slots[c].q)
}

/// The acts and the responses a life had at view `k` are still there at view `n`.
#[verifier::spinoff_prover]
pub proof fn lemma_life_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, n: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= n <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        j < led_of(run, units, n).0.ls.len(),
        holds_on(led_of(run, units, k).0.ls[j], led_of(run, units, n).0.ls[j]),
        led_of(run, units, k).0.ls[j].tp == led_of(run, units, n).0.ls[j].tp,
    decreases n - k,
{
    hide(server_ok_run);
    if k < n {
        lemma_life_kept(h, cfg, run, units, k, n - 1, j);
        lemma_step_known(h, cfg, run, units, n - 1);
        let (w, g) = (led_of(run, units, n - 1).0, led_of(run, units, n).0);
        assert(life_grows(w.ls[j], g.ls[j]));
        lemma_life_on(run[n - 1], units[n - 1], run[n], w, g, j);
        let l = led_of(run, units, k).0.ls[j];
        assert(l.acts.is_prefix_of(w.ls[j].acts) && w.ls[j].acts.is_prefix_of(g.ls[j].acts));
        assert forall|i: int| 0 <= i < l.acts.len() implies l.acts[i] == g.ls[j].acts[i] by {
            assert(w.ls[j].acts[i] == g.ls[j].acts[i]);
        }
        assert(l.acts =~= g.ls[j].acts.take(l.acts.len() as int));
    }
}

/// The clock read that ended the wait is in the history right after what was seen, and is the next act of a life not over.
#[verifier::spinoff_prover]
proof fn lemma_woke(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        slept_at(units, k) is Some,
        run[k].slots.contains_key(c),
    ensures
        ({
            let (w, g, at) = (led_of(run, units, k).0, led_of(run, units, k + 1).0, run[k].hist.len() as int);
            let j = w.who[c];
            &&& w.who.contains_key(c) && 0 <= j < w.ls.len() && j < g.ls.len()
            &&& g.ls[j].acts == w.ls[j].acts.push(Act::Tick { at })
            &&& at < h.len() && h.take(at) == run[k].hist
            &&& h[at] matches Ev::Clock { slept, .. } && slept == slept_at(units, k)
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    crate::wrote::lemma_led_told(h, cfg, run, units, k);
    lemma_slot_known(h, cfg, run, units, k, c);
    crate::home_tally::lemma_hist_in(h, cfg, run, units, k);
    crate::home_tally::lemma_hist_in(h, cfg, run, units, k + 1);
    let at = s.hist.len() as int;
    assert(run[k + 1].hist == s.hist.push(units[k]->e));
    assert(run[k + 1].hist[at] == h[at]);
    assert(h.take(at) =~= s.hist);
    assert(!over(w.ls[w.who[c]]));
    reveal(led_next);
    reveal(acts_next);
    reveal(moved_next);
    assert(led_of(run, units, k + 1).0.ls[w.who[c]].acts =~= w.ls[w.who[c]].acts.push(Act::Tick { at }));
}

/// The acts before the only tick of `at` are those before act `i`.
proof fn lemma_until(h: Seq<Ev>, l: Life, at: int, i: int)
    requires
        ticks_ok(h, l),
        0 <= i < l.acts.len(),
        l.acts[i] == (Act::Tick { at }),
    ensures
        until_tick(l, at) == Some(l.acts.take(i)),
{
    let e = choose|e: int| 0 <= e < l.acts.len() && l.acts[e] == (Act::Tick { at });
    assert(l.acts[e] == (Act::Tick { at }));
    assert(e == i);
}

/// The acts `a` of `l` left nothing: the same is so of the life `m` that `l` became.
#[verifier::spinoff_prover]
proof fn lemma_rests_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, until: Option<u64>, q: SpecQuicServer)
    requires
        holds_on(l, m) && l.tp == m.tp,
        all_taken(h, l.acts),
        replies_kept(h, cfg, l, q),
        tls_queued(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        none_unused(h, cfg, m, l.acts, until),
        replies_done(h, cfg, m, l.acts, q),
        messages_in(h, cfg, m, l.acts, q),
{
    lemma_taken_unused(h, cfg, m, l.acts, until);
    crate::sealed::lemma_tls_life(h, cfg, l, m, l.acts);
    reveal(replies_kept);
    assert forall|id: u64| #[trigger] owed_reply(h, cfg, l.acts, id) is Some implies answered(h, cfg, m, l.acts, id) || cut_off(q, id)
        || q.h3s.pending.len() > 0 by {
        assert(reply_kept(h, cfg, l, q, id));
    }
}

/// What the server knew of the life `l` that `q` led when the wait began.
#[verifier::opaque]
spec fn rests_then(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer) -> bool {
    &&& all_taken(h, l.acts) && replies_kept(h, cfg, l, q) && tls_queued(h, cfg, l, q)
    &&& q.h3s.conn.v_phase_spec() is Open
}

#[verifier::spinoff_prover]
proof fn lemma_rests_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        open_wait(run, units, k, c),
    ensures
        rests_then(run[k].hist, cfg, led_of(run, units, k).0.ls[led_by(run, units, k, c)], run[k].slots[c].q),
{
    hide(server_ok_run);
    lemma_open(run, units, k, c);
    let (l, q) = (led_of(run, units, k).0.ls[led_by(run, units, k, c)], run[k].slots[c].q);
    assert(all_taken(run[k].hist, l.acts)) by { lemma_used_at(h, cfg, run, units, k, c) }
    assert(replies_kept(run[k].hist, cfg, l, q)) by {
        lemma_replies_at(h, cfg, run, units, k, c);
        reveal(replies_at);
    }
    assert(tls_queued(run[k].hist, cfg, l, q)) by {
        lemma_queued_at(h, cfg, run, units, k, c);
        reveal(queued_at);
    }
    reveal(rests_then);
}

/// The wait `h[at]` in the life `m` that `l` became: the acts before it are those of `l`.
#[verifier::spinoff_prover]
proof fn lemma_found(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        open_wait(run, units, k, c),
    ensures
        ({
            let (j, at) = (led_by(run, units, k, c), run[k].hist.len() as int);
            let l = led_of(run, units, k).0.ls[j];
            &&& 0 <= j < ls.len() && 0 <= at < h.len() && h.take(at) == run[k].hist
            &&& h[at] matches Ev::Clock { slept, .. } && slept is Some
            &&& until_tick(ls[j], at) == Some(l.acts)
            &&& holds_on(l, ls[j]) && l.tp == ls[j].tp
        }),
{
    hide(server_ok_run);
    let (w, g, at) = (led_of(run, units, k).0, led_of(run, units, k + 1).0, run[k].hist.len() as int);
    let j = w.who[c];
    lemma_open(run, units, k, c);
    lemma_woke(h, cfg, run, units, k, c);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by { reveal(lives_are) }
    lemma_life_kept(h, cfg, run, units, k, units.len() as int, j);
    lemma_life_kept(h, cfg, run, units, k + 1, units.len() as int, j);
    let (l, m, n) = (w.ls[j], ls[j], w.ls[j].acts.len() as int);
    assert(m.acts[n] == g.ls[j].acts[n]);
    assert(m.acts.take(n) =~= l.acts);
    lemma_until(h, m, at, n);
}

#[verifier::spinoff_prover]
proof fn lemma_rests_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, j: int, at: int, q: SpecQuicServer)
    requires
        0 <= j < ls.len() && 0 <= at < h.len(),
        rests_then(h.take(at), cfg, l, q),
        h[at] matches Ev::Clock { slept, .. } && slept is Some,
        until_tick(ls[j], at) == Some(l.acts),
        holds_on(l, ls[j]) && l.tp == ls[j].tp,
    ensures
        life_rests(h, cfg, ls, j, at, q),
{
    reveal(rests_then);
    lemma_rests_on(h.take(at), cfg, l, ls[j], h[at]->slept->0, q);
    reveal(life_rests);
}

#[verifier::spinoff_prover]
proof fn lemma_life_rests(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        open_wait(run, units, k, c),
    ensures
        life_rests(h, cfg, ls, led_by(run, units, k, c), run[k].hist.len() as int, run[k].slots[c].q),
{
    hide(server_ok_run);
    let j = led_by(run, units, k, c);
    lemma_open(run, units, k, c);
    lemma_found(h, cfg, run, units, ls, k, c);
    lemma_rests_then(h, cfg, run, units, k, c);
    lemma_rests_now(h, cfg, led_of(run, units, k).0.ls[j], ls, j, run[k].hist.len() as int, run[k].slots[c].q);
}

pub proof fn lemma_lives_rest(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
    ensures
        lives_rest(h, cfg, run, units, ls),
{
    hide(server_ok_run);
    reveal(lives_rest);
    assert forall|k: int, c: ConnId| #[trigger] open_wait(run, units, k, c) implies life_rests(
        h, cfg, ls, led_by(run, units, k, c), run[k].hist.len() as int, run[k].slots[c].q) by {
        lemma_life_rests(h, cfg, run, units, ls, k, c);
    }
}

} // verus!
