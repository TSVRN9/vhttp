//! The full-table ground along the datagrams of one `transmit` (`tabled`), apart so that each module's solver holds only its own.
use vstd::prelude::*;
use crate::aead_worn::lemma_slot_called;
use crate::beside::done_at;
use crate::amps::{lemma_amps_upto, lemma_chain_amp, amp_told, amps_told, slot_amp};
use crate::blind_rest::{lemma_broken, lemma_discarded, lemma_folds, lemma_may, alike};
use crate::closing_frame::acts_so;
#[cfg(verus_keep_ghost)]
use crate::decided::agrees;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_view::SpecConn;
use crate::echo_from::echoes_by;
use crate::exact::*;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::grounds::{ground, lemma_unit_grounds, sends_grounded};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::reasons::{lemma_began, lemma_ground_why, lemma_reason_judged};
use crate::sealed::{lemma_chain_dgram, unit_gens};
use crate::strip::{is_rec, starts, strip};
use crate::theorem::*;
use crate::woven::{acts_grow, lemma_wholes_upto, put, put_all, whole, whole_next, whole_of, whole_one, wholes};
use quic::api::recovery::{MAX_RECORDS, rec_has_backlog};
use quic::api_spec::p9c::close_frame_spec;
use quic::codes::{APPLICATION_ERROR, CONNECTION_ID_LIMIT_ERROR, INTERNAL_ERROR};
use quic::conn::{conn_table_stuck, done_owed, owed_ch};
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api::*;
use quictls::api_spec::qs_kp::qs_updated;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
use quictls::closing_why::lemma_stuck_closes;
use quictls::shut::{call_at, conn_shut, lemma_shut, still_call};
use quictls::worn_out::pkts_from;
use quictls::qsg::recs::last_dgram;
use quictls::why_known::{called, lemma_accept_known, lemma_close_by, lemma_spend_step, lemma_transmit_known, lemma_why_more, reason_by, reasoned_by, why_so};
use crate::tabled::{lemma_tracked_more, lemma_sends_decide, lemma_full_grows, lemma_life_here, lemma_sent_so_far, lemma_only_closes_at, lemma_closed_keeps, lemma_unit_acts};

verus! {

/// `full_table` by its PATH_RESPONSE arm, the one the server closes by: it carries to more or fewer of loss recovery's acts.
pub open spec fn echo_table(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    full_table(h, cfg, l, a) && exists|n: int| #[trigger] echo_at(h, cfg, l, a, n)
}

/// The act `n` of `echo_table`.
pub open spec fn echo_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    full_at(h, cfg, l, a, n) && exists|x: Addr| #[trigger] echoes_due(h, a.take(n), x) > 0
}

/// Both lists of acts of a life owe an echo under a full table: the plain `la`, of the life `l`, and the whole `wa`, of `m`.
#[verifier::opaque]
pub open spec fn both_echo(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, la: Seq<Act>, wa: Seq<Act>) -> bool {
    echo_table(h, cfg, l, la) && echo_table(h, cfg, m, wa)
}

/// The whole list `wa`, of `m`, had its HANDSHAKE_DONE dropped under a full table. The plain list says of no loss, so it cannot.
pub open spec fn done_full(h: Seq<Ev>, cfg: SpecConfig, m: Life, wa: Seq<Act>) -> bool {
    exists|n: int| #[trigger] done_at(h, cfg, m, wa, n)
}

/// A full table by either ground.
#[verifier::opaque]
pub open spec fn both_full(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, la: Seq<Act>, wa: Seq<Act>) -> bool {
    both_echo(h, cfg, l, m, la, wa) || done_full(h, cfg, m, wa)
}

/// Closing, its close not yet sent: what a later unit sends for it is asked of the lists as they then are.
pub open spec fn unsent(q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Closing && q.h3s.conn.v_closes() == 0
}

/// `why_so` with a full table where `full` says so; and while the close is unsent, only the ground that both lists have (`echo`).
pub open spec fn why_both(full: bool, echo: bool, q: SpecQuicServer) -> bool {
    why_so(false, (true, full), q) && (unsent(q) ==> why_so(false, (true, echo), q))
}

/// `why_both` of the two lists of acts.
pub open spec fn slot_why(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, la: Seq<Act>, wa: Seq<Act>, q: SpecQuicServer) -> bool {
    why_both(both_full(h, cfg, l, m, la, wa), both_echo(h, cfg, l, m, la, wa), q)
}

/// An open connection has its reasons, whatever the lists say of its table.
pub proof fn lemma_slot_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, la: Seq<Act>, wa: Seq<Act>, q: SpecQuicServer)
    requires
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        slot_why(h, cfg, l, m, la, wa, q),
{
    lemma_open_why(q, both_full(h, cfg, l, m, la, wa));
}

/// A call leaves an open connection's phase or takes it further, and counts no close less.
pub proof fn lemma_closes_kept(p: SpecQuicServer, q: SpecQuicServer, t: u64)
    requires
        call_at(p, q, t),
        !(p.h3s.conn.v_phase_spec() is Open),
        unsent(q),
    ensures
        unsent(p),
{
    lemma_shut(p, q, t);
    reveal(conn_shut);
}

/// ... and so of a call that sends nothing.
pub proof fn lemma_called_closes(p: SpecQuicServer, q: SpecQuicServer, k: nat)
    requires
        called(p, q, k),
        !(p.h3s.conn.v_phase_spec() is Open),
        unsent(q),
    ensures
        unsent(p),
{
    if exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(p, d, path, now, r, q, ev) && k == pkts_from(d, 0) {
        let (d, path, now, r, ev) = choose|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(p, d, path, now, r, q, ev) && k == pkts_from(d, 0);
        lemma_closes_kept(p, q, now);
    } else if exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, x: (nat, nat, nat)| #[trigger] pump_step(p, now, r, q, ev, x) {
        let (now, r, ev, x) = choose|now: u64, r: SpecRand, ev: Seq<AppEvent>, x: (nat, nat, nat)| #[trigger] pump_step(p, now, r, q, ev, x);
        lemma_closes_kept(p, q, now);
    } else if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(p, now, rand, q, ev) {
        let (now, rand, ev) = choose|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(p, now, rand, q, ev);
        lemma_closes_kept(p, q, now);
    } else if exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, d, now, q, ev) {
        let (d, now, ev) = choose|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, d, now, q, ev);
        lemma_closes_kept(p, q, now);
    } else if exists|now: u64| #[trigger] qs_end_step(p, q, now) {
        let now = choose|now: u64| #[trigger] qs_end_step(p, q, now);
        lemma_closes_kept(p, q, now);
    } else {
        assert(still_call(p, q));
        lemma_closes_kept(p, q, 0);
    }
}

/// A call that sends nothing keeps `why_both`, and more may be known of the lists after it.
pub proof fn lemma_why_called(p: SpecQuicServer, q: SpecQuicServer, k: nat, full: bool, echo: bool, full2: bool, echo2: bool)
    requires
        why_both(full, echo, p),
        called(p, q, k),
        full ==> full2,
        echo ==> echo2,
    ensures
        why_both(full2, echo2, q),
{
    assert(why_so(false, (true, full), p));
    lemma_spend_step((true, full), p, q, k);
    lemma_why_more(false, (true, full), (true, full2), q);
    if unsent(q) {
        if p.h3s.conn.v_phase_spec() is Open {
            lemma_open_why(p, echo);
        } else {
            lemma_called_closes(p, q, k);
        }
        lemma_spend_step((true, echo), p, q, k);
        lemma_why_more(false, (true, echo), (true, echo2), q);
    }
}

/// One `transmit` keeps `why_both`: where the table is stuck before it, the lists after it are full (`full2`), by the ground both have if
/// it leaves the close unsent (`echo2`); and a connection closed or stuck keeps what was known.
pub proof fn lemma_step_why(p: SpecQuicServer, now: u64, q: SpecQuicServer, path: Option<PathId>, out: Seq<u8>, full: bool, echo: bool, full2: bool,
    echo2: bool)
    requires
        transmit_step(p, now, q, path, out),
        why_both(full, echo, p),
        conn_table_stuck(p.h3s.conn) ==> full2 && (unsent(q) ==> echo2),
        !(p.h3s.conn.v_phase_spec() is Open) || conn_table_stuck(p.h3s.conn) ==> (full ==> full2) && (echo ==> echo2),
    ensures
        why_both(full2, echo2, q),
{
    if p.h3s.conn.v_phase_spec() is Open && !conn_table_stuck(p.h3s.conn) {
        lemma_open_why(p, false);
        lemma_transmit_known(false, (true, false), p, now, q, path, out);
        lemma_why_more(false, (true, false), (true, full2), q);
        lemma_why_more(false, (true, false), (true, echo2), q);
    } else if p.h3s.conn.v_phase_spec() is Open {
        lemma_open_why(p, true);
        lemma_transmit_known(false, (true, true), p, now, q, path, out);
        lemma_why_more(false, (true, true), (true, full2), q);
        if unsent(q) {
            lemma_why_more(false, (true, true), (true, echo2), q);
        }
    } else {
        lemma_transmit_known(false, (true, full), p, now, q, path, out);
        lemma_why_more(false, (true, full), (true, full2), q);
        if unsent(q) {
            assert(call_at(p, q, now));
            lemma_closes_kept(p, q, now);
            lemma_transmit_known(false, (true, echo), p, now, q, path, out);
            lemma_why_more(false, (true, echo), (true, echo2), q);
        }
    }
}

/// The whole list of the life after `lo` datagrams of the unit, `g`: the view's, with what recovery did among them.
#[verifier::opaque]
pub open spec fn based_at(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64, chain: Seq<SpecQuicServer>, g: Seq<Act>, lo: int) -> bool {
    let j = led_of(run, units, n).0.who[c];
    let (a, b, xs) = (led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j], chain_acts(run[n], c, now, run[n + 1]));
    &&& b.is_prefix_of(g)
    &&& forall|i: int| b.len() <= i < g.len() ==> crate::settling::tame(#[trigger] g[i])
    &&& alike(ls[j], whole(run, units, ls)[j], a + xs.take(lo), g)
    &&& chain[lo].h3s.conn.v_phase_spec() is Open ==> agrees(g, chain[lo].h3s.conn.ld, chain[lo].h3s.conn.ld.steps.len() as int)
}

/// Of a unit that ends the connection, no state after `chain[lo]` is open. So a stuck state from which the connection goes on to close is
/// the one `g` follows: the chain's lemmas ask this, or that the state they reach is open (then none before it was stuck).
pub open spec fn last_open(run: Seq<SpecServer>, n: int, c: ConnId, chain: Seq<SpecQuicServer>, lo: int) -> bool {
    !(run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open) ==> forall|i: int| lo < i <= run[n + 1].hist.len() - run[n].hist.len()
        ==> !((#[trigger] chain[i]).h3s.conn.v_phase_spec() is Open)
}

/// `based_at`, at a datagram of the unit.
pub open spec fn based(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64, chain: Seq<SpecQuicServer>, g: Seq<Act>, lo: int) -> bool {
    &&& 0 <= lo <= run[n + 1].hist.len() - run[n].hist.len()
    &&& based_at(run, units, ls, n, c, now, chain, g, lo)
}

/// `based`, from its parts.
pub proof fn lemma_based_new(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64, chain: Seq<SpecQuicServer>, g: Seq<Act>, lo: int,
    a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>)
    requires
        a == led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts,
        b == whole_of(run, units, n)[led_of(run, units, n).0.who[c]],
        xs == chain_acts(run[n], c, now, run[n + 1]),
        0 <= lo <= run[n + 1].hist.len() - run[n].hist.len(),
        b.is_prefix_of(g),
        forall|i: int| b.len() <= i < g.len() ==> crate::settling::tame(#[trigger] g[i]),
        alike(ls[led_of(run, units, n).0.who[c]], whole(run, units, ls)[led_of(run, units, n).0.who[c]], a + xs.take(lo), g),
        chain[lo].h3s.conn.v_phase_spec() is Open ==> agrees(g, chain[lo].h3s.conn.ld, chain[lo].h3s.conn.ld.steps.len() as int),
    ensures
        based(run, units, ls, n, c, now, chain, g, lo),
{
    reveal(based_at);
}

/// What `based` says of the two lists' being one but for recovery's.
pub proof fn lemma_based_alike(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64, chain: Seq<SpecQuicServer>, g: Seq<Act>, lo: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
    ensures
        alike(ls[led_of(run, units, n).0.who[c]], whole(run, units, ls)[led_of(run, units, n).0.who[c]],
            led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts + chain_acts(run[n], c, now, run[n + 1]).take(lo), g),
        whole_of(run, units, n)[led_of(run, units, n).0.who[c]].len() <= g.len(),
{
    reveal(based_at);
}

/// A beginning's beginning and its end, taken from the whole.
pub proof fn lemma_of_take<A>(s: Seq<A>, lo: int, m: int)
    requires
        0 <= lo <= m <= s.len(),
    ensures
        s.take(m).take(lo) == s.take(lo),
        s.take(m).subrange(lo, m) == s.subrange(lo, m),
{
    assert(s.take(m).take(lo) =~= s.take(lo));
    assert(s.take(m).subrange(lo, m) =~= s.subrange(lo, m));
}

/// A list with the first `m` of `xs` is one with the first `lo` of them, and the rest of the `m`.
pub proof fn lemma_of_join<A>(a: Seq<A>, xs: Seq<A>, lo: int, m: int)
    requires
        0 <= lo <= m <= xs.len(),
    ensures
        a + xs.take(m) == (a + xs.take(lo)) + xs.subrange(lo, m),
{
    assert(a + xs.take(m) =~= (a + xs.take(lo)) + xs.subrange(lo, m));
}

pub proof fn lemma_all_sent(xs: Seq<Act>, lo: int, m: int)
    requires
        0 <= lo <= m <= xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        forall|i: int| 0 <= i < xs.subrange(lo, m).len() ==> (#[trigger] xs.subrange(lo, m)[i]) is Sent,
{
    assert forall|i: int| 0 <= i < xs.subrange(lo, m).len() implies (#[trigger] xs.subrange(lo, m)[i]) is Sent by {
        assert(xs.subrange(lo, m)[i] == xs[lo + i]);
    }
}

/// The view's plain acts and the datagrams since have none of recovery's.
#[verifier::spinoff_prover]
pub proof fn lemma_plain_base(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, lo: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        led_of(run, units, n).0.who.contains_key(c),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        0 <= lo <= run[n + 1].hist.len() - run[n].hist.len(),
    ensures
        crate::woven::plain_acts(led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts + chain_acts(run[n], c, now, run[n + 1]).take(lo)),
        led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts.len() > 0,
        whole_of(run, units, n)[led_of(run, units, n).0.who[c]].len() > 0,
{
    hide(server_ok_run);
    hide(run_ok);
    let (old, new, w) = (run[n], run[n + 1], led_of(run, units, n).0);
    let j = w.who[c];
    crate::plain::lemma_plain_upto(h, cfg, run, units, n);
    lemma_life_here(h, cfg, run, units, ls, n, c);
    assert(crate::woven::plain_acts(w.ls[j].acts)) by {
        reveal(crate::plain::all_plain);
    }
    lemma_plain_chain(old, c, now, new, chain, paths, w.ls[j].acts, lo);
}

pub proof fn lemma_plain_chain(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>, lo: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        crate::woven::plain_acts(a),
        0 <= lo <= new.hist.len() - old.hist.len(),
    ensures
        crate::woven::plain_acts(a + chain_acts(old, c, now, new).take(lo)),
{
    lemma_sent_so_far(old, c, now, new, chain, paths, lo);
    lemma_plain_sends(a, chain_acts(old, c, now, new), lo);
}

pub proof fn lemma_plain_sends(a: Seq<Act>, xs: Seq<Act>, lo: int)
    requires
        crate::woven::plain_acts(a),
        0 <= lo <= xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
    ensures
        crate::woven::plain_acts(a + xs.take(lo)),
{
    reveal(crate::woven::plain_acts);
    let c = a + xs.take(lo);
    assert forall|i: int| 0 <= i < c.len() implies !is_rec(#[trigger] c[i]) && !(c[i] is Dropped) by {
        if i < a.len() {
            assert(c[i] == a[i]);
            assert(!is_rec(a[i]) && !(a[i] is Dropped));
        } else {
            let y = xs[i - a.len()];
            assert(c[i] == y);
            assert(y is Sent);
        }
    }
}

/// `based` at the view's own list, before the unit's first datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_based_zero(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64, chain: Seq<SpecQuicServer>, a: Seq<Act>, b: Seq<Act>)
    requires
        a == led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts,
        b == whole_of(run, units, n)[led_of(run, units, n).0.who[c]],
        run[n].hist.len() <= run[n + 1].hist.len(),
        alike(ls[led_of(run, units, n).0.who[c]], whole(run, units, ls)[led_of(run, units, n).0.who[c]], a, b),
        chain[0].h3s.conn.v_phase_spec() is Open ==> agrees(b, chain[0].h3s.conn.ld, chain[0].h3s.conn.ld.steps.len() as int),
    ensures
        based(run, units, ls, n, c, now, chain, b, 0),
{
    hide(chain_acts);
    let xs = chain_acts(run[n], c, now, run[n + 1]);
    assert(xs.take(0) =~= Seq::<Act>::empty());
    assert(a + xs.take(0) =~= a);
    reveal(based_at);
}

/// The HANDSHAKE_DONE ground stays over more acts that send only closes.
pub proof fn lemma_done_on(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        done_full(h, cfg, m, a),
        a.len() <= b.len() && a == b.take(a.len() as int),
        forall|i: int| a.len() <= i < b.len() ==> ((#[trigger] b[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)),
    ensures
        done_full(h, cfg, m, b),
{
    let n = choose|n: int| #[trigger] done_at(h, cfg, m, a, n);
    assert(a.take(n) =~= b.take(n));
    assert forall|i: int| n <= i < b.len() implies ((#[trigger] b[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
        if i < a.len() {
            assert(a[i] == b[i]);
        }
    }
    assert(done_at(h, cfg, m, b, n));
}

/// A full table stays one while the unit's next datagram has only closes.
#[verifier::spinoff_prover]
pub proof fn lemma_full_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, g: Seq<Act>, xs: Seq<Act>, lo: int, y: int)
    requires
        0 <= lo <= y < xs.len(),
        xs[y] matches Act::Sent { ps, .. } && only_closes(ps),
    ensures
        both_full(h, cfg, l, m, a + xs.take(y), g + xs.subrange(lo, y)) ==> both_full(h, cfg, l, m, a + xs.take(y + 1), g + xs.subrange(lo, y + 1)),
        both_echo(h, cfg, l, m, a + xs.take(y), g + xs.subrange(lo, y)) ==> both_echo(h, cfg, l, m, a + xs.take(y + 1), g + xs.subrange(lo, y + 1)),
{
    let (a1, b1, a2, b2) = (a + xs.take(y), g + xs.subrange(lo, y), a + xs.take(y + 1), g + xs.subrange(lo, y + 1));
    assert(a1 =~= a2.take(a1.len() as int));
    assert(b1 =~= b2.take(b1.len() as int));
    assert forall|i: int| a1.len() <= i < a2.len() implies ((#[trigger] a2[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
        assert(a2[i] == xs[y]);
    }
    assert forall|i: int| b1.len() <= i < b2.len() implies ((#[trigger] b2[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
        assert(b2[i] == xs[y]);
    }
    if both_echo(h, cfg, l, m, a1, b1) {
        reveal(both_echo);
        lemma_full_grows(h, cfg, l, a1, a2);
        lemma_full_grows(h, cfg, m, b1, b2);
    }
    if both_full(h, cfg, l, m, a1, b1) {
        reveal(both_full);
        if done_full(h, cfg, m, b1) {
            lemma_done_on(h, cfg, m, b1, b2);
        }
    }
}

/// An open connection has no close to give a reason for.
pub proof fn lemma_open_why(q: SpecQuicServer, t: bool)
    requires
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        why_so(false, (true, t), q),
{
    reveal(why_so);
}

/// What `sends_chain` says of the chain's shape, apart: its quantifier over every send is dear to a solver that unfolds it.
#[verifier::spinoff_prover]
pub proof fn lemma_shape(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        sends_chain(old, c, now, new, chain, paths),
    ensures
        ({
            let k = new.hist.len() - old.hist.len();
            &&& paths.len() == k && chain.len() == k + 2
            &&& chain[0] == old.slots[c].q && chain.last() == new.slots[c].q
            &&& (k > 0 && chain[k + 1] == chain[k]) || transmit_step(chain[k], now, chain[k + 1], None, Seq::empty())
            &&& forall|x: int| 0 <= x < k ==> #[trigger] sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, x)
        }),
{
}

/// Send `i` of a chain is one `transmit`.
#[verifier::spinoff_prover]
pub proof fn lemma_one_step(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, i: int)
    requires
        sent_at(h, n0, s0, now, paths, chain, i),
    ensures
        transmit_step(chain[i], now, chain[i + 1], Some(paths[i]), ev_data(h[n0 + i])),
{
}

/// The view has the connection, and its lives' transport parameters.
#[verifier::spinoff_prover]
pub proof fn lemma_who_tps(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
    ensures
        led_of(run, units, n).0.who.contains_key(c),
        crate::home_rtt::tps_as(led_of(run, units, n).0, ls),
{
    hide(server_ok_run);
    let (old, w) = (run[n], led_of(run, units, n).0);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(w.who.contains_key(c)) by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    assert(crate::home_rtt::tps_as(led_of(run, units, units.len() as int).0, ls)) by {
        reveal(lives_are);
    }
    crate::resting::lemma_tps_back(h, cfg, run, units, ls, n, units.len() as int);
}

/// The acts of the datagrams before the `m`-th, from the `lo`-th on.
#[verifier::spinoff_prover]
pub proof fn lemma_ys_taken(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, lo: int, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= lo <= m <= new.hist.len() - old.hist.len(),
    ensures
        sent_acts(old.hist.len() as int, old.slots[c].q, chain[m], m, unit_gens(old, c, now, new)).subrange(lo, m) == chain_acts(old, c, now,
            new).subrange(lo, m),
        sent_acts(old.hist.len() as int, old.slots[c].q, chain[m], m, unit_gens(old, c, now, new)).take(lo) == chain_acts(old, c, now,
            new).take(lo),
{
    let gs = unit_gens(old, c, now, new);
    let xs = chain_acts(old, c, now, new);
    let ys = sent_acts(old.hist.len() as int, old.slots[c].q, chain[m], m, gs);
    lemma_sent_so_far(old, c, now, new, chain, paths, m);
    assert(ys == xs.take(m));
    lemma_of_take(xs, lo, m);
    assert(ys.take(lo) =~= xs.take(lo));
}

/// A stuck table holds the most records there are, and they are its spaces'.
pub proof fn lemma_stuck_count(v: SpecConn)
    requires
        conn_table_stuck(v),
    ensures
        ({
            let r = v.ld.now_state().v;
            r.space_count[0] + r.space_count[1] + r.space_count[2] >= MAX_RECORDS && !rec_has_backlog(r)
        }),
{
    let r = v.ld.now_state().v;
    assert(r.records_total >= MAX_RECORDS && !rec_has_backlog(r)) by {
    }
    assert(r.records_total == r.space_count[0] + r.space_count[1] + r.space_count[2]) by {
        reveal_with_fuel(quic::api::recovery::stale_left_s, 1);
    }
}

/// Where the glue finds the table stuck, the list `g` with the datagrams since has as many packets outstanding as the table holds.
#[verifier::spinoff_prover]
pub proof fn lemma_stuck_records(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, m: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        lo <= m,
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        conn_table_stuck(chain[m].h3s.conn),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let aa = g + chain_acts(run[n], c, now, run[n + 1]).subrange(lo, m);
            let r = chain[m].h3s.conn.ld;
            &&& tracked(h, cfg, ls[j], aa) >= MAX_RECORDS
            // the list against the connection's recovery
            &&& quic::api_spec::ld_run::ld_ok(r)
            &&& crate::recs::tied(quic::api_spec::ld_run::sents(r.steps), crate::recs::flights(h, aa), run[n].slots[c].addrs)
            &&& r.now_state().v.space_gen == run[n].slots[c].q.h3s.conn.ld.now_state().v.space_gen
        }),
{
    hide(server_ok_run);
    let old = run[n];
    let v = chain[m].h3s.conn;
    lemma_who_tps(h, cfg, run, units, ls, n, c, now);
    let gs = unit_gens(old, c, now, run[n + 1]);
    lemma_ys_taken(old, c, now, run[n + 1], chain, paths, lo, m);
    lemma_stuck_count(v);
    reveal(based_at);
    crate::table_at::lemma_tracked_chain(h, cfg, ls, run, units, n, c, now, chain, paths, gs, g, lo, m);
}

/// Where the glue finds the table stuck by a PATH_RESPONSE, the plain acts so far owe an echo.
#[verifier::spinoff_prover]
pub proof fn lemma_stuck_echo(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int) -> (x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        0 <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        conn_table_stuck(chain[m].h3s.conn),
        exists|p: PathId| #[trigger] owed_ch(chain[m].h3s.conn, p) > 0,
    ensures
        echoes_due(h, led_of(run, units, n).0.ls[led_of(run, units, n).0.who[c]].acts + chain_acts(run[n], c, now, run[n + 1]).take(m), x) > 0,
{
    let (old, new, w) = (run[n], run[n + 1], led_of(run, units, n).0);
    let k = new.hist.len() - old.hist.len();
    let v = chain[m].h3s.conn;
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
        reveal(run_ok);
    }
    assert(sent_ok(old, c, now, new) && old.hist.is_prefix_of(new.hist) && new.hist.is_prefix_of(h)) by {
        reveal(server_ok_run);
        crate::taken::lemma_prefix(h, cfg, run, units, n + 1);
    }
    assert(w.who.contains_key(c)) by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    let j = w.who[c];
    let gs = unit_gens(old, c, now, new);
    let xs = chain_acts(old, c, now, new);
    let ys = sent_acts(old.hist.len() as int, old.slots[c].q, chain[m], m, gs);
    lemma_sent_so_far(old, c, now, new, chain, paths, m);
    assert(ys == xs.take(m));
    let a0 = w.ls[j].acts;
    let a = a0 + ys;
    // the echo, by the acts
    lemma_amps_upto(h, cfg, run, units, n);
    assert(slot_amp(h, old, w, c)) by {
        reveal(amps_told);
    }
    lemma_shape(old, c, now, new, chain, paths);
    lemma_chain_amp(h, w.owner, j, old.hist.len() as int, new.hist, old.slots[c], now, paths, chain, k, a0, gs, m);
    let am = old.slots[c].addrs;
    assert(echoes_by(h, a, v, am)) by {
        reveal(amp_told);
    }
    let p = choose|p: PathId| #[trigger] owed_ch(v, p) > 0;
    reveal(crate::echo_from::echoes_by);
    assert(am.contains_key(p));
    let x = am[p];
    assert(echoes_due(h, a, x) > 0);
    x
}

/// Where the glue finds the table stuck and sends again, the lists of acts so far are full; and if that datagram leaves a close unsent, both
/// owe an echo.
#[verifier::spinoff_prover]
pub proof fn lemma_stuck_full(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, m: int, r: Option<PathId>, out: Seq<u8>)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        lo <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        conn_table_stuck(chain[m].h3s.conn),
        transmit_step(chain[m], now, chain[m + 1], r, out),
        last_open(run, n, c, chain, lo) || chain[m + 1].h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (j, xs) = (led_of(run, units, n).0.who[c], chain_acts(run[n], c, now, run[n + 1]));
            let (la, wa) = (led_of(run, units, n).0.ls[j].acts + xs.take(m), g + xs.subrange(lo, m));
            &&& both_full(h, cfg, ls[j], whole(run, units, ls)[j], la, wa)
            &&& unsent(chain[m + 1]) ==> both_echo(h, cfg, ls[j], whole(run, units, ls)[j], la, wa)
        }),
{
    hide(server_ok_run);
    if exists|p: PathId| #[trigger] owed_ch(chain[m].h3s.conn, p) > 0 {
        lemma_stuck_owed(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, m);
        reveal(both_full);
    } else {
        lemma_stuck_done_at(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, m, r, out);
        reveal(both_full);
    }
}

/// ... by a PATH_RESPONSE: both lists owe an echo.
#[verifier::spinoff_prover]
pub proof fn lemma_stuck_owed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, m: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        lo <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        conn_table_stuck(chain[m].h3s.conn),
        exists|p: PathId| #[trigger] owed_ch(chain[m].h3s.conn, p) > 0,
    ensures
        ({
            let (j, xs) = (led_of(run, units, n).0.who[c], chain_acts(run[n], c, now, run[n + 1]));
            both_echo(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs.take(m), g + xs.subrange(lo, m))
        }),
{
    reveal(both_echo);
    let (old, new, w) = (run[n], run[n + 1], led_of(run, units, n).0);
    let x = lemma_stuck_echo(h, cfg, run, units, ls, n, c, now, chain, paths, m);
    lemma_stuck_records(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, m);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(w.who.contains_key(c)) by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    let j = w.who[c];
    let l = ls[j];
    let mm = whole(run, units, ls)[j];
    let all = chain_acts(old, c, now, new);
    lemma_sent_so_far(old, c, now, new, chain, paths, m);
    let (a0, b0) = (w.ls[j].acts + all.take(lo), g);
    let zs = all.subrange(lo, m);
    lemma_of_join(w.ls[j].acts, all, lo, m);
    lemma_plain_base(h, cfg, run, units, ls, n, c, now, chain, paths, lo);
    lemma_all_sent(all, lo, m);
    lemma_based_alike(run, units, ls, n, c, now, chain, g, lo);
    lemma_full_both(h, cfg, l, mm, a0, b0, zs, x);
}

/// ... by the HANDSHAKE_DONE: the datagram closes, so `chain[m]` is the last open state and `g` is the whole list there; the close is sent.
#[verifier::spinoff_prover]
pub proof fn lemma_stuck_done_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, m: int, r: Option<PathId>, out: Seq<u8>)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        lo <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        conn_table_stuck(chain[m].h3s.conn),
        done_owed(chain[m].h3s.conn),
        transmit_step(chain[m], now, chain[m + 1], r, out),
        last_open(run, n, c, chain, lo) || chain[m + 1].h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (j, xs) = (led_of(run, units, n).0.who[c], chain_acts(run[n], c, now, run[n + 1]));
            done_full(h, cfg, whole(run, units, ls)[j], g + xs.subrange(lo, m))
        }),
        !unsent(chain[m + 1]),
{
    hide(server_ok_run);
    let (old, new) = (run[n], run[n + 1]);
    lemma_stuck_closes(chain[m], now, chain[m + 1], r, out);
    lemma_stuck_is_last(run, n, c, now, chain, paths, lo, m);
    crate::stuck_acts::lemma_stuck_dropped(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, m);
    let j = led_of(run, units, n).0.who[c];
    let mm = whole(run, units, ls)[j];
    let xs = chain_acts(old, c, now, new);
    let wa = g + xs.subrange(lo, m);
    assert(wa.take(wa.len() as int) =~= wa);
    assert(done_at(h, cfg, mm, wa, wa.len() as int));
}

/// A state after which the connection is not open is the one `g` follows, where it is open itself.
pub proof fn lemma_stuck_is_last(run: Seq<SpecServer>, n: int, c: ConnId, now: u64, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, lo: int, m: int)
    requires
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        0 <= lo <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        chain[m].h3s.conn.v_phase_spec() is Open,
        !(chain[m + 1].h3s.conn.v_phase_spec() is Open),
        last_open(run, n, c, chain, lo) || chain[m + 1].h3s.conn.v_phase_spec() is Open,
    ensures
        m == lo,
{
    let (old, new) = (run[n], run[n + 1]);
    lemma_shape(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_closed_keeps((false, false), old, c, now, new, chain, paths, m + 1, k + 1);
    assert(chain[k + 1] == new.slots[c].q);
}

/// Plain acts and whole ones, after datagrams sent: an echo owed by the one and a table full by the other are both of each.
#[verifier::spinoff_prover]
pub proof fn lemma_full_both(h: Seq<Ev>, cfg: SpecConfig, l: Life, mm: Life, a0: Seq<Act>, b0: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        alike(l, mm, a0, b0),
        a0.len() > 0 && b0.len() > 0 && starts(a0) && starts(b0),
        crate::woven::plain_acts(a0),
        forall|i: int| 0 <= i < ys.len() ==> (#[trigger] ys[i]) is Sent,
        echoes_due(h, a0 + ys, x) > 0,
        tracked(h, cfg, l, b0 + ys) >= MAX_RECORDS,
    ensures
        echo_table(h, cfg, l, a0 + ys),
        echo_table(h, cfg, mm, b0 + ys),
{
    let (a, b) = (a0 + ys, b0 + ys);
    crate::woven::lemma_strip_cat(a0, ys);
    crate::woven::lemma_strip_cat(b0, ys);
    assert(strip(a) == strip(b) && starts(a) && starts(b)) by {
        assert(a[0] == a0[0]);
        assert(b[0] == b0[0]);
    }
    assert(alike(l, mm, b, b) && alike(l, l, b, a) && alike(l, mm, a, b));
    lemma_tracked_more(h, cfg, l, mm, b, b);
    assert(forall|kd: PacketKind, pn: u64| !is_acked(a0, kd, pn) && !is_lost(a0, kd, pn)) by {
        reveal(crate::woven::plain_acts);
    }
    lemma_sends_decide(a0, ys);
    lemma_tracked_more(h, cfg, l, l, b, a);
    lemma_folds(h, cfg, l, mm, a, b);
    assert(echoes_due(h, b, x) == echoes_due(h, a, x));
    assert(a.take(a.len() as int) =~= a && b.take(b.len() as int) =~= b);
    assert(echo_at(h, cfg, l, a, a.len() as int));
    assert(echo_at(h, cfg, mm, b, b.len() as int));
}

/// The states of the unit: `slot_why` holds at each, by the acts so far.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, m: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        lo <= m <= run[n + 1].hist.len() - run[n].hist.len(),
        last_open(run, n, c, chain, lo) || chain[m].h3s.conn.v_phase_spec() is Open,
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + chain_acts(run[n], c, now, run[n + 1]).take(lo), g,
                chain[lo])
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs.take(m), g + xs.subrange(lo, m), chain[m])
        }),
    decreases m,
{
    hide(run_ok);
    let (old, new) = (run[n], run[n + 1]);
    let j = led_of(run, units, n).0.who[c];
    let (l, mm, a) = (ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts);
    let xs = chain_acts(old, c, now, new);
    if m == lo {
        assert(g + xs.subrange(lo, lo) =~= g);
    } else {
        let y = m - 1;
        let h0 = old.hist.len() as int;
        lemma_shape(old, c, now, new, chain, paths);
        assert(chain[m].h3s.conn.v_phase_spec() is Open ==> chain[y].h3s.conn.v_phase_spec() is Open) by {
            if !(chain[y].h3s.conn.v_phase_spec() is Open) {
                lemma_closed_keeps((false, false), old, c, now, new, chain, paths, y, m);
            }
        }
        lemma_chain_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, y);
        let out = ev_data(new.hist[h0 + y]);
        assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, y));
        lemma_one_step(new.hist, h0, old.slots[c], now, paths, chain, y);
        lemma_sent_so_far(old, c, now, new, chain, paths, m);
        lemma_chain_dgram(old, c, now, new, chain, paths, y);
        let (p, q) = (chain[y], chain[m]);
        if conn_table_stuck(p.h3s.conn) {
            lemma_stuck_full(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, y, Some(paths[y]), out);
        }
        if !(p.h3s.conn.v_phase_spec() is Open) || conn_table_stuck(p.h3s.conn) {
            lemma_only_closes_at(old, c, now, new, chain, paths, y);
            lemma_full_on(h, cfg, l, mm, a, g, xs, lo, y);
        }
        lemma_step_why(p, now, q, Some(paths[y]), out, both_full(h, cfg, l, mm, a + xs.take(y), g + xs.subrange(lo, y)),
            both_echo(h, cfg, l, mm, a + xs.take(y), g + xs.subrange(lo, y)), both_full(h, cfg, l, mm, a + xs.take(m), g + xs.subrange(lo, m)),
            both_echo(h, cfg, l, mm, a + xs.take(m), g + xs.subrange(lo, m)));
    }
}

/// A datagram with a close is sent by a connection with a reason, by the table full before it.
#[verifier::spinoff_prover]
pub proof fn lemma_dgram_reasoned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, i: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        lo <= i < run[n + 1].hist.len() - run[n].hist.len(),
        has_close(chain_acts(run[n], c, now, run[n + 1])[i]->Sent_ps),
        last_open(run, n, c, chain, lo) || chain[i + 1].h3s.conn.v_phase_spec() is Open,
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + chain_acts(run[n], c, now, run[n + 1]).take(lo), g,
                chain[lo])
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            reasoned_by((true, both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs.take(i),
                g + xs.subrange(lo, i))), chain[i + 1])
        }),
{
    hide(run_ok);
    let (old, new) = (run[n], run[n + 1]);
    let j = led_of(run, units, n).0.who[c];
    let xs = chain_acts(old, c, now, new);
    let t = both_full(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs.take(i), g + xs.subrange(lo, i));
    let h0 = old.hist.len() as int;
    lemma_shape(old, c, now, new, chain, paths);
    assert(chain[i + 1].h3s.conn.v_phase_spec() is Open ==> chain[i].h3s.conn.v_phase_spec() is Open) by {
        if !(chain[i].h3s.conn.v_phase_spec() is Open) {
            lemma_closed_keeps((false, false), old, c, now, new, chain, paths, i, i + 1);
        }
    }
    lemma_chain_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, i);
    assert(sent_at(new.hist, h0, old.slots[c], now, paths, chain, i));
    lemma_one_step(new.hist, h0, old.slots[c], now, paths, chain, i);
    if conn_table_stuck(chain[i].h3s.conn) {
        lemma_stuck_full(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, i, Some(paths[i]), ev_data(new.hist[h0 + i]));
    }
    lemma_chain_dgram(old, c, now, new, chain, paths, i);
    lemma_sent_so_far(old, c, now, new, chain, paths, i + 1);
    assert(xs[i] == sent_acts(h0, old.slots[c].q, chain[i + 1], i + 1, unit_gens(old, c, now, new))[i]) by {
        assert(xs.take(i + 1)[i] == xs[i]);
    }
    assert(chain[i + 1].h3s.conn.v_out_log().len() == old.slots[c].q.h3s.conn.v_out_log().len() + i + 1) by {
        crate::outs::lemma_chain_log(new.hist, h0, old.slots[c], now, paths, chain, new.hist.len() - h0, i + 1);
    }
    let q = chain[i + 1];
    lemma_has_close(q.h3s.conn.v_out_log().last(), xs[i]->Sent_ps);
    lemma_close_by((true, t), chain[i], now, q, Some(paths[i]), ev_data(new.hist[h0 + i]));
}

#[verifier::spinoff_prover]
pub proof fn lemma_has_close(d: quic::datagram::SpecOutDatagram, ps: Seq<SpecOutPacket>)
    requires
        ps == d.packets,
        has_close(ps),
    ensures
        !quic::conn::no_close(d),
{
    let (p, x) = choose|p: int, x: int| 0 <= p < ps.len() && 0 <= x < ps[p].frames.len() && #[trigger] ps[p].frames[x] is ConnectionClose;
    assert(d.packets[p].frames[x] is ConnectionClose);
}

/// The last call of the unit, which sends nothing, keeps `why_so`.
#[verifier::spinoff_prover]
pub proof fn lemma_end_tabled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        last_open(run, n, c, chain, lo) || run[n + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + chain_acts(run[n], c, now, run[n + 1]).take(lo), g,
                chain[lo])
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + xs, g + xs.subrange(lo, xs.len() as int),
                run[n + 1].slots[c].q)
        }),
{
    let (old, new) = (run[n], run[n + 1]);
    let k = new.hist.len() - old.hist.len();
    let j = led_of(run, units, n).0.who[c];
    let (l, mm, a) = (ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts);
    let xs = chain_acts(old, c, now, new);
    lemma_shape(old, c, now, new, chain, paths);
    assert(chain[k + 1] == new.slots[c].q);
    assert(chain[k + 1].h3s.conn.v_phase_spec() is Open ==> chain[k].h3s.conn.v_phase_spec() is Open) by {
        if !(chain[k].h3s.conn.v_phase_spec() is Open) {
            lemma_closed_keeps((false, false), old, c, now, new, chain, paths, k, k + 1);
        }
    }
    lemma_chain_tabled(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, k);
    lemma_sent_so_far(old, c, now, new, chain, paths, k);
    assert(xs.take(k) =~= xs);
    assert(xs.len() == k && xs.subrange(lo, k) =~= xs.subrange(lo, xs.len() as int));
    if chain[k + 1] != chain[k] {
        if conn_table_stuck(chain[k].h3s.conn) {
            lemma_stuck_full(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, k, None, Seq::empty());
        }
        let (full, echo) = (both_full(h, cfg, l, mm, a + xs, g + xs.subrange(lo, k)), both_echo(h, cfg, l, mm, a + xs, g + xs.subrange(lo, k)));
        lemma_step_why(chain[k], now, chain[k + 1], None, Seq::empty(), full, echo, full, echo);
    }
}

/// `lemma_known_judged`, the plain acts and those of the datagrams cut at `lo`: the whole list `g` answers to the first `lo` of them.
pub proof fn lemma_known_split(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, mm: Life, a: Seq<Act>, xs: Seq<Act>, lo: int, i: int, g: Seq<Act>,
    ps: Seq<SpecOutPacket>, q: SpecQuicServer, kind: PacketKind)
    requires
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
        a.len() > 0 && a[0] == ls[j].acts[0],
        0 <= lo <= i <= xs.len(),
        g.len() > 0,
        alike(ls[j], mm, a + xs.take(lo), g),
        ground(h, cfg.chains, ls[j].tp, a + xs.take(i), ps, q),
        !(q.h3s.conn.v_phase_spec() is Open),
        q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && x == INTERNAL_ERROR,
        reason_by((false, false), q, INTERNAL_ERROR),
    ensures
        close_known(h, cfg, ls[j], a + xs.take(i), kind, false, INTERNAL_ERROR),
        close_known(h, cfg, mm, g + xs.subrange(lo, i), kind, false, INTERNAL_ERROR),
{
    let (a0, zs) = (a + xs.take(lo), xs.subrange(lo, i));
    lemma_of_join(a, xs, lo, i);
    assert(a0[0] == a[0]);
    lemma_known_judged(h, cfg, ls, j, mm, a0, g, zs, ps, q, kind);
}

/// A datagram of the unit with a close of INTERNAL_ERROR, the connection closed at the unit's end.
#[verifier::spinoff_prover]
pub proof fn lemma_dgram_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, n: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, g: Seq<Act>, lo: int, i: int, p: int, x: int)
    requires
        based(run, units, ls, n, c, now, chain, g, lo),
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= n < units.len(),
        units[n] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[n], c, now, run[n + 1], chain, paths),
        chain == crate::recovered::chain_of(run[n], c, now, run[n + 1]).0,
        paths == crate::recovered::chain_of(run[n], c, now, run[n + 1]).1,
        lo <= i < run[n + 1].hist.len() - run[n].hist.len(),
        last_open(run, n, c, chain, lo),
        ({
            let j = led_of(run, units, n).0.who[c];
            slot_why(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, n).0.ls[j].acts + chain_acts(run[n], c, now, run[n + 1]).take(lo), g,
                chain[lo])
        }),
        ({
            let ps = chain_acts(run[n], c, now, run[n + 1])[i]->Sent_ps;
            &&& 0 <= p < ps.len() && 0 <= x < ps[p].frames.len()
            &&& ps[p].frames[x] matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR
        }),
    ensures
        ({
            let j = led_of(run, units, n).0.who[c];
            let xs = chain_acts(run[n], c, now, run[n + 1]);
            let k = xs[i]->Sent_ps[p].kind;
            // the plain list cannot say a HANDSHAKE_DONE was lost
            &&& close_known(h, cfg, ls[j], led_of(run, units, n).0.ls[j].acts + xs.take(i), k, false, INTERNAL_ERROR)
                || done_full(h, cfg, whole(run, units, ls)[j], g + xs.subrange(lo, i))
            &&& close_known(h, cfg, whole(run, units, ls)[j], g + xs.subrange(lo, i), k, false, INTERNAL_ERROR)
        }),
{
    hide(run_ok);
    let (old, new) = (run[n], run[n + 1]);
    let kn = new.hist.len() - old.hist.len();
    let w = led_of(run, units, n).0;
    let j = w.who[c];
    let (l, mm, a) = (ls[j], whole(run, units, ls)[j], w.ls[j].acts);
    let xs = chain_acts(old, c, now, new);
    let (a1, b1) = (a + xs.take(i), g + xs.subrange(lo, i));
    let ps = xs[i]->Sent_ps;
    assert(has_close(ps)) by {
        assert(ps[p].frames[x] is ConnectionClose);
    }
    lemma_dgram_reasoned(h, cfg, run, units, ls, n, c, now, chain, paths, g, lo, i);
    let t = both_full(h, cfg, l, mm, a1, b1);
    assert(reasoned_by((true, t), chain[i + 1]));
    let q = new.slots[c].q;
    lemma_shape(old, c, now, new, chain, paths);
    assert(chain[kn + 1] == q);
    lemma_closed_keeps((false, false), old, c, now, new, chain, paths, i + 1, kn + 1);
    // the end's connection is behind the datagram
    lemma_unit_grounds(h, cfg, run, units, n);
    let w2 = led_of(run, units, n + 1).0;
    lemma_unit_acts(h, cfg, run, units, n, c, now);
    let m2 = w2.ls[j];
    let at = a.len() + i;
    assert(m2.acts == a + xs);
    lemma_sent_so_far(old, c, now, new, chain, paths, 0);
    assert(m2.acts[at] == xs[i]);
    assert(m2.acts.take(at) =~= a1);
    assert(xs[i] is Sent);
    assert(ground(h, cfg.chains, m2.tp, a1, ps, q));
    lemma_life_here(h, cfg, run, units, ls, n, c);
    crate::wrote::lemma_led_step(h, cfg, run, units, n);
    assert(m2.tp == l.tp) by {
        assert(crate::master::life_grows(w.ls[j], w2.ls[j]));
    }
    lemma_ground_why(h, cfg.chains, l.tp, a1, ps, q, p, x);
    let (app, code, why) = q.h3s.conn.v_close_spec()->0;
    assert(!app && code == INTERNAL_ERROR) by {
        assert(ps[p].frames[x] == close_frame_spec(app, code, why, ps[p].kind));
    }
    assert(chain[i + 1].h3s.conn.v_close_spec() == q.h3s.conn.v_close_spec());
    let kind = ps[p].kind;
    if t {
        lemma_full_closes(h, cfg, l, mm, a1, b1);
    } else {
        assert(reason_by((false, false), chain[i + 1], INTERNAL_ERROR));
        assert(reasoned_by((false, false), chain[i + 1]));
        assert(reason_by((false, false), q, INTERNAL_ERROR));
        lemma_based_alike(run, units, ls, n, c, now, chain, g, lo);
        assert(a.len() > 0 && a[0] == l.acts[0] && g.len() > 0);
        lemma_known_split(h, cfg, ls, j, mm, a, xs, lo, i, g, ps, q, kind);
    }
}

/// What a full table lets the server close by, of each list.
proof fn lemma_full_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, la: Seq<Act>, wa: Seq<Act>)
    requires
        both_full(h, cfg, l, m, la, wa),
    ensures
        may_close(h, cfg, l, la, false, INTERNAL_ERROR) || done_full(h, cfg, m, wa),
        may_close(h, cfg, m, wa, false, INTERNAL_ERROR),
{
    reveal(both_full);
    if both_echo(h, cfg, l, m, la, wa) {
        reveal(both_echo);
    } else {
        let n = choose|n: int| #[trigger] done_at(h, cfg, m, wa, n);
        assert(full_at(h, cfg, m, wa, n));
    }
}

/// Where the table was not full, the close is the connection's own, and known by both lists of acts.
#[verifier::spinoff_prover]
pub proof fn lemma_known_judged(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, mm: Life, a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>,
    ps: Seq<SpecOutPacket>, q: SpecQuicServer, kind: PacketKind)
    requires
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
        a.len() > 0 && a[0] == ls[j].acts[0],
        b.len() > 0,
        alike(ls[j], mm, a, b),
        ground(h, cfg.chains, ls[j].tp, a + ys, ps, q),
        !(q.h3s.conn.v_phase_spec() is Open),
        q.h3s.conn.v_close_spec() matches Some((app, x, _)) && !app && x == INTERNAL_ERROR,
        reason_by((false, false), q, INTERNAL_ERROR),
    ensures
        close_known(h, cfg, ls[j], a + ys, kind, false, INTERNAL_ERROR),
        close_known(h, cfg, mm, b + ys, kind, false, INTERNAL_ERROR),
{
    let (l, a1, b1) = (ls[j], a + ys, b + ys);
    lemma_began(h, cfg, ls, j);
    assert(a1.len() > 0 && a1[0] == a[0]);
    lemma_reason_judged(h, cfg, l, a1, ps, q, INTERNAL_ERROR);
    lemma_known_both(h, cfg, l, mm, a, b, ys, kind);
}

/// What is known by plain acts is known by whole ones: the two differ only in what recovery did.
#[verifier::spinoff_prover]
pub proof fn lemma_known_both(h: Seq<Ev>, cfg: SpecConfig, l: Life, mm: Life, a: Seq<Act>, b: Seq<Act>, ys: Seq<Act>, kind: PacketKind)
    requires
        a.len() > 0 && b.len() > 0,
        alike(l, mm, a, b),
        acts_so(h, cfg, l, a + ys, INTERNAL_ERROR),
    ensures
        close_known(h, cfg, l, a + ys, kind, false, INTERNAL_ERROR),
        close_known(h, cfg, mm, b + ys, kind, false, INTERNAL_ERROR),
{
    let (a1, b1) = (a + ys, b + ys);
    // blind to what recovery did
    crate::woven::lemma_strip_cat(a, ys);
    crate::woven::lemma_strip_cat(b, ys);
    assert(alike(l, mm, a1, b1)) by {
        assert(a1[0] == a[0]);
        assert(b1[0] == b[0]);
    }
    reveal(acts_so);
    if broken(h, cfg, l, a1, false, INTERNAL_ERROR) {
        lemma_broken(h, cfg, l, mm, a1, b1, false, INTERNAL_ERROR);
    } else {
        lemma_may(h, cfg, l, mm, a1, b1, false, INTERNAL_ERROR);
    }
}

/// The act and the address of `echo_table`.
proof fn lemma_echo_parts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> (w: (int, Addr))
    requires
        echo_table(h, cfg, l, a),
    ensures
        0 <= w.0 <= a.len(),
        tracked(h, cfg, l, a.take(w.0)) >= MAX_RECORDS,
        echoes_due(h, a.take(w.0), w.1) > 0,
        forall|i: int| w.0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)),
{
    let n = choose|n: int| #[trigger] echo_at(h, cfg, l, a, n);
    let x = choose|x: Addr| #[trigger] echoes_due(h, a.take(n), x) > 0;
    (n, x)
}

/// ... and those give it.
proof fn lemma_echo_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        0 <= n <= a.len(),
        tracked(h, cfg, l, a.take(n)) >= MAX_RECORDS,
        echoes_due(h, a.take(n), x) > 0,
        forall|i: int| n <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)),
    ensures
        echo_table(h, cfg, l, a),
{
    assert(full_at(h, cfg, l, a, n));
    assert(echo_at(h, cfg, l, a, n));
}

/// A full table stays one over the same acts with more, or fewer, of loss recovery's: both lists begin the life's.
#[verifier::spinoff_prover]
pub proof fn lemma_full_moved(h: Seq<Ev>, cfg: SpecConfig, m: Life, wa: Seq<Act>, y: Seq<Act>)
    requires
        echo_table(h, cfg, m, wa),
        wa.is_prefix_of(m.acts) && y.is_prefix_of(m.acts),
        strip(wa) == strip(y),
        starts(wa) && starts(y),
    ensures
        echo_table(h, cfg, m, y),
{
    hide(echo_table);
    let (n, x) = lemma_echo_parts(h, cfg, m, wa);
    if wa.len() <= y.len() {
        let rest = y.skip(wa.len() as int);
        assert(y =~= wa + rest);
        crate::woven::lemma_strip_cat(wa, rest);
        assert(strip(rest) =~= Seq::<Act>::empty());
        assert forall|i: int| wa.len() <= i < y.len() implies !((#[trigger] y[i]) is Sent) by {
            assert(y[i] == rest[i - wa.len()]);
            if y[i] is Sent {
                lemma_strip_has(rest, i - wa.len());
            }
        }
        assert(y.take(n) =~= wa.take(n));
        assert forall|i: int| n <= i < y.len() implies ((#[trigger] y[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
            if i < wa.len() {
                assert(y[i] == wa[i]);
            }
        }
        lemma_echo_here(h, cfg, m, y, n, x);
    } else if n <= y.len() {
        assert(y.take(n) =~= wa.take(n));
        assert forall|i: int| n <= i < y.len() implies ((#[trigger] y[i]) matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
            assert(y[i] == wa[i]);
        }
        lemma_echo_here(h, cfg, m, y, n, x);
    } else {
        let a = wa.take(n);
        assert(a =~= y + a.skip(y.len() as int));
        crate::woven::lemma_strip_cat(y, a.skip(y.len() as int));
        assert(wa =~= a + wa.skip(n));
        crate::woven::lemma_strip_cat(a, wa.skip(n));
        assert(strip(a) =~= strip(y)) by {
            assert(strip(y) =~= strip(a) + strip(wa.skip(n)));
            assert(strip(a) =~= strip(y) + strip(a.skip(y.len() as int)));
        }
        assert(a[0] == wa[0] || a.len() == 0);
        assert(alike(m, m, a, y) && alike(m, m, y, a));
        assert(forall|kd: PacketKind, pn: u64| #[trigger] is_acked(y, kd, pn) ==> is_acked(a, kd, pn)) by {
            assert forall|kd: PacketKind, pn: u64| #[trigger] is_acked(y, kd, pn) implies is_acked(a, kd, pn) by {
                let i = choose|i: int| 0 <= i < y.len() && ((#[trigger] y[i]) matches Act::Acked { k: k2, pn: q, .. } && k2 == kd && q == pn);
                assert(a[i] == y[i]);
            }
        }
        assert(forall|kd: PacketKind, pn: u64| #[trigger] is_lost(y, kd, pn) ==> is_lost(a, kd, pn)) by {
            assert forall|kd: PacketKind, pn: u64| #[trigger] is_lost(y, kd, pn) implies is_lost(a, kd, pn) by {
                let i = choose|i: int| 0 <= i < y.len() && ((#[trigger] y[i]) matches Act::Lost { k: k2, pn: q, .. } && k2 == kd && q == pn);
                assert(a[i] == y[i]);
            }
        }
        crate::tabled::lemma_tracked_more(h, cfg, m, m, a, y);
        lemma_folds(h, cfg, m, m, a, y);
        assert(echoes_due(h, y, x) == echoes_due(h, a, x));
        assert(y.take(y.len() as int) =~= y);
        lemma_echo_here(h, cfg, m, y, y.len() as int, x);
    }
}

/// An act that recovery does not write is in the plain ones.
proof fn lemma_strip_has(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        !is_rec(a[i]),
    ensures
        strip(a).len() > 0,
    decreases a.len(),
{
    if i < a.len() - 1 {
        assert(a.drop_last()[i] == a[i]);
        lemma_strip_has(a.drop_last(), i);
    }
}

} // verus!
