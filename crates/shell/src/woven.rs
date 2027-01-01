//! The lives of a run with loss recovery's acts (master clauses B7 and B8; carryover mm-rec-acts): `whole` puts into each life of
//! `exact::led_of` the acts of the steps that its connection's recovery took (`LdRun`), each where it was taken. What an ACK frame
//! decided stands right after the packet that brought it: each ACK frame's steps begin with one `Named` step, so the steps from the
//! n-th to the next are the n-th frame's. A datagram sent stands before the steps that send its packets, and after those before them,
//! so a packet is a life's before anything is decided of it.
//! Where the connection did not follow its client to a path that it cannot use, `pathed` puts in the act that says so (mm-path-act).
//! No step of a connection that stays open is left out, and nothing is said that is no step's; stripped of these acts a life is the one it was (`lemma_whole_same`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::pathed::{lemma_pathed_strip, lemma_turned_tallied, lemma_turned_decided, lemma_turned_judged, lemma_turned_last, on_road, pathed, road, turned};
#[cfg(verus_keep_ghost)]
use crate::decided::{agrees, all_judged, lemma_agrees_as};
use crate::recs::*;
#[cfg(verus_keep_ghost)]
use crate::tally::tallied;
#[cfg(verus_keep_ghost)]
use crate::acked_run::{all_named, named};
#[cfg(verus_keep_ghost)]
use crate::recovered::{chain_of, chain_rec, Rec};
use crate::strip::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api::ld_timer::rfc_pto_time_and_space;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{est_dur, pc_declared, pc_rtt};
use quic::api_spec::conn_api::{SpecPathRtt, SpecRecBatch, SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::flying;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::clamped;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::cut_at;
#[cfg(verus_keep_ghost)]
use quictls::qsg::fed_one::{fed_cut, last_got};
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

// =====================================================================================================================
// The acts of one step
// =====================================================================================================================

pub open spec fn space_kind(i: nat) -> PacketKind {
    if i == 0 {
        PacketKind::Initial
    } else if i == 1 {
        PacketKind::Handshake
    } else {
        PacketKind::OneRtt
    }
}

/// `q` is the path that recovery's slot `s` is of now: the latest that took it.
pub open spec fn holds_slot(addrs: Map<PathId, Addr>, s: PathId, q: PathId) -> bool {
    addrs.contains_key(q) && path_slot(q) == s && forall|p: PathId| #[trigger] addrs.contains_key(p) && path_slot(p) == s ==> p <= q
}

pub open spec fn slot_addr(addrs: Map<PathId, Addr>, s: PathId) -> Addr {
    addrs[choose|q: PathId| #[trigger] holds_slot(addrs, s, q)]
}

/// The lost batch `rs` showed persistent congestion on slot `q` (RFC 9002 §7.6), as `pc_apply` judges it.
pub open spec fn persists_on(v: SpecRecovery, b: SpecRecBatch, mad: u64, q: PathId) -> bool {
    v.cc.contains_key(q) && pc_declared(b.records, q, v.cc[q], pc_rtt(v.rtt[q], b.floor), est_dur(b.est, q, mad))
}

/// One act for each path that the first `n` records of the batch are of, if it did.
pub open spec fn persist_acts(v: SpecRecovery, b: SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int) -> Seq<Act>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        let (xs, q) = (persist_acts(v, b, mad, addrs, n - 1), b.records[n - 1].path);
        if persists_on(v, b, mad, q) && forall|i: int| 0 <= i < n - 1 ==> (#[trigger] b.records[i]).path != q {
            xs.push(Act::Persist { to: slot_addr(addrs, q) })
        } else {
            xs
        }
    }
}

/// The controller takes the backlog's next record; after a lost batch's last, persistent congestion is judged.
pub open spec fn pump_acts(v: SpecRecovery, w: SpecRecovery, mad: u64, addrs: Map<PathId, Addr>) -> Seq<Act> {
    if v.teardown > 0 || v.backlog.len() == 0 || v.backlog[0].gen != v.space_gen[v.backlog[0].space as int] {
        Seq::empty()
    } else {
        let b = v.backlog[0];
        let r = b.records[b.next as int];
        let grow = !b.lost && v.cc.contains_key(r.path) && !v.cc[r.path].app_limited;
        seq![Act::Counted { k: space_kind(b.space), pn: r.pn, grow }] + if b.lost && b.next + 1 >= b.records.len() {
            persist_acts(w, b, mad, addrs, b.records.len() as int)
        } else {
            Seq::empty()
        }
    }
}

/// The packets `s[i..j]`, acknowledged.
pub open spec fn acked_acts(k: PacketKind, s: Seq<SpecRecord>, i: int, j: int) -> Seq<Act> {
    Seq::new((j - i) as nat, |x: int| Act::Acked { k, pn: s[i + x].pn })
}

/// The first `n` packets of `s`, lost by the round trips `est`.
pub open spec fn lost_acts(k: PacketKind, s: Seq<SpecRecord>, n: int, est: Map<PathId, SpecPathRtt>) -> Seq<Act> {
    Seq::new(n as nat, |x: int| Act::Lost { k, pn: s[x].pn, est: est[s[x].path] })
}

/// What step `act` from `a` to `b` is to the master theorem. A path's start, a new burst, a packet number given, a timer set and an RTT
/// sample are no acts there: it reads them off the others.
pub open spec fn step_acts(a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>) -> Seq<Act> {
    match act {
        LdAct::Acked { k, i, j, .. } => acked_acts(k, a.fl[sp(k)], i, j),
        LdAct::Lost { k, n, .. } => lost_acts(k, a.fl[sp(k)], n, a.v.rtt),
        LdAct::Evicted { k } => lost_acts(k, a.fl[sp(k)].subrange(1, 2), 1, a.v.rtt),
        LdAct::Pto { e, .. } => match rfc_pto_time_and_space(a.v, e) {
            Some((_, k)) => seq![Act::Pto { k }],
            None => Seq::empty(),
        },
        LdAct::Pump { mad, .. } => pump_acts(a.v, b.v, mad, addrs),
        _ => Seq::empty(),
    }
}

/// The acts of the steps `i` to `j` of `r`.
pub open spec fn run_acts(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int) -> Seq<Act>
    decreases j - i,
{
    if j <= i || j <= 0 || j > r.steps.len() {
        Seq::empty()
    } else {
        run_acts(r, addrs, i, j - 1) + step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs)
    }
}

// =====================================================================================================================
// Which steps go where
// =====================================================================================================================

/// A step that marks an ACK frame's beginning, or a packet in flight sent.
pub open spec fn marks(act: LdAct, tx: bool) -> bool {
    if tx {
        act is Sent
    } else {
        act is Named
    }
}

/// Where the `c`th mark after the `i`th step is, counted from 0; the end if there are fewer.
pub open spec fn nth_mark(s: Seq<LdStep>, tx: bool, i: int, c: nat) -> int
    decreases s.len() - i,
{
    if i < 0 || i >= s.len() {
        s.len() as int
    } else if !marks(s[i].act, tx) {
        nth_mark(s, tx, i + 1, c)
    } else if c == 0 {
        i
    } else {
        nth_mark(s, tx, i + 1, (c - 1) as nat)
    }
}

pub open spec fn acks_of(fs: Seq<SpecFrame>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        acks_of(fs.drop_last()) + if fs.last() is Ack {
            1nat
        } else {
            0
        }
    }
}

/// How many marks act `x` has: one for each ACK frame it brought, or each packet in flight it sent.
pub open spec fn marks_of(x: Act, tx: bool) -> nat {
    match x {
        Act::Opened { p, .. } if !tx => acks_of(p.frames),
        Act::Sent { ps, .. } if tx => flying(ps).len(),
        _ => 0,
    }
}

pub open spec fn marks_in(xs: Seq<Act>, tx: bool, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        marks_in(xs, tx, n - 1) + marks_of(xs[n - 1], tx)
    }
}

/// The steps up to here belong to the first `n` acts of `xs` or came before them: those of an act begin with its first mark.
pub open spec fn stop(r: LdRun, tx: bool, o: int, xs: Seq<Act>, n: int) -> int {
    nth_mark(r.steps, tx, o, marks_in(xs, tx, n))
}

// =====================================================================================================================
// One life
// =====================================================================================================================

/// The longest beginning of `a` with at most `n` acts that are not recovery's.
pub open spec fn upto(a: Seq<Act>, n: nat) -> nat
    decreases a.len(),
{
    if a.len() == 0 || strip(a).len() <= n {
        a.len()
    } else {
        upto(a.drop_last(), n)
    }
}

/// `x` after `a`: its datagram was taken up after as many of the acts as `x` says, and what recovery did for them.
pub open spec fn moved(a: Seq<Act>, x: Act) -> Act {
    match x {
        Act::Opened { at, off, gen, seen, p } => Act::Opened { at, off, gen, seen: upto(a, seen), p },
        Act::Refused { at, off, gen, seen, p, code } => Act::Refused { at, off, gen, seen: upto(a, seen), p, code },
        _ => x,
    }
}

pub open spec fn put(a: Seq<Act>, x: Act) -> Seq<Act> {
    if is_rec(x) {
        a
    } else {
        a.push(moved(a, x))
    }
}

/// Recovery's acts `ys` after `a`. A life begins with a packet received.
pub open spec fn join(a: Seq<Act>, ys: Seq<Act>) -> Seq<Act> {
    if a.len() == 0 {
        a
    } else {
        a + ys
    }
}

/// `b`, then the first `n` acts of `xs` with recovery's steps from the `o`th on, each at its place.
pub open spec fn weave(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int) -> Seq<Act>
    decreases n,
{
    if n <= 0 {
        join(b, run_acts(r, addrs, o, stop(r, tx, o, xs, 0)))
    } else {
        join(put(weave(r, addrs, tx, o, b, xs, n - 1), xs[n - 1]), run_acts(r, addrs, stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n)))
    }
}

/// ... and the steps after the last act.
pub open spec fn woven(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>) -> Seq<Act> {
    let n = xs.len() as int;
    join(weave(r, addrs, tx, o, b, xs, n), run_acts(r, addrs, stop(r, tx, o, xs, n), r.steps.len() as int))
}

/// `b`, then `xs`, and no step.
pub open spec fn put_all(b: Seq<Act>, xs: Seq<Act>) -> Seq<Act>
    decreases xs.len(),
{
    if xs.len() == 0 {
        b
    } else {
        put(put_all(b, xs.drop_last()), xs.last())
    }
}

// =====================================================================================================================
// The lives of a run
// =====================================================================================================================

/// The unit ended the connection of slot `c`: it was open before it, and is not after.
pub open spec fn ending_unit(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    &&& old.slots.contains_key(c)
    &&& old.slots[c].q.h3s.conn.v_phase_spec() is Open
    &&& !(new.slots[c].q.h3s.conn.v_phase_spec() is Open)
}

/// A transmit of slot `c` ended its connection: recovery's history as the last call on an open connection left it. What it sent after that
/// only closes (RFC 9000 §10.2).
pub open spec fn end_ld(old: SpecServer, now: u64, new: SpecServer, c: ConnId) -> LdRun {
    let x = Rec { r: old.slots[c].q.h3s.conn.ld, addrs: old.slots[c].addrs, n: 0 };
    chain_rec(chain_of(old, c, now, new).0, old.slots[c].addrs, 0, x, new.hist.len() - old.hist.len()).r
}

/// `z` is the history of slot `c` before the packet that ended its connection in a call of this unit's datagram (`qs_ran::cut_at`).
pub open spec fn cut_before(old: SpecServer, now: u64, new: SpecServer, c: ConnId, j: int, z: LdRun) -> bool {
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    cut_at(p.h3s.conn.ld, q.h3s.conn.ld, q.log, p.log.len(), clamped(now, p.h3s.conn.now), j, z)
}

/// `z` is such a history, the last packet at whichever entry.
pub open spec fn cut_history(old: SpecServer, now: u64, new: SpecServer, c: ConnId, z: LdRun) -> bool {
    exists|j: int| #[trigger] cut_before(old, now, new, c, j, z)
}

/// There is one.
pub open spec fn cut_there(old: SpecServer, now: u64, new: SpecServer, c: ConnId) -> bool {
    exists|z: LdRun| #[trigger] cut_history(old, now, new, c, z)
}

/// ... with every packet's frames done, as of a connection that TLS ended.
pub open spec fn uncut(old: SpecServer, now: u64, new: SpecServer, c: ConnId, z: LdRun) -> bool {
    cut_before(old, now, new, c, new.slots[c].q.log.len() as int, z)
}

/// A datagram of slot `c` ended its connection: recovery's history up to the packet that did. What that packet and those behind it
/// brought recovers nothing (RFC 9000 §10.2). Where every packet was done, it is the history after them all.
pub open spec fn cut_ld(old: SpecServer, now: u64, new: SpecServer, c: ConnId) -> LdRun {
    if exists|z: LdRun| #[trigger] uncut(old, now, new, c, z) {
        choose|z: LdRun| #[trigger] uncut(old, now, new, c, z)
    } else {
        choose|z: LdRun| #[trigger] cut_history(old, now, new, c, z)
    }
}

/// `z` is the history of slot `c` before the packet that a pump took as it ended the connection: what its own backlog step left, and then
/// the calls of TLS (RFC 9001 §5.7; `fed_one::fed_cut`).
pub open spec fn pump_history(old: SpecServer, now: u64, new: SpecServer, c: ConnId, z: LdRun) -> bool {
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    exists|k: int, f: int, m: LdRun, v: SpecQuicServer|
        last_got(p.log, q.log, k) && q.log[k]->Got_seen <= k && #[trigger] fed_cut(p, q, k, f, m, z, v, clamped(now, p.h3s.conn.now))
}

/// There is one: the pump took a packet.
pub open spec fn pump_there(old: SpecServer, now: u64, new: SpecServer, c: ConnId) -> bool {
    exists|z: LdRun| #[trigger] pump_history(old, now, new, c, z)
}

/// A pump of slot `c` took a packet and ended its connection: recovery's history before that packet.
pub open spec fn pump_ld(old: SpecServer, now: u64, new: SpecServer, c: ConnId) -> LdRun {
    choose|z: LdRun| #[trigger] pump_history(old, now, new, c, z)
}

/// The history that a unit which ended the connection by a packet weaves its life by: a pump's or a datagram's.
pub open spec fn weave_ld(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> LdRun {
    if u is Pump {
        pump_ld(old, u->Pump_now, new, c)
    } else {
        cut_ld(old, u->Datagram_now, new, c)
    }
}

/// A validation that the timer failed took the server somewhere else than to the path validated last, which it has no ID for
/// (`master::reverts_past`): the act that says where.
pub open spec fn strays(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    &&& u is Timer && on_road(old, new, c) && road(new, c) != road(old, c)
    &&& old.slots[c].q.h3s.conn.paths.paths.last_validated_spec() != Some(new.slots[c].q.h3s.conn.paths.paths.active_spec())
}

/// Not where the acts are there already: the last of them opened a packet that the connection follows, from that very address.
pub open spec fn strayed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>) -> Seq<Act> {
    if strays(old, u, new, c) && g.len() > 0 && !(crate::pathed::follows(g) && ev_peer(new.hist[g.last()->Opened_at]) == road(new, c)) {
        g.push(Act::Path { to: road(new, c) })
    } else {
        g
    }
}

/// The acts of the life that slot `c` leads, `b` before the unit, `xs` what it did in it but for recovery's. Of a transmit that ended the
/// connection, recovery's steps are acts as far as the connection was open (`end_ld`), and of a datagram or a pump that did, as far as
/// what stands in front of the packet it ended by (`cut_ld`, `pump_ld`). A connection that ended otherwise, or before the unit,
/// recovers nothing more (RFC 9000 §10.2). Where one that goes on did not follow the packets of its client, the act that says where it is
/// stands after them (`pathed`).
pub open spec fn whole_one(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, xs: Seq<Act>) -> Seq<Act> {
    let q = new.slots[c].q.h3s.conn;
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    if !(q.v_phase_spec() is Open) {
        if u matches Unit::Transmit { slot, now } && slot == c && ending_unit(old, new, c) {
            woven(end_ld(old, u->Transmit_now, new, c), new.slots[c].addrs, true, o, b, xs)
        } else if u is Datagram && ending_unit(old, new, c) && cut_there(old, u->Datagram_now, new, c) {
            woven(cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, false, o, b, xs)
        } else if u is Pump && ending_unit(old, new, c) && pump_there(old, u->Pump_now, new, c) {
            woven(pump_ld(old, u->Pump_now, new, c), new.slots[c].addrs, false, o, b, xs)
        } else {
            put_all(b, xs)
        }
    } else {
        let a = woven(q.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
        if on_road(old, new, c) {
            strayed(old, u, new, c, pathed(new.hist, a, b.len() as int, road(old, c), road(new, c)))
        } else {
            a
        }
    }
}

/// The acts of the lives after a unit that took the world from `w` to `w2`; of those before it, they were `fs`.
#[verifier::opaque]
pub open spec fn whole_next(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>) -> Seq<Seq<Act>> {
    Seq::new(
        w2.ls.len(),
        |j: int|
            {
                let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
                let xs = w2.ls[j].acts.skip(n);
                if led(w2, j) {
                    whole_one(old, u, new, leader(w2, j), b, xs)
                } else {
                    put_all(b, xs)
                }
            },
    )
}

/// The acts of each life of a run at view `k`.
pub open spec fn whole_of(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> Seq<Seq<Act>>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        whole_next(run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, led_of(run, units, k).0, whole_of(run, units, k - 1))
    }
}

/// The lives `ls` of a run, whole.
pub open spec fn whole(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>) -> Seq<Life> {
    Seq::new(ls.len(), |j: int| Life { acts: whole_of(run, units, units.len() as int)[j], ..ls[j] })
}

// =====================================================================================================================
// Stripped, they are the lives there were
// =====================================================================================================================

/// `a` begins with an act that is not recovery's, and `ys` are recovery's.
pub proof fn lemma_strip_add(a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
    ensures
        strip(join(a, ys)) == strip(a),
        starts(a) ==> starts(join(a, ys)),
        a.is_prefix_of(join(a, ys)),
    decreases ys.len(),
{
    assert(a + ys.take(0) =~= a);
    if a.len() > 0 {
        if ys.len() > 0 {
            let zs = ys.drop_last();
            assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) by {
                assert(zs[i] == ys[i]);
            }
            lemma_strip_add(a, zs);
            assert((a + ys).drop_last() =~= a + zs);
            assert((a + ys).last() == ys[ys.len() - 1]);
        } else {
            assert(a + ys =~= a);
        }
        assert((a + ys).take(a.len() as int) =~= a);
    }
}

proof fn lemma_strip_put(a: Seq<Act>, x: Act)
    ensures
        strip(put(a, x)) == strip(a) + strip(seq![x]),
        starts(a) ==> starts(put(a, x)),
        a.is_prefix_of(put(a, x)),
{
    let one = seq![x];
    assert(one.drop_last() =~= Seq::<Act>::empty() && one.last() == x);
    reveal_with_fuel(strip, 2);
    if is_rec(x) {
        assert(strip(a) + strip(one) =~= strip(a));
    } else {
        let b = put(a, x);
        assert(b.drop_last() =~= a);
        assert(blank(moved(a, x)) == blank(x));
        assert(strip(a) + strip(one) =~= strip(a).push(blank(x)));
    }
}

/// Each step's acts are recovery's.
pub proof fn lemma_steps_rec(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    ensures
        forall|x: int| 0 <= x < run_acts(r, addrs, i, j).len() ==> is_rec(#[trigger] run_acts(r, addrs, i, j)[x]) && !(run_acts(r, addrs, i, j)[x] is Path),
    decreases j - i,
{
    if !(j <= i || j <= 0 || j > r.steps.len()) {
        lemma_steps_rec(r, addrs, i, j - 1);
        lemma_step_rec(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs);
        let xs = run_acts(r, addrs, i, j - 1);
        let ys = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs);
        assert forall|x: int| 0 <= x < (xs + ys).len() implies is_rec(#[trigger] (xs + ys)[x]) && !((xs + ys)[x] is Path) by {
            if x < xs.len() {
                assert((xs + ys)[x] == xs[x]);
            } else {
                assert((xs + ys)[x] == ys[x - xs.len()]);
            }
        }
    }
}

pub proof fn lemma_step_rec(a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>)
    ensures
        forall|x: int| 0 <= x < step_acts(a, act, b, addrs).len() ==> is_rec(#[trigger] step_acts(a, act, b, addrs)[x]) && !(step_acts(a, act, b, addrs)[x] is Path),
{
    if let LdAct::Pump { mad, .. } = act {
        if a.v.backlog.len() > 0 {
            lemma_persist_rec(b.v, a.v.backlog[0], mad, addrs, a.v.backlog[0].records.len() as int);
        }
    }
}

proof fn lemma_persist_rec(v: SpecRecovery, b: SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|x: int| 0 <= x < persist_acts(v, b, mad, addrs, n).len() ==> is_rec(#[trigger] persist_acts(v, b, mad, addrs, n)[x])
            && !(persist_acts(v, b, mad, addrs, n)[x] is Path),
    decreases n,
{
    if n > 0 {
        lemma_persist_rec(v, b, mad, addrs, n - 1);
        let (xs, ys) = (persist_acts(v, b, mad, addrs, n - 1), persist_acts(v, b, mad, addrs, n));
        assert forall|x: int| 0 <= x < ys.len() implies is_rec(#[trigger] ys[x]) && !(ys[x] is Path) by {
            if x < xs.len() {
                assert(ys[x] == xs[x]);
            }
        }
    }
}

pub proof fn lemma_strip_cat(a: Seq<Act>, b: Seq<Act>)
    ensures
        strip(a + b) == strip(a) + strip(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(strip(a) + strip(b) =~= strip(a));
    } else {
        lemma_strip_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(strip(a + b) =~= strip(a) + strip(b));
    }
}

/// One act more of `xs`.
proof fn lemma_strip_next(xs: Seq<Act>, n: int)
    requires
        0 < n <= xs.len(),
    ensures
        strip(xs.take(n)) == strip(xs.take(n - 1)) + strip(seq![xs[n - 1]]),
{
    lemma_strip_cat(xs.take(n - 1), seq![xs[n - 1]]);
    assert(xs.take(n) =~= xs.take(n - 1) + seq![xs[n - 1]]);
}

/// What a life did before stays.
#[verifier::spinoff_prover]
pub proof fn lemma_weave_strip(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        strip(weave(r, addrs, tx, o, b, xs, n)) == strip(b) + strip(xs.take(n)),
        starts(b) ==> starts(weave(r, addrs, tx, o, b, xs, n)),
        b.is_prefix_of(weave(r, addrs, tx, o, b, xs, n)),
    decreases n,
{
    if n == 0 {
        let ys = run_acts(r, addrs, o, stop(r, tx, o, xs, 0));
        lemma_steps_rec(r, addrs, o, stop(r, tx, o, xs, 0));
        lemma_strip_add(b, ys);
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(strip(b) + strip(xs.take(0)) =~= strip(b));
    } else {
        let a = weave(r, addrs, tx, o, b, xs, n - 1);
        let (i, j) = (stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        let (ys, x) = (run_acts(r, addrs, i, j), xs[n - 1]);
        lemma_weave_strip(r, addrs, tx, o, b, xs, n - 1);
        lemma_steps_rec(r, addrs, i, j);
        lemma_strip_next(xs, n);
        lemma_strip_put(a, x);
        lemma_strip_add(put(a, x), ys);
        assert(strip(b) + strip(xs.take(n)) =~= strip(b) + strip(xs.take(n - 1)) + strip(seq![x]));
    }
}

pub(crate) proof fn lemma_put_all_strip(b: Seq<Act>, xs: Seq<Act>)
    ensures
        strip(put_all(b, xs)) == strip(b) + strip(xs),
        starts(b) ==> starts(put_all(b, xs)),
        b.is_prefix_of(put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(strip(b) + strip(xs) =~= strip(b));
        assert(b.take(b.len() as int) =~= b);
    } else {
        lemma_put_all_strip(b, xs.drop_last());
        lemma_strip_put(put_all(b, xs.drop_last()), xs.last());
        lemma_strip_next(xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs && xs.take(xs.len() - 1) =~= xs.drop_last());
        assert(strip(b) + strip(xs) =~= strip(b) + strip(xs.drop_last()) + strip(seq![xs.last()]));
    }
}

pub proof fn lemma_woven_strip(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    ensures
        strip(woven(r, addrs, tx, o, b, xs)) == strip(b) + strip(xs),
        starts(b) ==> starts(woven(r, addrs, tx, o, b, xs)),
        b.is_prefix_of(woven(r, addrs, tx, o, b, xs)),
{
    let n = xs.len() as int;
    let (i, j) = (stop(r, tx, o, xs, n), r.steps.len() as int);
    let a = weave(r, addrs, tx, o, b, xs, n);
    lemma_weave_strip(r, addrs, tx, o, b, xs, n);
    lemma_steps_rec(r, addrs, i, j);
    lemma_strip_add(a, run_acts(r, addrs, i, j));
    assert(xs.take(n) =~= xs);
    assert(join(a, run_acts(r, addrs, i, j)).take(b.len() as int) =~= a.take(b.len() as int));
}

/// The path act is none of the statement's account (`strip`), and comes after all the others.
pub proof fn lemma_strayed_strip(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>)
    ensures
        strip(strayed(old, u, new, c, g)) == strip(g),
        starts(g) ==> starts(strayed(old, u, new, c, g)),
        g.is_prefix_of(strayed(old, u, new, c, g)),
{
    if strays(old, u, new, c) && g.len() > 0 {
        let y = g.push(Act::Path { to: road(new, c) });
        assert(y.drop_last() =~= g);
        assert(y.take(g.len() as int) =~= g);
        assert(y[0] == g[0]);
    }
}

/// ... and it is judged, the history agreeing as before.
pub proof fn lemma_strayed_judged(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>)
    requires
        all_judged(h, g),
    ensures
        all_judged(h, strayed(old, u, new, c, g)),
        forall|r: LdRun, m: int| #[trigger] agrees(g, r, m) ==> agrees(strayed(old, u, new, c, g), r, m),
{
    if strays(old, u, new, c) && g.len() > 0 {
        let to = road(new, c);
        lemma_turned_last(g, g.len() as int, to);
        lemma_turned_judged(h, g, g.len() as int, to);
        lemma_turned_decided(h, g, g.len() as int, to);
        assert forall|r: LdRun, m: int| #[trigger] agrees(g, r, m) implies agrees(g.push(Act::Path { to }), r, m) by {
            lemma_agrees_as(g, turned(g, g.len() as int, to), r, m);
        }
    }
}

/// ... and it is no act that the tallies count.
pub proof fn lemma_strayed_tallied(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>, pto: bool)
    ensures
        tallied(strayed(old, u, new, c, g), pto) == tallied(g, pto),
        strayed(old, u, new, c, g).len() >= g.len(),
{
    if strays(old, u, new, c) && g.len() > 0 {
        lemma_turned_last(g, g.len() as int, road(new, c));
        lemma_turned_tallied(g, g.len() as int, road(new, c), pto);
    }
}

/// ... and it names nothing.
pub proof fn lemma_strayed_named(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>)
    requires
        all_named(h, g),
    ensures
        all_named(h, strayed(old, u, new, c, g)),
{
    if strays(old, u, new, c) && g.len() > 0 {
        let y = g.push(Act::Path { to: road(new, c) });
        reveal(all_named);
        assert forall|m: int| 0 <= m < y.len() implies named(h, y.take(m), #[trigger] y[m]) by {
            if m < g.len() {
                assert(y[m] == g[m]);
                assert(y.take(m) =~= g.take(m));
            }
        }
    }
}

pub proof fn lemma_one_strip(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, xs: Seq<Act>)
    ensures
        strip(whole_one(old, u, new, c, b, xs)) == strip(b) + strip(xs),
        starts(b) ==> starts(whole_one(old, u, new, c, b, xs)),
        b.is_prefix_of(whole_one(old, u, new, c, b, xs)),
{
    lemma_put_all_strip(b, xs);
    let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
    if u matches Unit::Transmit { slot, now } && slot == c && ending_unit(old, new, c) {
        lemma_woven_strip(end_ld(old, u->Transmit_now, new, c), new.slots[c].addrs, true, o, b, xs);
    }
    if u is Datagram && ending_unit(old, new, c) {
        lemma_woven_strip(cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, false, o, b, xs);
    }
    if u is Pump && ending_unit(old, new, c) {
        lemma_woven_strip(pump_ld(old, u->Pump_now, new, c), new.slots[c].addrs, false, o, b, xs);
    }
    let a = woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
    lemma_woven_strip(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
    if on_road(old, new, c) {
        lemma_pathed_strip(new.hist, a, b.len() as int, road(old, c), road(new, c));
        assert(a.take(b.len() as int) =~= b);
        lemma_strayed_strip(old, u, new, c, pathed(new.hist, a, b.len() as int, road(old, c), road(new, c)));
    }
}

/// Life `j` after a unit, from life `j` before it.
#[verifier::spinoff_prover]
proof fn lemma_next_strip(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int)
    requires
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        0 <= j < w2.ls.len(),
        fs.len() == w.ls.len(),
        j < w.ls.len() ==> strip(fs[j]) == strip(w.ls[j].acts) && starts(fs[j]) && (over(w.ls[j]) && w.ls[j].acts.len() > 0 ==> fs[j].len() > 0 && fs[j].last()
            is Gone),
    ensures
        ({
            let g = whole_next(old, u, new, w, w2, fs)[j];
            &&& strip(g) == strip(w2.ls[j].acts)
            &&& starts(g)
            &&& over(w2.ls[j]) && w2.ls[j].acts.len() > 0 ==> g.len() > 0 && g.last() is Gone
            &&& j < w.ls.len() ==> fs[j].is_prefix_of(g)
        }),
{
    hide(whole_one);
    reveal(whole_next);
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
    let xs = w2.ls[j].acts.skip(n);
    assert(w2.ls[j].acts =~= a + xs) by {
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
            assert(w2.ls[j].acts.take(n) =~= a);
        }
    }
    lemma_strip_cat(a, xs);
    if led(w2, j) {
        lemma_one_strip(old, u, new, leader(w2, j), b, xs);
        assert(!over(w2.ls[j])) by {
            let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
            assert(!over(w2.ls[w2.who[c]]));
        }
    } else {
        lemma_put_all_strip(b, xs);
        if xs.len() == 0 {
            assert(a + xs =~= a);
        }
    }
}

/// What the whole lives `fs` are to the lives `ls`.
#[verifier::opaque]
pub open spec fn wholes(ls: Seq<Life>, fs: Seq<Seq<Act>>) -> bool {
    &&& fs.len() == ls.len()
    &&& forall|j: int| 0 <= j < ls.len() ==> strip(#[trigger] fs[j]) == strip(ls[j].acts) && starts(fs[j]) && (over(ls[j]) && ls[j].acts.len() > 0
        ==> fs[j].len() > 0 && fs[j].last() is Gone)
}

/// Every life of `fs` goes on in `gs`.
pub open spec fn acts_grow(fs: Seq<Seq<Act>>, gs: Seq<Seq<Act>>) -> bool {
    fs.len() <= gs.len() && forall|j: int| 0 <= j < fs.len() ==> (#[trigger] fs[j]).is_prefix_of(gs[j])
}

/// One unit.
proof fn lemma_wholes_next(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, es: Seq<Seq<Act>>)
    requires
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        wholes(w.ls, es),
    ensures
        wholes(w2.ls, whole_next(old, u, new, w, w2, es)),
        acts_grow(es, whole_next(old, u, new, w, w2, es)),
{
    reveal(wholes);
    let fs = whole_next(old, u, new, w, w2, es);
    assert(fs.len() == w2.ls.len()) by {
        reveal(whole_next);
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies strip(#[trigger] fs[j]) == strip(w2.ls[j].acts) && starts(fs[j]) && (over(w2.ls[j])
        && w2.ls[j].acts.len() > 0 ==> fs[j].len() > 0 && fs[j].last() is Gone) && (j < w.ls.len() ==> es[j].is_prefix_of(fs[j])) by {
        lemma_next_strip(old, u, new, w, w2, es, j);
    }
    assert forall|j: int| 0 <= j < es.len() implies (#[trigger] es[j]).is_prefix_of(fs[j]) by {
        assert(strip(fs[j]) == strip(w2.ls[j].acts));
    }
}

proof fn lemma_acts_grow(a: Seq<Seq<Act>>, b: Seq<Seq<Act>>, c: Seq<Seq<Act>>)
    requires
        acts_grow(a, b),
        acts_grow(b, c),
    ensures
        acts_grow(a, c),
        acts_grow(a, a),
{
    assert forall|j: int| 0 <= j < a.len() implies (#[trigger] a[j]).is_prefix_of(c[j]) && a[j].is_prefix_of(a[j]) by {
        assert(b[j].is_prefix_of(c[j]));
        assert(c[j].take(a[j].len() as int) =~= b[j].take(a[j].len() as int));
        assert(a[j].take(a[j].len() as int) =~= a[j]);
    }
}

proof fn lemma_acts_grow_refl(a: Seq<Seq<Act>>)
    ensures
        acts_grow(a, a),
{
    assert forall|j: int| 0 <= j < a.len() implies (#[trigger] a[j]).is_prefix_of(a[j]) by {
        assert(a[j].take(a[j].len() as int) =~= a[j]);
    }
}

/// The whole lives at view `k`: they go on from those at `k0`.
#[verifier::spinoff_prover]
pub proof fn lemma_wholes_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k0 <= k <= units.len(),
    ensures
        wholes(led_of(run, units, k).0.ls, whole_of(run, units, k)),
        acts_grow(whole_of(run, units, k0), whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(wholes);
        lemma_acts_grow_refl(whole_of(run, units, k));
    } else {
        lemma_wholes_upto(h, cfg, run, units, if k0 < k { k0 } else { k - 1 }, k - 1);
        crate::wrote::lemma_led_step(h, cfg, run, units, k - 1);
        let es = whole_of(run, units, k - 1);
        lemma_wholes_next(run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, led_of(run, units, k).0, es);
        if k0 < k {
            lemma_acts_grow(whole_of(run, units, k0), es, whole_of(run, units, k));
        } else {
            lemma_acts_grow_refl(whole_of(run, units, k));
        }
    }
}

/// The whole lives of a run are the same in a longer one.
pub proof fn lemma_whole_prefix(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run0.is_prefix_of(run),
        units0.is_prefix_of(units),
        run0.len() == units0.len() + 1,
        0 <= k <= units0.len(),
    ensures
        whole_of(run, units, k) == whole_of(run0, units0, k),
    decreases k,
{
    if k > 0 {
        lemma_whole_prefix(run0, units0, run, units, k - 1);
        lemma_led_prefix(run0, units0, run, units, k - 1);
        lemma_led_prefix(run0, units0, run, units, k);
        assert(run[k - 1] == run0[k - 1] && run[k] == run0[k] && units[k - 1] == units0[k - 1]);
    }
}

/// The lives and the whole lives of a run are the same but for recovery's acts.
pub proof fn lemma_whole_same(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> #[trigger] plain_acts(ls[j].acts),
    ensures
        same_lives(ls, whole(run, units, ls)),
{
    hide(server_ok_run);
    let n = units.len() as int;
    lemma_wholes_upto(h, cfg, run, units, n, n);
    let fs = whole_of(run, units, n);
    let ms = whole(run, units, ls);
    assert(wholes(ls, fs)) by {
        reveal(lives_are);
    }
    reveal(wholes);
    reveal(same_lives);
    assert forall|j: int| 0 <= j < ls.len() implies same_life(#[trigger] ls[j], ms[j]) by {
        assert(strip(fs[j]) == strip(ls[j].acts));
        assert(plain_acts(ls[j].acts));
        lemma_gone_too(ls[j].acts, fs[j]);
        reveal(same_life);
    }
}

/// No act is recovery's, nor does one forget a path (`kept_paths`).
#[verifier::opaque]
pub open spec fn plain_acts(a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> !is_rec(#[trigger] a[i]) && !(a[i] is Dropped)
}

proof fn lemma_gone_too(a: Seq<Act>, b: Seq<Act>)
    requires
        plain_acts(a),
        strip(a) == strip(b),
    ensures
        starts(a),
        b.len() > 0 && b.last() is Gone ==> a.len() > 0 && a.last() is Gone,
{
    reveal(plain_acts);
    if b.len() > 0 && b.last() is Gone {
        assert(strip(b).last() is Gone);
        assert(strip(a).last() == blank(a.last()));
    }
}

} // verus!
