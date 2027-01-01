//! The order of the acts once a connection is no longer open, on whatever path (`act_ok::order_left`, row mm-rec-paths). After it has sent a
//! CONNECTION_CLOSE, its clock reads and datagrams find the reason of that close and nothing of an open connection comes (`master::shuts`); a
//! clock read finds that reason before the close is sent too, and once the client's close was taken nothing more is asked of it (`may_go_on`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::act_ok::is_turning;
use crate::blind_rest::alike;
use crate::critic::acts::may_go_on;
use crate::exact::*;
use crate::gone::peer_end;
use crate::gone_told::run_told;
use crate::outs::lives_told;
use crate::heard::is_rx;
use crate::lives::*;
use crate::master::*;
use crate::quits_told::{lemma_close_shuts, lemma_unit_still, still_act, up};
use crate::strip::*;
use crate::shut_ticks::idle_act;
use crate::theorem::*;
use crate::woven::*;
use quic::datagram::SpecOutPacket;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// At view `i` no open connection leads life `j`, and what it sent then or later, its act `q`, comes at or before its act `n`.
pub open spec fn shut_at(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int, i: int, q: int) -> bool {
    &&& 0 <= i <= units.len()
    &&& 0 <= j < led_of(run, units, i).0.ls.len()
    &&& !up(run, units, i, j)
    &&& whole_of(run, units, i)[j].len() <= q <= n < whole_of(run, units, units.len() as int)[j].len()
    &&& whole_of(run, units, units.len() as int)[j][q] is Sent
}

/// Act `n` of life `j` is, or follows, a datagram sent after its connection was open.
pub open spec fn shut_sent(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int) -> bool {
    exists|i: int, q: int| #[trigger] shut_at(run, units, j, n, i, q)
}

/// At view `k` slot `c` leads life `j`, and its act `n` comes after all it had done: the client's CONNECTION_CLOSE was taken, or
/// the connection is closing and has sent nothing yet, so the act is a clock read.
pub open spec fn told_at(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int, k: int, c: ConnId) -> bool {
    let v = run[k].slots[c].q.h3s.conn;
    &&& 0 <= k <= units.len()
    &&& led_of(run, units, k).0.who.contains_key(c)
    &&& led_of(run, units, k).0.who[c] == j
    &&& 0 <= j < led_of(run, units, k).0.ls.len()
    &&& run[k].slots.contains_key(c)
    &&& whole_of(run, units, k)[j].len() <= n < whole_of(run, units, units.len() as int)[j].len()
    &&& peer_end(v) || v.v_phase_spec() is Closing && v.v_closes() == 0 && !up(run, units, k, j) && whole_of(run, units, units.len() as int)[j][n] is Tick
}

/// Some view of the run says why act `n` of life `j` finds nothing left to do.
pub open spec fn told_why(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int) -> bool {
    exists|k: int, c: ConnId| #[trigger] told_at(run, units, j, n, k, c)
}

/// Since an act `m` that a view shows, the life took nothing in, sent nothing and recovery did nothing, up to act `n`: the first
/// packet of the datagram that closes the connection is such an `n`, after that datagram's clock read.
#[verifier::opaque]
pub open spec fn idle_since(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int) -> bool {
    let a = whole_of(run, units, units.len() as int)[j];
    exists|m: int| 0 <= m <= n < a.len() && #[trigger] crate::order_run::viewed(run, units, j, m) && is_turning(a[m]) && forall|v: int| m <= v < n ==> idle_act(#[trigger] a[v])
}

/// The last packet opened among `a` carries no ACK frame: it decided nothing (RFC 9002 A.7).
pub open spec fn ack_free(a: Seq<Act>) -> bool
    decreases a.len(),
{
    if a.len() == 0 {
        true
    } else {
        match a.last() {
            Act::Opened { p, .. } => forall|i: int| 0 <= i < p.frames.len() ==> !((#[trigger] p.frames[i]) is Ack),
            _ => ack_free(a.drop_last()),
        }
    }
}

/// So of act `n` of life `j`: the last packet opened before it decided nothing.
#[verifier::opaque]
pub open spec fn unacked_before(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int) -> bool {
    ack_free(whole_of(run, units, units.len() as int)[j].take(n))
}

/// Where the order of the acts is proved on every path (`act_ok::order_left`).
#[verifier::opaque]
pub open spec fn walked_at(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int) -> bool {
    crate::order_run::viewed(run, units, j, n) || shut_sent(run, units, j, n) || told_why(run, units, j, n) || idle_since(run, units, j, n) || unacked_before(run, units, j, n)
}

/// A packet with no ACK frame decides nothing, whatever stood before it.
proof fn lemma_no_ack_fate(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Pkt)
    requires
        o is Opened,
        forall|i: int| 0 <= i < o->Opened_p.frames.len() ==> !((#[trigger] o->Opened_p.frames[i]) is Ack),
        !is_acked(q, x.k, x.pn),
        !is_lost(q, x.k, x.pn),
    ensures
        fate(h, cfg, l, q, o, n, x) is None,
    decreases n,
{
    if 0 < n <= o->Opened_p.frames.len() {
        lemma_no_ack_fate(h, cfg, l, q, o, n - 1, x);
        let f = o->Opened_p.frames[n - 1];
        assert(!(f is Ack));
        assert(!names_pkt(f, o->Opened_p.kind, x));
        assert(!news(h, cfg, l, q, o, n - 1)) by {
            reveal_with_fuel(news, 1);
        }
    }
}

/// So of the fate that the acts give a packet that no act has acknowledged or lost.
proof fn lemma_ack_free_fate(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt)
    requires
        ack_free(a),
        !is_acked(a, x.k, x.pn),
        !is_lost(a, x.k, x.pn),
    ensures
        fated(h, cfg, l, a, x) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        assert(!is_acked(q, x.k, x.pn)) by {
            if is_acked(q, x.k, x.pn) {
                let v = choose|v: int| 0 <= v < q.len() && #[trigger] q[v] == (Act::Acked { k: x.k, pn: x.pn });
                assert(a[v] == q[v]);
            }
        }
        assert(!is_lost(q, x.k, x.pn)) by {
            if is_lost(q, x.k, x.pn) {
                let v = choose|v: int| 0 <= v < q.len() && (#[trigger] q[v] matches Act::Lost { k: k2, pn: n, .. } && k2 == x.k && n == x.pn);
                assert(a[v] == q[v]);
            }
        }
        match a.last() {
            Act::Opened { p, .. } => {
                lemma_no_ack_fate(h, cfg, l, q, a.last(), p.frames.len() as int, x);
            },
            _ => {
                lemma_ack_free_fate(h, cfg, l, q, x);
            },
        }
    }
}

/// So an act after a packet with no ACK frame may go on.
#[verifier::spinoff_prover]
pub proof fn lemma_unacked_go(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int)
    requires
        unacked_before(run, units, j, n),
        l.acts == whole_of(run, units, units.len() as int)[j],
    ensures
        may_go_on(h, cfg, l, l.acts.take(n)),
{
    reveal(unacked_before);
    lemma_ack_free_settled(h, cfg, l, l.acts.take(n));
    reveal(may_go_on);
}

/// So all that the last packet decided is done.
#[verifier::spinoff_prover]
pub proof fn lemma_ack_free_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        ack_free(a),
    ensures
        settled(h, cfg, l, a),
{
    hide(tls::server::spec_on_crypto);
    assert forall|i: int| 0 <= i < pkts(h, a).len() && #[trigger] pkts(h, a)[i].counts && outstanding(h, cfg, l, a, pkts(h, a)[i]) implies fated(h, cfg, l, a,
        pkts(h, a)[i]) is None by {
        lemma_ack_free_fate(h, cfg, l, a, pkts(h, a)[i]);
    }
}

/// From a view at which no open connection leads a life on, it takes nothing in and only closes.
#[verifier::spinoff_prover]
proof fn lemma_still_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, i: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= k <= units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        !up(run, units, i, j),
    ensures
        j < led_of(run, units, k).0.ls.len(),
        !up(run, units, k, j),
        whole_of(run, units, i)[j].len() <= whole_of(run, units, k)[j].len(),
        forall|v: int| whole_of(run, units, i)[j].len() <= v < whole_of(run, units, k)[j].len() ==> still_act(#[trigger] whole_of(run, units, k)[j][v]),
    decreases k - i,
{
    hide(server_ok_run);
    if i < k {
        lemma_still_on(h, cfg, run, units, j, i, k - 1);
        let xs = lemma_unit_still(h, cfg, run, units, k - 1, j);
        let (a, b) = (whole_of(run, units, k - 1)[j], whole_of(run, units, k)[j]);
        assert forall|v: int| whole_of(run, units, i)[j].len() <= v < b.len() implies still_act(#[trigger] b[v]) by {
            if v < a.len() {
                assert(b[v] == a[v]);
            } else {
                assert(b[v] == xs[v - a.len()]);
            }
        }
    }
}

/// Datagrams of closes and clock reads after them satisfy `shuts`, with the reason of the first.
#[verifier::spinoff_prover]
proof fn lemma_tail_shuts(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: int, n: int)
    requires
        closes_known(h, cfg, l),
        0 <= q <= n < l.acts.len(),
        l.acts[q] is Sent,
        forall|v: int| q <= v < l.acts.len() ==> still_act(#[trigger] l.acts[v]),
        is_turning(l.acts[n]),
    ensures
        shuts(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    assert(still_act(l.acts[q]) && still_act(l.acts[n]));
    assert forall|m: int| q <= m < l.acts.len() && (#[trigger] l.acts[m]) is Sent implies only_closes(l.acts[m]->Sent_ps) by {
        assert(still_act(l.acts[m]));
    }
    assert(quits(l.acts, n)) by {
        assert forall|m: int| n <= m < l.acts.len() implies still_act(#[trigger] l.acts[m]) by {}
    }
    let ps = l.acts[q]->Sent_ps;
    assert(dgram_closes(h, cfg, l, l.acts.take(q), ps));
    if l.acts[n] is Sent {
        assert(quits(l.acts, n));
        assert(dgram_closes(h, cfg, l, l.acts.take(n), l.acts[n]->Sent_ps));
        crate::quits_told::lemma_close_shuts(h, cfg, l, n);
    } else {
        let a = l.acts.take(n);
        assert(ps[0].frames[0] is ConnectionClose);
        assert(a.take(q) =~= l.acts.take(q));
        assert(!works_on(a, q)) by {
            if works_on(a, q) {
                let v = choose|v: int| q <= v < a.len() && #[trigger] live_act(a[v]);
                assert(a[v] == l.acts[v] && still_act(l.acts[v]));
            }
        }
        assert(shut_from(h, cfg, l, a, q));
        assert(!works_on(l.acts, n)) by {
            if works_on(l.acts, n) {
                let v = choose|v: int| n <= v < l.acts.len() && #[trigger] live_act(l.acts[v]);
                assert(still_act(l.acts[v]));
            }
        }
        reveal(shuts);
    }
}

/// So of every act that `shut_sent` says.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        closes_known(h, cfg, l),
        shut_sent(run, units, j, n),
        l.acts == whole_of(run, units, units.len() as int)[j],
        is_turning(l.acts[n]),
    ensures
        shuts(h, cfg, l, l.acts.take(n), l.acts[n]),
{
    hide(server_ok_run);
    let (i, q) = choose|i: int, q: int| #[trigger] shut_at(run, units, j, n, i, q);
    assert(shut_at(run, units, j, n, i, q));
    lemma_still_on(h, cfg, run, units, j, i, units.len() as int);
    assert forall|v: int| q <= v < l.acts.len() implies still_act(#[trigger] l.acts[v]) by {}
    lemma_tail_shuts(h, cfg, l, q, n);
}

/// What was settled stays so over idle acts.
#[verifier::spinoff_prover]
pub proof fn lemma_idle_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, n: int)
    requires
        0 <= m <= n <= l.acts.len(),
        settled(h, cfg, l, l.acts.take(m)),
        forall|v: int| m <= v < n ==> idle_act(#[trigger] l.acts[v]),
    ensures
        settled(h, cfg, l, l.acts.take(n)),
    decreases n - m,
{
    hide(settled);
    if m < n {
        lemma_idle_on(h, cfg, l, m, n - 1);
        assert(idle_act(l.acts[n - 1]));
        crate::shut_ticks::lemma_settled_push(h, cfg, l, l.acts.take(n - 1), l.acts[n - 1]);
        assert(l.acts.take(n - 1).push(l.acts[n - 1]) =~= l.acts.take(n));
    }
}

/// So of every act that `idle_since` says, given that before each turning act that a view shows all is done (`paths_join`).
#[verifier::spinoff_prover]
pub proof fn lemma_idle_why(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int)
    requires
        l.acts == whole_of(run, units, units.len() as int)[j],
        idle_since(run, units, j, n),
        forall|m: int| 0 <= m < l.acts.len() && #[trigger] crate::order_run::viewed(run, units, j, m) && is_turning(l.acts[m]) ==> settled(h, cfg, l, l.acts.take(m)),
    ensures
        settled(h, cfg, l, l.acts.take(n)),
{
    hide(settled);
    hide(crate::order_run::viewed);
    reveal(idle_since);
    let m = choose|m: int| 0 <= m <= n < l.acts.len() && #[trigger] crate::order_run::viewed(run, units, j, m) && is_turning(l.acts[m]) && forall|v: int|
        m <= v < n ==> idle_act(#[trigger] l.acts[v]);
    lemma_idle_on(h, cfg, l, m, n);
}

// =====================================================================================================================
// A connection that took the client's close, or closes and has sent nothing yet
// =====================================================================================================================

proof fn lemma_last_stays(f: Seq<Fr>, g: Seq<Fr>)
    requires
        last_close(f) is Some,
    ensures
        last_close(f + g) is Some,
    decreases g.len(),
{
    if g.len() == 0 {
        assert(f + g =~= f);
    } else {
        lemma_last_stays(f, g.drop_last());
        assert((f + g).drop_last() =~= f + g.drop_last());
        assert((f + g).last() == g.last());
    }
}

/// A close once heard stays heard.
proof fn lemma_heard_stays(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        last_close(frames_in(h, a)) is Some,
    ensures
        last_close(frames_in(h, b)) is Some,
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert(a.is_prefix_of(d));
        lemma_heard_stays(h, a, d);
        match b.last() {
            Act::Opened { at, p, .. } => {
                lemma_last_stays(frames_in(h, d), frs(p.kind, p.pn, time_of(h, b), ev_peer(h[at]), p.frames));
            },
            _ => {
                assert(frames_in(h, b) =~= frames_in(h, d));
            },
        }
    }
}

/// The client's close that the connection took is in the acts of the view.
#[verifier::spinoff_prover]
proof fn lemma_view_heard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        peer_end(run[k].slots[c].q.h3s.conn),
    ensures
        last_close(frames_in(h, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts)) is Some,
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let w = led_of(run, units, k).0;
    let (l, q) = (w.ls[w.who[c]], run[k].slots[c].q);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    crate::gone_told::lemma_logs_as(h, run[k], l, q);
    crate::gone_told::lemma_peer_told(h, l.acts, q.h3s.conn);
}

/// The view's acts, in the final life `m` with loss recovery's among them, are the life's first.
#[verifier::spinoff_prover]
proof fn lemma_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: Life, j: int, k: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        0 <= j < ls.len(),
        m == whole(run, units, ls)[j],
        same_life(ls[j], m),
    ensures
        alike(ls[j], m, led_of(run, units, k).0.ls[j].acts, whole_of(run, units, k)[j]),
        led_of(run, units, k).0.ls[j].acts.is_prefix_of(ls[j].acts),
        whole_of(run, units, k)[j].is_prefix_of(m.acts),
        m.acts == whole_of(run, units, units.len() as int)[j],
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let n = units.len() as int;
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k, j);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_wholes_upto(h, cfg, run, units, k, n);
    reveal(wholes);
    let (a, b) = (led_of(run, units, k).0.ls[j].acts, whole_of(run, units, k)[j]);
    assert(m == (Life { acts: m.acts, ..ls[j] }) && starts(ls[j].acts) && starts(m.acts)) by {
        reveal(same_life);
    }
    assert(starts(a) && starts(b)) by {
        assert(a.len() > 0 ==> ls[j].acts.take(a.len() as int)[0] == ls[j].acts[0]);
        assert(b.len() > 0 ==> m.acts.take(b.len() as int)[0] == m.acts[0]);
    }
}

/// A clock read after acts `b` that had a reason once `v` of them were done, and did nothing since that an open connection does.
#[verifier::spinoff_prover]
proof fn lemma_reason_shuts(h: Seq<Ev>, cfg: SpecConfig, m: Life, b: Seq<Act>, v: int, n: int, s: PacketKind, app: bool, y: u64)
    requires
        b.is_prefix_of(m.acts),
        0 <= v <= b.len() <= n < m.acts.len(),
        !works_on(b, v),
        close_known(h, cfg, m, b.take(v), s, app, y),
        forall|i: int| b.len() <= i < m.acts.len() ==> still_act(#[trigger] m.acts[i]),
        m.acts[n] is Tick,
    ensures
        shuts(h, cfg, m, m.acts.take(n), m.acts[n]),
{
    hide(close_known);
    let a = m.acts.take(n);
    assert(a.take(v) =~= b.take(v)) by {
        assert forall|i: int| 0 <= i < v implies a.take(v)[i] == b.take(v)[i] by {
            assert(b[i] == m.acts[i]);
        }
    }
    assert(!works_on(a, v)) by {
        if works_on(a, v) {
            let i = choose|i: int| v <= i < a.len() && #[trigger] live_act(a[i]);
            if i < b.len() {
                assert(a[i] == b[i]);
                assert(live_act(b[i]));
            } else {
                assert(a[i] == m.acts[i] && still_act(m.acts[i]));
            }
        }
    }
    assert(shut_from(h, cfg, m, a, v));
    assert(!works_on(m.acts, n)) by {
        if works_on(m.acts, n) {
            let i = choose|i: int| n <= i < m.acts.len() && #[trigger] live_act(m.acts[i]);
            assert(still_act(m.acts[i]));
        }
    }
    assert(quits(m.acts, n)) by {
        assert forall|i: int| n <= i < m.acts.len() implies still_act(#[trigger] m.acts[i]) by {}
    }
    reveal(shuts);
}

/// A clock read of a life whose connection is closing and has sent nothing yet finds the reason.
#[verifier::spinoff_prover]
proof fn lemma_told_closing(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: Life, j: int, n: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        m == whole(run, units, ls)[j],
        same_life(ls[j], m),
        life_timed(h, ls[j]) && life_timed(h, m),
        told_at(run, units, j, n, k, c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[k].slots[c].q.h3s.conn.v_closes() == 0,
        !up(run, units, k, j),
        m.acts[n] is Tick,
    ensures
        shuts(h, cfg, m, m.acts.take(n), m.acts[n]),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let N = units.len() as int;
    let (a0, b) = (led_of(run, units, k).0.ls[j].acts, whole_of(run, units, k)[j]);
    lemma_there(h, cfg, run, units, ls, m, j, k);
    crate::shut_ticks::lemma_closing_reason(h, cfg, run, units, ls, k, c);
    assert(a0.take(a0.len() as int) =~= a0);
    assert(!works_on(a0, a0.len() as int));
    let v = crate::moved_over::lemma_reason_carried(h, cfg, ls[j], m, a0, b, a0.len() as int);
    let (s, app, y) = choose|s: PacketKind, app: bool, y: u64| #[trigger] close_known(h, cfg, m, b.take(v), s, app, y);
    lemma_still_on(h, cfg, run, units, j, k, N);
    assert forall|i: int| b.len() <= i < m.acts.len() implies still_act(#[trigger] m.acts[i]) by {}
    lemma_reason_shuts(h, cfg, m, b, v, n, s, app, y);
}

/// So each act that `told_why` says.
#[verifier::spinoff_prover]
pub proof fn lemma_told_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: Life, j: int, n: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= j < ls.len(),
        m == whole(run, units, ls)[j],
        same_life(ls[j], m),
        life_timed(h, ls[j]) && life_timed(h, m),
        told_why(run, units, j, n),
    ensures
        may_go_on(h, cfg, m, m.acts.take(n)) || shuts(h, cfg, m, m.acts.take(n), m.acts[n]),
{
    let (k, c) = choose|k: int, c: ConnId| #[trigger] told_at(run, units, j, n, k, c);
    assert(told_at(run, units, j, n, k, c));
    let v = run[k].slots[c].q.h3s.conn;
    if peer_end(v) {
        let (a0, b) = (led_of(run, units, k).0.ls[j].acts, whole_of(run, units, k)[j]);
        lemma_there(h, cfg, run, units, ls, m, j, k);
        lemma_view_heard(h, cfg, run, units, ls, k, c);
        assert(frames_in(h, b) == frames_in(h, a0)) by {
            crate::strip::lemma_blind(h, a0);
            crate::strip::lemma_blind(h, b);
        }
        let a = m.acts.take(n);
        assert(b.is_prefix_of(a)) by {
            assert forall|i: int| 0 <= i < b.len() implies b[i] == a[i] by {
                assert(b[i] == m.acts[i]);
            }
        }
        lemma_heard_stays(h, b, a);
        reveal(may_go_on);
    } else {
        lemma_told_closing(h, cfg, run, units, ls, m, j, n, k, c);
    }
}

} // verus!
