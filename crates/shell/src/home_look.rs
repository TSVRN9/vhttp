//! `master::lost_together`'s second arm (RFC 9002 B.8: one look for losses, whatever the controller did between the two `Lost` acts). On the
//! server's own acts it asks no more than the first: two such losses have only losses between (`looked`), so `home_judged`'s pairs
//! (`one_run`) are all that `persistent_judged` judges (`lemma_judged_looked`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::{agrees, all_judged, all_there, decided, flew, judged};
use crate::doomed::{doom, doom_at, doomed, named, parted, unfated};
#[cfg(verus_keep_ghost)]
use crate::home_ack::{apart_all, flew_as, lemma_flown_pkt, lemma_pkt_flown, stands};
use crate::recs::{flights, recorded, tied};
use quic::api_spec::ld_sent::elic;
use crate::home_judged::{judged_in_run, one_run, seen_in_run};
use crate::ruling::picks_in;
use crate::strip::is_rec;
use crate::woven::{lost_acts, persist_acts, pump_acts, run_acts, step_acts};
use crate::master::*;
use crate::theorem::*;
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{controller_takes, loss_delay_spec};
use quic::api_spec::conn_api::{SpecPathRtt, SpecRecBatch, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::detects;
use quic::api_spec::ld_run::{ld_ok, rfc_lost, sents, LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{lost_step, ready};
use crate::home::{homebody, sync};
use crate::ruling::over;
#[cfg(verus_keep_ghost)]
use crate::h3_told::is_said;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::same_packet;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_flying_sent, sent_in};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// Acts `m` and `n` of `a` lost packets of one space by one look for losses: the second arm, of the two acts alone.
pub open spec fn one_look(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, n: int, x: Pkt, y: Pkt) -> bool {
    &&& still_between(a, m, n)
    &&& loser(h, cfg, l, a, m, x) == loser(h, cfg, l, a, n, y)
    &&& loser(h, cfg, l, a, m, x) is None ==> due_lost(h, cfg, l, a, m, x) && due_lost(h, cfg, l, a, n, y)
}

/// Act `m` of `a` declares packet `x` lost.
pub open spec fn loses(a: Seq<Act>, m: int, x: Pkt) -> bool {
    0 <= m < a.len() && (a[m] matches Act::Lost { k, pn, .. } && k == x.k && pn == x.pn)
}

/// Every act from `m` to `n` is a loss.
pub open spec fn losses_between(a: Seq<Act>, m: int, n: int) -> bool {
    forall|i: int| m <= i <= n || n <= i <= m ==> (#[trigger] a[i]) is Lost
}

/// Two packets sent in one space that one look lost have only losses between.
#[verifier::opaque]
pub open spec fn looked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|m: int, n: int, i: int, j: int| #![trigger one_look(h, cfg, l, a, m, n, pkts(h, a)[i], pkts(h, a)[j])] 0 <= i < pkts(h, a).len() && 0 <= j < pkts(h, a).len()
        && one_look(h, cfg, l, a, m, n, pkts(h, a)[i], pkts(h, a)[j]) && loses(a, m, pkts(h, a)[i]) && loses(a, n, pkts(h, a)[j]) && pkts(h, a)[i].k == pkts(h, a)[j].k
        ==> losses_between(a, m, n)
}

/// ... and is read off them alone.
proof fn lemma_one_look_back(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, ys: Seq<Act>, m: int, n: int, x: Pkt, y: Pkt)
    requires
        0 <= m < b.len(),
        0 <= n < b.len(),
        one_look(h, cfg, l, b + ys, m, n, x, y),
    ensures
        one_look(h, cfg, l, b, m, n, x, y),
{
    let a = b + ys;
    assert(a.take(m) =~= b.take(m));
    assert(a.take(n) =~= b.take(n));
    assert(still_between(b, m, n)) by {
        assert forall|i: int| m <= i <= n || n <= i <= m implies !((#[trigger] b[i]) is Tick || b[i] is Opened || b[i] is Sent) by {
            assert(a[i] == b[i]);
        }
    }
}

/// What a look reads of the first `b` acts stays in a longer list.
proof fn lemma_one_look_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, ys: Seq<Act>, m: int, n: int, x: Pkt, y: Pkt)
    requires
        0 <= m < b.len(),
        0 <= n < b.len(),
        one_look(h, cfg, l, b, m, n, x, y),
    ensures
        one_look(h, cfg, l, b + ys, m, n, x, y),
{
    let a = b + ys;
    assert(a.take(m) =~= b.take(m));
    assert(a.take(n) =~= b.take(n));
    assert(still_between(a, m, n)) by {
        assert forall|i: int| m <= i <= n || n <= i <= m implies !((#[trigger] a[i]) is Tick || a[i] is Opened || a[i] is Sent) by {
            assert(a[i] == b[i]);
        }
    }
}

/// So a beginning of a looked list is looked.
pub proof fn lemma_looked_take(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        looked(h, cfg, l, a),
        0 <= t <= a.len(),
    ensures
        looked(h, cfg, l, a.take(t)),
{
    reveal(looked);
    let b = a.take(t);
    assert(b + a.skip(t) =~= a);
    crate::judged_run::lemma_pkts_cat(h, b, a.skip(t));
    assert forall|m: int, n: int, i: int, j: int| #![trigger one_look(h, cfg, l, b, m, n, pkts(h, b)[i], pkts(h, b)[j])] 0 <= i < pkts(h, b).len() && 0 <= j < pkts(h, b).len()
        && one_look(h, cfg, l, b, m, n, pkts(h, b)[i], pkts(h, b)[j]) && loses(b, m, pkts(h, b)[i]) && loses(b, n, pkts(h, b)[j]) && pkts(h, b)[i].k == pkts(h, b)[j].k
        implies losses_between(b, m, n) by {
        let (x, y) = (pkts(h, a)[i], pkts(h, a)[j]);
        assert(pkts(h, b)[i] == x && pkts(h, b)[j] == y);
        lemma_one_look_on(h, cfg, l, b, a.skip(t), m, n, x, y);
        assert(a[m] == b[m] && a[n] == b[n]);
        assert(loses(a, m, x) && loses(a, n, y));
        assert(losses_between(a, m, n));
        assert forall|e: int| m <= e <= n || n <= e <= m implies (#[trigger] b[e]) is Lost by {
            assert(b[e] == a[e]);
        }
    }
}

/// A list stays looked with more acts: none of them a loss, or all of them, and then none of them of one look with a loss before.
pub proof fn lemma_looked_block(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        looked(h, cfg, l, a),
        (forall|e: int| 0 <= e < b.len() ==> (#[trigger] b[e]) is Lost) || (forall|e: int| 0 <= e < b.len() ==> !((#[trigger] b[e]) is Lost)),
        // no loss before names a packet that `b` sends
        forall|m: int, j: int| 0 <= j < pkts(h, a + b).len() && #[trigger] loses(a, m, pkts(h, a + b)[j]) ==> j < pkts(h, a).len(),
        forall|m: int, n: int, i: int, j: int| #![trigger one_look(h, cfg, l, a + b, m, n, pkts(h, a + b)[i], pkts(h, a + b)[j])]
            0 <= i < pkts(h, a + b).len() && 0 <= j < pkts(h, a + b).len() && loses(a + b, m, pkts(h, a + b)[i]) && loses(a + b, n, pkts(h, a + b)[j])
                && pkts(h, a + b)[i].k == pkts(h, a + b)[j].k && (m < a.len()) != (n < a.len()) ==> !one_look(h, cfg, l, a + b, m, n, pkts(h, a + b)[i], pkts(h, a + b)[j]),
    ensures
        looked(h, cfg, l, a + b),
{
    reveal(looked);
    let c = a + b;
    crate::judged_run::lemma_pkts_cat(h, a, b);
    assert forall|m: int, n: int, i: int, j: int| #![trigger one_look(h, cfg, l, c, m, n, pkts(h, c)[i], pkts(h, c)[j])] 0 <= i < pkts(h, c).len() && 0 <= j < pkts(h, c).len()
        && one_look(h, cfg, l, c, m, n, pkts(h, c)[i], pkts(h, c)[j]) && loses(c, m, pkts(h, c)[i]) && loses(c, n, pkts(h, c)[j]) && pkts(h, c)[i].k == pkts(h, c)[j].k
        implies losses_between(c, m, n) by {
        let (x, y) = (pkts(h, c)[i], pkts(h, c)[j]);
        if m < a.len() && n < a.len() {
            assert(c[m] == a[m] && c[n] == a[n]);
            assert(loses(a, m, x) && loses(a, n, y));
            assert(i < pkts(h, a).len() && j < pkts(h, a).len());
            assert(pkts(h, a)[i] == x && pkts(h, a)[j] == y);
            assert(c.take(m) =~= a.take(m));
            assert(c.take(n) =~= a.take(n));
            assert(still_between(a, m, n)) by {
                assert forall|e: int| m <= e <= n || n <= e <= m implies !((#[trigger] a[e]) is Tick || a[e] is Opened || a[e] is Sent) by {
                    assert(c[e] == a[e]);
                }
            }
            assert(one_look(h, cfg, l, a, m, n, pkts(h, a)[i], pkts(h, a)[j]));
            assert(losses_between(a, m, n));
            assert forall|e: int| m <= e <= n || n <= e <= m implies (#[trigger] c[e]) is Lost by {
                assert(c[e] == a[e]);
            }
        } else {
            assert(m >= a.len() && n >= a.len());
            assert(c[m] == b[m - a.len()]);
            assert forall|e: int| m <= e <= n || n <= e <= m implies (#[trigger] c[e]) is Lost by {
                assert(c[e] == b[e - a.len()]);
            }
        }
    }
}

/// Packet `x`, by the acts `a`, is due to be declared lost now (`due_lost` at their end).
pub open spec fn due_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt) -> bool {
    due_lost(h, cfg, l, a, a.len() as int, x)
}

/// Since the last clock read, packet or datagram sent, a look for losses declared a due packet of space `k` lost.
pub open spec fn spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    exists|m: int, x: Pkt| #![trigger loses(a, m, x)] loses(a, m, x) && x.k == k && pkts(h, a).contains(x) && still_between(a, m, a.len() - 1)
        && loser(h, cfg, l, a, m, x) is None && due_lost(h, cfg, l, a, m, x)
}

/// A space that was looked at in this way has no packet left in flight that is due and not acknowledged: what a loss pass leaves (RFC 9002 §6.1,
/// A.10).
pub open spec fn swept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| #![trigger pkts(h, a)[i]] 0 <= i < pkts(h, a).len() && spent(h, cfg, l, a, pkts(h, a)[i].k) && due_now(h, cfg, l, a, pkts(h, a)[i])
        && pkts(h, a)[i].counts && !is_acked(a, pkts(h, a)[i].k, pkts(h, a)[i].pn) ==> is_lost(a, pkts(h, a)[i].k, pkts(h, a)[i].pn)
}

/// A list that ends with a clock read, a packet or a datagram sent is swept: no look before it counts.
pub proof fn lemma_swept_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        a.last() is Tick || a.last() is Opened || a.last() is Sent,
    ensures
        swept(h, cfg, l, a),
{
    assert forall|i: int| 0 <= i < pkts(h, a).len() implies !spent(h, cfg, l, a, (#[trigger] pkts(h, a)[i]).k) by {
        if spent(h, cfg, l, a, pkts(h, a)[i].k) {
            let (m, x) = choose|m: int, x: Pkt| #![trigger loses(a, m, x)] loses(a, m, x) && x.k == pkts(h, a)[i].k && pkts(h, a).contains(x) && still_between(a, m, a.len() - 1)
                && loser(h, cfg, l, a, m, x) is None && due_lost(h, cfg, l, a, m, x);
            let e = a.len() - 1;
            assert(m <= e <= a.len() - 1);
            assert(a[e] == a.last());
        }
    }
}

/// What the controller's steps and a probe timeout add keeps it, where the path stays: they lose no packet and read neither a frame nor
/// the clock. (A path whose check has just failed is left at the next act, and the round-trip time is then another path's.)
pub proof fn lemma_swept_calm(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        swept(h, cfg, l, a),
        y is Counted || y is Persist || y is Pto,
        current_path(h, cfg, l, a.push(y)) == current_path(h, cfg, l, a),
    ensures
        swept(h, cfg, l, a.push(y)),
{
    let c = a.push(y);
    assert(c =~= a + seq![y]);
    assert(c.drop_last() =~= a);
    crate::judged_run::lemma_pkts_cat(h, a, seq![y]);
    assert(c.take(a.len() as int) =~= a);
    assert(pkts(h, c) =~= pkts(h, a)) by {
        reveal_with_fuel(pkts, 2);
    }
    assert(frames_in(h, c) == frames_in(h, a) && time_of(h, c) == time_of(h, a)) by {
        reveal_with_fuel(frames_in, 2);
        reveal_with_fuel(time_of, 2);
    }
    let to = current_path(h, cfg, l, a);
    assert(loss_delay_spec(rtt(h, cfg, l, c, to)) == loss_delay_spec(rtt(h, cfg, l, a, to))) by {
        reveal_with_fuel(rtt, 2);
    }
    assert forall|i: int| 0 <= i < pkts(h, c).len() && spent(h, cfg, l, c, (#[trigger] pkts(h, c)[i]).k) && due_now(h, cfg, l, c, pkts(h, c)[i])
        && pkts(h, c)[i].counts && !is_acked(c, pkts(h, c)[i].k, pkts(h, c)[i].pn) implies is_lost(c, pkts(h, c)[i].k, pkts(h, c)[i].pn) by {
        let z = pkts(h, a)[i];
        let (m, x) = choose|m: int, x: Pkt| #![trigger loses(c, m, x)] loses(c, m, x) && x.k == z.k && pkts(h, c).contains(x) && still_between(c, m, c.len() - 1)
            && loser(h, cfg, l, c, m, x) is None && due_lost(h, cfg, l, c, m, x);
        assert(m < a.len()) by {
            assert(c[a.len() as int] == y);
        }
        assert(c[m] == a[m]);
        assert(c.take(m) =~= a.take(m));
        assert(loses(a, m, x));
        assert(still_between(a, m, a.len() - 1)) by {
            assert forall|e: int| m <= e <= a.len() - 1 || a.len() - 1 <= e <= m implies !((#[trigger] a[e]) is Tick || a[e] is Opened || a[e] is Sent) by {
                assert(c[e] == a[e]);
            }
        }
        assert(spent(h, cfg, l, a, z.k));
        assert(c.take(c.len() as int) =~= c);
        assert(a.take(a.len() as int) =~= a);
        assert(due_now(h, cfg, l, a, z));
        if is_acked(a, z.k, z.pn) {
            let v = choose|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Acked { k: k2, pn: n2, .. } && k2 == z.k && n2 == z.pn);
            assert(c[v] == a[v]);
        }
        assert(is_lost(a, z.k, z.pn));
        let w = choose|w: int| 0 <= w < a.len() && ((#[trigger] a[w]) matches Act::Lost { k, pn, .. } && k == z.k && pn == z.pn);
        assert(c[w] == a[w]);
    }
}

/// What a loss pass leaves, said of the acts: where they say what recovery has (`home_ack::stands`), its largest acknowledged and delay
/// are theirs, and no packet in flight of space `k` is past a threshold, every packet of `k` that left in flight and is due was
/// acknowledged or declared lost.
pub proof fn lemma_pass_sweeps(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr, k: PacketKind)
    requires
        stands(h, a, r, i, m, p, x),
        r.at(i).v.space_gen[sp(k)] == 0,
        r.at(i).la[sp(k)] == top_named(frames_in(h, a), k),
        r.at(i).la[sp(k)] is Some ==> forall|y: int| 0 <= y < r.at(i).fl[sp(k)].len() ==> !rfc_lost(
            #[trigger] r.at(i).fl[sp(k)][y],
            r.at(i).la[sp(k)]->0,
            time_of(h, a),
            loss_delay_spec(rtt(h, cfg, l, a, current_path(h, cfg, l, a))),
        ),
    ensures
        forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == k && pkts(h, a)[j].counts && due_now(h, cfg, l, a, pkts(h, a)[j])
            ==> decided(a, k, pkts(h, a)[j].pn),
{
    assert forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == k && pkts(h, a)[j].counts && due_now(h, cfg, l, a, pkts(h, a)[j])
        implies decided(a, k, pkts(h, a)[j].pn) by {
        let z = pkts(h, a)[j];
        let n = lemma_pkt_flown(h, a, j);
        assert(a.take(a.len() as int) =~= a);
        assert(ld_ok(r) && 0 <= i <= r.steps.len() && agrees(a, r, i) && apart_all(pkts(h, a)) && sents(r.steps.take(i)) == sents(r.steps)
            && tied(sents(r.steps), flights(h, a), m)) by {
            reveal(stands);
        }
        assert(n < sents(r.steps).len() && recorded(sents(r.steps)[n], flights(h, a)[n], m)) by {
            reveal(tied);
        }
        assert(sent_in(r, i, k, z.pn)) by {
            assert(sents(r.steps.take(i))[n].0 == k && sents(r.steps.take(i))[n].1.pn == z.pn);
        }
        assert(all_there(a, r, i)) by {
            reveal(agrees);
        }
        if !decided(a, k, z.pn) {
            let fl = r.at(i).fl[sp(k)];
            assert(holds(fl, z.pn));
            let y = choose|y: int| 0 <= y < fl.len() && (#[trigger] fl[y]).pn == z.pn;
            let v = lemma_flying_sent(r, i, k, z.pn);
            assert(same_packet(sents(r.steps)[v].1, fl[y]));
            assert(v < flights(h, a).len() && recorded(sents(r.steps)[v], flights(h, a)[v], m) && elic(flights(h, a)[v].p)) by {
                reveal(tied);
            }
            let j2 = lemma_flown_pkt(h, a, v);
            assert(pkts(h, a)[j2].k == k && pkts(h, a)[j2].pn == z.pn);
            assert(j2 == j) by {
                if j2 < j {
                    assert(!(pkts(h, a)[j2].k == pkts(h, a)[j].k && pkts(h, a)[j2].pn == pkts(h, a)[j].pn));
                } else if j < j2 {
                    assert(!(pkts(h, a)[j].k == pkts(h, a)[j2].k && pkts(h, a)[j].pn == pkts(h, a)[j2].pn));
                }
            }
            assert(fl[y].time == z.time);
        }
    }
}

/// The same of the step of a loss pass in recovery's history: where the acts say what recovery has after it (`stands`, `sync`), at the
/// time and on the path of the pass, what it left of its space is not due.
#[verifier::spinoff_prover]
pub proof fn lemma_lost_step_sweeps(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr, k: PacketKind,
    now: u64, n: int, mad: u64)
    requires
        0 <= i < r.steps.len(),
        r.steps[i].act == (LdAct::Lost { k, now, q: 0, n, mad }),
        stands(h, a, r, i + 1, m, 0, x),
        sync(h, cfg, l, a, r.at(i + 1), 0, x),
        current_path(h, cfg, l, a) == x,
        time_of(h, a) == now,
        r.at(i + 1).v.space_gen[sp(k)] == 0,
    ensures
        forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == k && pkts(h, a)[j].counts && due_now(h, cfg, l, a, pkts(h, a)[j])
            ==> decided(a, k, pkts(h, a)[j].pn),
{
    hide(ready);
    let (s, t) = (r.at(i), r.at(i + 1));
    assert(ld_ok(r)) by {
        reveal(stands);
    }
    assert(t == r.steps[i].to);
    assert(lost_step(s, t, k, now, 0, n, mad)) by {
        reveal(ld_ok);
        assert(r.steps[i].act == r.steps[i].act);
    }
    let delay = loss_delay_spec(s.v.rtt[0]);
    assert(t.v.rtt == s.v.rtt) by {
        reveal(quic::api_spec::ld_run::detected);
    }
    assert(t.la[sp(k)] == top_named(frames_in(h, a), k)) by {
        reveal(sync);
    }
    quic::api_spec::ld_after::lemma_three(r, i);
    assert forall|y: int| 0 <= y < t.fl[sp(k)].len() && t.la[sp(k)] is Some implies !rfc_lost(#[trigger] t.fl[sp(k)][y], t.la[sp(k)]->0, time_of(h, a),
        loss_delay_spec(rtt(h, cfg, l, a, current_path(h, cfg, l, a)))) by {
        reveal(sync);
        assert(t.fl[sp(k)] =~= s.fl[sp(k)].skip(n));
        assert(t.fl[sp(k)][y] == s.fl[sp(k)][y + n]);
    }
    lemma_pass_sweeps(h, cfg, l, a, r, i + 1, m, 0, x, k);
}

/// Losses added change none of what a look reads.
pub proof fn lemma_losses_mute(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, b: Seq<Act>, to: Addr)
    requires
        forall|e: int| 0 <= e < b.len() ==> (#[trigger] b[e]) is Lost,
    ensures
        frames_in(h, c + b) == frames_in(h, c),
        time_of(h, c + b) == time_of(h, c),
        pkts(h, c + b) == pkts(h, c),
        rtt(h, cfg, l, c + b, to) == rtt(h, cfg, l, c, to),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(c + b =~= c);
    } else {
        let d = b.drop_last();
        assert forall|e: int| 0 <= e < d.len() implies (#[trigger] d[e]) is Lost by {
            assert(d[e] == b[e]);
        }
        lemma_losses_mute(h, cfg, l, c, d, to);
        let z = c + b;
        assert(z.drop_last() =~= c + d);
        assert(z.last() == b[b.len() - 1]);
        assert(frames_in(h, z) =~= frames_in(h, c + d)) by {
            reveal_with_fuel(frames_in, 2);
        }
        assert(time_of(h, z) == time_of(h, c + d)) by {
            reveal_with_fuel(time_of, 2);
        }
        assert(pkts(h, z) =~= pkts(h, c + d)) by {
            reveal_with_fuel(pkts, 2);
        }
        assert(rtt(h, cfg, l, z, to) == rtt(h, cfg, l, c + d, to)) by {
            reveal_with_fuel(rtt, 2);
        }
    }
}

/// What the last packet opened decided of nothing that no act says, no frame declared lost.
pub proof fn lemma_over_unframed(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, y: Pkt)
    requires
        fated(h, cfg, l, c, y) != Some(true),
    ensures
        latest_opened(c) matches Some(i) ==> 0 <= i < c.len() && c[i] is Opened && fate(h, cfg, l, c.take(i), c[i], c[i]->Opened_p.frames.len() as int, y) != Some(true),
    decreases c.len(),
{
    if c.len() > 0 {
        let d = c.drop_last();
        if c.last() is Opened {
            assert(c.take(c.len() - 1) =~= d);
        } else {
            lemma_over_unframed(h, cfg, l, d, y);
            if latest_opened(d) is Some {
                let i = latest_opened(d)->0;
                assert(c.take(i) =~= d.take(i) && c[i] == d[i]);
            }
        }
    }
}

/// ... so a loss with losses alone since is of no frame.
pub proof fn lemma_block_unframed(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, b: Seq<Act>, v: int, y: Pkt)
    requires
        fated(h, cfg, l, c, y) != Some(true),
        forall|e: int| 0 <= e < b.len() ==> (#[trigger] b[e]) is Lost,
        c.len() <= v <= c.len() + b.len(),
    ensures
        loser(h, cfg, l, c + b, v, y) is None,
    decreases v,
{
    let t = (c + b).take(v);
    if v == c.len() {
        assert(t =~= c);
        lemma_over_unframed(h, cfg, l, c, y);
    } else {
        lemma_block_unframed(h, cfg, l, c, b, v - 1, y);
        assert(t.drop_last() =~= (c + b).take(v - 1));
        assert(t.last() == b[v - 1 - c.len()]);
        assert(latest_opened(t) == latest_opened(t.drop_last()));
        if latest_opened(t) is Some {
            let w = (c + b).take(v - 1);
            lemma_opened_below(w);
            let i = latest_opened(t)->0;
            assert(t.take(i) =~= w.take(i) && t[i] == w[i]);
        }
    }
}

proof fn lemma_opened_below(a: Seq<Act>)
    ensures
        latest_opened(a) matches Some(i) ==> 0 <= i < a.len(),
    decreases a.len(),
{
    if a.len() > 0 && !(a.last() is Opened) {
        lemma_opened_below(a.drop_last());
    }
}

/// A looked and swept list of a client at home stays looked with the losses of one more look: of packets that left in flight and of which
/// nothing was decided.
pub proof fn lemma_looked_losses(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        looked(h, cfg, l, c),
        swept(h, cfg, l, c),
        over(h, cfg, l, c),
        apart_all(pkts(h, c)),
        homebody(h, c + b, x),
        c.len() > 0,
        c[0] is Opened || c[0] is Refused,
        forall|e: int| 0 <= e < b.len() ==> (#[trigger] b[e]) is Lost && exists|q: int| 0 <= q < pkts(h, c).len() && (#[trigger] pkts(h, c)[q]).k == b[e]->Lost_k
            && pkts(h, c)[q].pn == b[e]->Lost_pn && pkts(h, c)[q].counts && !decided(c, b[e]->Lost_k, b[e]->Lost_pn),
    ensures
        looked(h, cfg, l, c + b),
{
    let z = c + b;
    lemma_losses_mute(h, cfg, l, c, b, x);
    crate::home::lemma_home_take(h, c, z, x);
    crate::home::lemma_home_path(h, cfg, l, c, x);
    assert forall|n: int, j: int| c.len() <= n < c.len() + b.len() && 0 <= j < pkts(h, z).len() && #[trigger] loses(z, n, pkts(h, z)[j]) implies {
        let y = pkts(h, z)[j];
        &&& loser(h, cfg, l, z, n, y) is None
        &&& !is_lost(c, y.k, y.pn)
        &&& !is_acked(c, y.k, y.pn)
        &&& y.counts
        &&& due_lost(h, cfg, l, z, n, y) ==> due_now(h, cfg, l, c, y)
        &&& pkts(h, c).contains(y)
    } by {
        let y = pkts(h, z)[j];
        let e = n - c.len();
        assert(z[n] == b[e]);
        assert(b[e] is Lost);
        let q = choose|q: int| 0 <= q < pkts(h, c).len() && (#[trigger] pkts(h, c)[q]).k == b[e]->Lost_k && pkts(h, c)[q].pn == b[e]->Lost_pn
            && pkts(h, c)[q].counts && !decided(c, b[e]->Lost_k, b[e]->Lost_pn);
        assert(q == j) by {
            if q < j {
                assert(!(pkts(h, c)[q].k == pkts(h, c)[j].k && pkts(h, c)[q].pn == pkts(h, c)[j].pn));
            } else if j < q {
                assert(!(pkts(h, c)[j].k == pkts(h, c)[q].k && pkts(h, c)[j].pn == pkts(h, c)[q].pn));
            }
        }
        assert(fated(h, cfg, l, c, y) is None) by {
            reveal(over);
        }
        lemma_block_unframed(h, cfg, l, c, b, n, y);
        let t = z.take(n);
        let d = b.take(e);
        assert(t =~= c + d);
        assert forall|f: int| 0 <= f < d.len() implies (#[trigger] d[f]) is Lost by {
            assert(d[f] == b[f]);
        }
        lemma_losses_mute(h, cfg, l, c, d, x);
        crate::home::lemma_home_take(h, t, z, x);
        assert(t[0] == c[0]);
        crate::home::lemma_home_path(h, cfg, l, t, x);
        assert(c.take(c.len() as int) =~= c);
    }
    lemma_looked_look(h, cfg, l, c, b);
}

/// The losses of a pass of space `k` keep the list swept, if the pass left no packet of `k` due.
pub proof fn lemma_swept_look(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        swept(h, cfg, l, c),
        forall|e: int| 0 <= e < b.len() ==> (#[trigger] b[e]) is Lost && b[e]->Lost_k == k,
        pkts(h, c + b) == pkts(h, c),
        frames_in(h, c + b) == frames_in(h, c),
        time_of(h, c + b) == time_of(h, c),
        current_path(h, cfg, l, c + b) == current_path(h, cfg, l, c),
        rtt(h, cfg, l, c + b, current_path(h, cfg, l, c)) == rtt(h, cfg, l, c, current_path(h, cfg, l, c)),
        forall|j: int| 0 <= j < pkts(h, c + b).len() && (#[trigger] pkts(h, c + b)[j]).k == k && pkts(h, c + b)[j].counts && due_now(h, cfg, l, c + b, pkts(h, c + b)[j])
            ==> decided(c + b, k, pkts(h, c + b)[j].pn),
    ensures
        swept(h, cfg, l, c + b),
{
    let z = c + b;
    assert forall|i: int| 0 <= i < pkts(h, z).len() && spent(h, cfg, l, z, (#[trigger] pkts(h, z)[i]).k) && due_now(h, cfg, l, z, pkts(h, z)[i])
        && pkts(h, z)[i].counts && !is_acked(z, pkts(h, z)[i].k, pkts(h, z)[i].pn) implies is_lost(z, pkts(h, z)[i].k, pkts(h, z)[i].pn) by {
        let y = pkts(h, z)[i];
        if y.k != k {
            let (m, u) = choose|m: int, u: Pkt| #![trigger loses(z, m, u)] loses(z, m, u) && u.k == y.k && pkts(h, z).contains(u) && still_between(z, m, z.len() - 1)
                && loser(h, cfg, l, z, m, u) is None && due_lost(h, cfg, l, z, m, u);
            assert(m < c.len()) by {
                if m >= c.len() {
                    assert(z[m] == b[m - c.len()]);
                }
            }
            assert(z[m] == c[m]);
            assert(z.take(m) =~= c.take(m));
            assert(loses(c, m, u));
            assert(still_between(c, m, c.len() - 1)) by {
                assert forall|e: int| m <= e <= c.len() - 1 || c.len() - 1 <= e <= m implies !((#[trigger] c[e]) is Tick || c[e] is Opened || c[e] is Sent) by {
                    assert(z[e] == c[e]);
                }
            }
            assert(spent(h, cfg, l, c, y.k));
            assert(z.take(z.len() as int) =~= z);
            assert(c.take(c.len() as int) =~= c);
            assert(due_now(h, cfg, l, c, y));
            if is_acked(c, y.k, y.pn) {
                let v = choose|v: int| 0 <= v < c.len() && ((#[trigger] c[v]) matches Act::Acked { k: k2, pn: n2, .. } && k2 == y.k && n2 == y.pn);
                assert(z[v] == c[v]);
            }
            assert(is_lost(c, y.k, y.pn));
            let v = choose|v: int| 0 <= v < c.len() && ((#[trigger] c[v]) matches Act::Lost { k: k2, pn: n2, .. } && k2 == y.k && n2 == y.pn);
            assert(z[v] == c[v]);
        }
    }
}

/// An act that loses and sends no packet, and reads no frame and no clock.
pub open spec fn inert(y: Act) -> bool {
    !(y is Lost || y is Sent || y is Opened || y is Tick || y is Dropped)
}

/// Such acts keep a list of a client at home looked and swept: HTTP/3's reads and answers, the controller's, TLS's.
pub proof fn lemma_looked_inert(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        looked(h, cfg, l, c),
        swept(h, cfg, l, c),
        forall|e: int| 0 <= e < b.len() ==> inert(#[trigger] b[e]),
        homebody(h, c + b, x),
        c.len() > 0,
        c[0] is Opened || c[0] is Refused,
    ensures
        looked(h, cfg, l, c + b),
        swept(h, cfg, l, c + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(c + b =~= c);
    } else {
        let d = b.drop_last();
        let y = b.last();
        let a = c + d;
        let z = c + b;
        assert(z =~= a.push(y));
        assert forall|e: int| 0 <= e < d.len() implies inert(#[trigger] d[e]) by {
            assert(d[e] == b[e]);
        }
        crate::home::lemma_home_take(h, a, z, x);
        lemma_looked_inert(h, cfg, l, c, d, x);
        assert(inert(y));
        assert(a[0] == c[0] && z[0] == c[0]);
        crate::home::lemma_home_path(h, cfg, l, a, x);
        crate::home::lemma_home_path(h, cfg, l, z, x);
        assert(z.drop_last() =~= a && z.last() == y);
        assert(pkts(h, z) =~= pkts(h, a)) by {
            reveal_with_fuel(pkts, 2);
        }
        assert(frames_in(h, z) =~= frames_in(h, a)) by {
            reveal_with_fuel(frames_in, 2);
        }
        assert(time_of(h, z) == time_of(h, a)) by {
            reveal_with_fuel(time_of, 2);
        }
        // (persistent congestion moves the least round trip alone)
        assert(loss_delay_spec(rtt(h, cfg, l, z, x)) == loss_delay_spec(rtt(h, cfg, l, a, x))) by {
            reveal_with_fuel(rtt, 2);
        }
        let s = seq![y];
        assert(a + s =~= z);
        assert forall|f: int, g: int| 0 <= g < pkts(h, a + s).len() && #[trigger] loses(a, f, pkts(h, a + s)[g]) implies g < pkts(h, a).len() by {}
        assert forall|e: int| 0 <= e < s.len() implies !((#[trigger] s[e]) is Lost) by {}
        lemma_looked_block(h, cfg, l, a, s);
        assert forall|i: int| 0 <= i < pkts(h, z).len() && spent(h, cfg, l, z, (#[trigger] pkts(h, z)[i]).k) && due_now(h, cfg, l, z, pkts(h, z)[i])
            && pkts(h, z)[i].counts && !is_acked(z, pkts(h, z)[i].k, pkts(h, z)[i].pn) implies is_lost(z, pkts(h, z)[i].k, pkts(h, z)[i].pn) by {
            let p = pkts(h, z)[i];
            let (m, u) = choose|m: int, u: Pkt| #![trigger loses(z, m, u)] loses(z, m, u) && u.k == p.k && pkts(h, z).contains(u) && still_between(z, m, z.len() - 1)
                && loser(h, cfg, l, z, m, u) is None && due_lost(h, cfg, l, z, m, u);
            assert(m < a.len()) by {
                assert(z[a.len() as int] == y);
            }
            assert(z[m] == a[m]);
            assert(z.take(m) =~= a.take(m));
            assert(loses(a, m, u));
            assert(still_between(a, m, a.len() - 1)) by {
                assert forall|e: int| m <= e <= a.len() - 1 || a.len() - 1 <= e <= m implies !((#[trigger] a[e]) is Tick || a[e] is Opened || a[e] is Sent) by {
                    assert(z[e] == a[e]);
                }
            }
            assert(spent(h, cfg, l, a, p.k));
            assert(z.take(z.len() as int) =~= z);
            assert(a.take(a.len() as int) =~= a);
            assert(due_now(h, cfg, l, a, p));
            if is_acked(a, p.k, p.pn) {
                let v = choose|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Acked { k: k2, pn: n2, .. } && k2 == p.k && n2 == p.pn);
                assert(z[v] == a[v]);
            }
            assert(is_lost(a, p.k, p.pn));
            let v = choose|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Lost { k: k2, pn: n2, .. } && k2 == p.k && n2 == p.pn);
            assert(z[v] == a[v]);
        }
    }
}

/// Acts that lose and send nothing keep a list looked.
pub proof fn lemma_looked_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        looked(h, cfg, l, a),
        forall|e: int| 0 <= e < b.len() ==> !((#[trigger] b[e]) is Lost) && !(b[e] is Sent),
    ensures
        looked(h, cfg, l, a + b),
{
    assert forall|e: int| 0 <= e < b.len() implies !((#[trigger] b[e]) is Sent) by {}
    lemma_no_pkts(h, a, b);
    assert forall|e: int| 0 <= e < b.len() implies !((#[trigger] b[e]) is Lost) by {}
    assert forall|m: int, j: int| 0 <= j < pkts(h, a + b).len() && #[trigger] loses(a, m, pkts(h, a + b)[j]) implies j < pkts(h, a).len() by {}
    assert forall|m: int, n: int, i: int, j: int| #![trigger one_look(h, cfg, l, a + b, m, n, pkts(h, a + b)[i], pkts(h, a + b)[j])]
        0 <= i < pkts(h, a + b).len() && 0 <= j < pkts(h, a + b).len() && loses(a + b, m, pkts(h, a + b)[i]) && loses(a + b, n, pkts(h, a + b)[j])
            && pkts(h, a + b)[i].k == pkts(h, a + b)[j].k && (m < a.len()) != (n < a.len()) implies !one_look(h, cfg, l, a + b, m, n, pkts(h, a + b)[i], pkts(h, a + b)[j]) by {
        if m >= a.len() {
            assert((a + b)[m] == b[m - a.len()]);
        }
        if n >= a.len() {
            assert((a + b)[n] == b[n - a.len()]);
        }
    }
    lemma_looked_block(h, cfg, l, a, b);
}

/// What the acts say was lost had left.
proof fn lemma_lost_left(h: Seq<Ev>, a: Seq<Act>, m: int) -> (i: int)
    requires
        all_judged(h, a),
        0 <= m < a.len(),
        a[m] is Lost,
    ensures
        0 <= i < pkts(h, a).len(),
        pkts(h, a)[i].k == a[m]->Lost_k,
        pkts(h, a)[i].pn == a[m]->Lost_pn,
{
    assert(judged(h, a.take(m), a[m])) by {
        reveal(all_judged);
    }
    let b = a.take(m);
    let k = a[m]->Lost_k;
    let pn = a[m]->Lost_pn;
    assert(flew(h, b, k, pn));
    let f = choose|f: int| 0 <= f < flights(h, b).len() && (#[trigger] flights(h, b)[f]).p.kind == k && flights(h, b)[f].p.pn == pn && elic(flights(h, b)[f].p);
    let i = lemma_flown_pkt(h, b, f);
    crate::act_ok::lemma_pkts_prefix(h, a, m);
    assert(pkts(h, a)[i] == pkts(h, b)[i]);
    i
}

/// An act that is no loss after a list whose losses are of packets that left before them keeps it looked, a send among them.
pub proof fn lemma_looked_send(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, y: Act, f: int)
    requires
        looked(h, cfg, l, c),
        !(y is Lost),
        0 <= f <= c.len(),
        all_judged(h, c.take(f)),
        forall|m: int| 0 <= m < c.len() && (#[trigger] c.push(y)[m]) is Lost ==> m < f,
        apart_all(pkts(h, c.push(y))),
    ensures
        looked(h, cfg, l, c.push(y)),
{
    let z = c.push(y);
    let a = c.take(f);
    assert(z.take(c.len() as int) =~= c);
    assert(z.take(f) =~= a);
    crate::act_ok::lemma_pkts_prefix(h, z, c.len() as int);
    crate::act_ok::lemma_pkts_prefix(h, z, f);
    crate::act_ok::lemma_pkts_prefix(h, c, f);
    assert forall|m: int, j: int| 0 <= j < pkts(h, z).len() && #[trigger] loses(z, m, pkts(h, z)[j]) implies m < c.len() && j < pkts(h, c).len() by {
        if m == c.len() {
            assert(z[m] == y);
        }
        assert(z[m] == c[m] && a[m] == c[m]);
        let i = lemma_lost_left(h, a, m);
        assert(pkts(h, z)[i] == pkts(h, a)[i]);
        if i != j {
            assert(pkts(h, z)[i].k == pkts(h, z)[j].k && pkts(h, z)[i].pn == pkts(h, z)[j].pn);
        }
    }
    reveal(looked);
    assert forall|m: int, n: int, i: int, j: int| #![trigger one_look(h, cfg, l, z, m, n, pkts(h, z)[i], pkts(h, z)[j])] 0 <= i < pkts(h, z).len() && 0 <= j < pkts(h, z).len()
        && one_look(h, cfg, l, z, m, n, pkts(h, z)[i], pkts(h, z)[j]) && loses(z, m, pkts(h, z)[i]) && loses(z, n, pkts(h, z)[j]) && pkts(h, z)[i].k == pkts(h, z)[j].k
        implies losses_between(z, m, n) by {
        let (p, q) = (pkts(h, z)[i], pkts(h, z)[j]);
        assert(m < c.len() && i < pkts(h, c).len());
        assert(n < c.len() && j < pkts(h, c).len());
        assert(pkts(h, c)[i] == p && pkts(h, c)[j] == q);
        assert(z[m] == c[m] && z[n] == c[n]);
        assert(c + seq![y] =~= z);
        lemma_one_look_back(h, cfg, l, c, seq![y], m, n, p, q);
        assert(one_look(h, cfg, l, c, m, n, pkts(h, c)[i], pkts(h, c)[j]));
        assert(losses_between(c, m, n));
        assert forall|e: int| m <= e <= n || n <= e <= m implies (#[trigger] z[e]) is Lost by {
            assert(z[e] == c[e]);
        }
    }
}

/// `looked` and `swept`: what a run carries of a life's acts.
#[verifier::opaque]
pub open spec fn tidy(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    looked(h, cfg, l, a) && swept(h, cfg, l, a)
}

/// `b`'s tidiness goes on to `g`, a list of a client at `x` whose packets are apart.
#[verifier::opaque]
pub open spec fn tidy_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, g: Seq<Act>, x: Addr) -> bool {
    tidy(h, cfg, l, b) && all_judged(h, b) && homebody(h, g, x) && apart_all(pkts(h, g)) ==> tidy(h, cfg, l, g)
}

/// The steps of `r` from the `o`th on give no packet up.
#[verifier::opaque]
pub open spec fn loses_none(r: LdRun, o: int) -> bool {
    forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Lost) && !(r.steps[v].act is Evicted)
}

/// A list with no packet sent is both.
pub proof fn lemma_tidy_bare(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        pkts(h, a).len() == 0,
    ensures
        tidy(h, cfg, l, a),
{
    assert(looked(h, cfg, l, a)) by {
        reveal(looked);
    }
    reveal(tidy);
}

/// One act that is no loss keeps a list of a client at home so.
#[verifier::spinoff_prover]
proof fn lemma_tidy_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, y: Act, f: int, x: Addr)
    requires
        tidy(h, cfg, l, c),
        !(y is Lost),
        0 <= f <= c.len(),
        all_judged(h, c.take(f)),
        forall|m: int| 0 <= m < c.len() && (#[trigger] c.push(y)[m]) is Lost ==> m < f,
        homebody(h, c.push(y), x),
        c.push(y)[0] is Opened || c.push(y)[0] is Refused,
        apart_all(pkts(h, c.push(y))),
    ensures
        tidy(h, cfg, l, c.push(y)),
{
    let z = c.push(y);
    reveal(tidy);
    assert(crate::home::home_act(h, z[c.len() as int], x)) by {
        reveal(homebody);
    }
    if y is Tick || y is Opened || y is Sent {
        assert(z.last() == y);
        lemma_swept_ended(h, cfg, l, z);
        lemma_looked_send(h, cfg, l, c, y, f);
    } else if c.len() == 0 {
        assert(z.drop_last() =~= c);
        assert(c =~= Seq::<Act>::empty());
        assert(pkts(h, z).len() == 0) by {
            reveal_with_fuel(pkts, 2);
        }
        lemma_tidy_bare(h, cfg, l, z);
    } else {
        let s = seq![y];
        assert(c + s =~= z);
        assert(z[0] == c[0]);
        assert(inert(s[0]));
        lemma_looked_inert(h, cfg, l, c, s, x);
    }
}

/// Acts that lose nothing keep a list of a client at home so, whatever they send or hear.
pub proof fn lemma_tidy_unlost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        tidy(h, cfg, l, a),
        all_judged(h, a),
        forall|e: int| 0 <= e < b.len() ==> !((#[trigger] b[e]) is Lost),
        homebody(h, a + b, x),
        (a + b).len() > 0 ==> (a + b)[0] is Opened || (a + b)[0] is Refused,
        apart_all(pkts(h, a + b)),
    ensures
        tidy(h, cfg, l, a + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        return;
    }
    let d = b.drop_last();
    let y = b.last();
    let c = a + d;
    let z = a + b;
    assert(z =~= c.push(y));
    assert(z.take(c.len() as int) =~= c);
    assert(c.take(a.len() as int) =~= a);
    crate::home::lemma_home_take(h, c, z, x);
    crate::act_ok::lemma_pkts_prefix(h, z, c.len() as int);
    assert(apart_all(pkts(h, c))) by {
        assert forall|i: int, j: int| 0 <= i < j < pkts(h, c).len() implies !((#[trigger] pkts(h, c)[i]).k == (#[trigger] pkts(h, c)[j]).k && pkts(h, c)[i].pn == pkts(h, c)[j].pn) by {
            assert(pkts(h, z)[i] == pkts(h, c)[i] && pkts(h, z)[j] == pkts(h, c)[j]);
        }
    }
    assert forall|e: int| 0 <= e < d.len() implies !((#[trigger] d[e]) is Lost) by {
        assert(d[e] == b[e]);
    }
    if c.len() > 0 {
        assert(c[0] == z[0]);
    }
    lemma_tidy_unlost(h, cfg, l, a, d, x);
    assert(y == b[b.len() - 1]);
    assert forall|m: int| 0 <= m < c.len() && (#[trigger] c.push(y)[m]) is Lost implies m < a.len() by {
        if m >= a.len() {
            assert(c[m] == d[m - a.len()]);
            assert(c[m] == b[m - a.len()]);
        }
    }
    lemma_tidy_push(h, cfg, l, c, y, a.len() as int, x);
}

/// A looked and swept list stays looked with the losses of another look, each of a packet that was not lost and that no frame declared so.
pub proof fn lemma_looked_look(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        looked(h, cfg, l, a),
        swept(h, cfg, l, a),
        forall|e: int| 0 <= e < b.len() ==> (#[trigger] b[e]) is Lost,
        // no loss before names a packet that `b` sends
        forall|m: int, j: int| 0 <= j < pkts(h, a + b).len() && #[trigger] loses(a, m, pkts(h, a + b)[j]) ==> j < pkts(h, a).len(),
        // and what `b` declares lost by no frame was outstanding, and due only if it was before them
        forall|n: int, j: int| a.len() <= n < a.len() + b.len() && 0 <= j < pkts(h, a + b).len() && #[trigger] loses(a + b, n, pkts(h, a + b)[j]) ==> {
            let y = pkts(h, a + b)[j];
            &&& loser(h, cfg, l, a + b, n, y) is None
            &&& !is_lost(a, y.k, y.pn)
            &&& !is_acked(a, y.k, y.pn)
            &&& y.counts
            &&& due_lost(h, cfg, l, a + b, n, y) ==> due_now(h, cfg, l, a, y)
            &&& pkts(h, a).contains(y)
        },
    ensures
        looked(h, cfg, l, a + b),
{
    let c = a + b;
    assert forall|m: int, n: int, i: int, j: int| #![trigger one_look(h, cfg, l, c, m, n, pkts(h, c)[i], pkts(h, c)[j])]
        0 <= i < pkts(h, c).len() && 0 <= j < pkts(h, c).len() && loses(c, m, pkts(h, c)[i]) && loses(c, n, pkts(h, c)[j])
            && pkts(h, c)[i].k == pkts(h, c)[j].k && (m < a.len()) != (n < a.len()) implies !one_look(h, cfg, l, c, m, n, pkts(h, c)[i], pkts(h, c)[j]) by {
        if one_look(h, cfg, l, c, m, n, pkts(h, c)[i], pkts(h, c)[j]) {
            // the earlier one is `a`'s
            let (p, q, u, v) = if m < a.len() {
                (m, n, i, j)
            } else {
                (n, m, j, i)
            };
            let (x, y) = (pkts(h, c)[u], pkts(h, c)[v]);
            crate::judged_run::lemma_pkts_cat(h, a, b);
            assert(c[p] == a[p]);
            assert(loses(a, p, x));
            assert(pkts(h, a)[u] == x);
            assert(still_between(c, p, q));
            assert(loser(h, cfg, l, c, q, y) is None);
            assert(loser(h, cfg, l, c, p, x) is None);
            assert(due_lost(h, cfg, l, c, p, x) && due_lost(h, cfg, l, c, q, y));
            assert(c.take(p) =~= a.take(p));
            assert(loser(h, cfg, l, a, p, x) is None);
            assert(due_lost(h, cfg, l, a, p, x));
            assert(still_between(a, p, a.len() - 1)) by {
                assert forall|e: int| p <= e <= a.len() - 1 || a.len() - 1 <= e <= p implies !((#[trigger] a[e]) is Tick || a[e] is Opened || a[e] is Sent) by {
                    assert(c[e] == a[e]);
                    assert(p <= e <= q);
                }
            }
            assert(pkts(h, a).contains(x));
            assert(spent(h, cfg, l, a, y.k));
            let w = choose|w: int| 0 <= w < pkts(h, a).len() && pkts(h, a)[w] == y;
            assert(due_now(h, cfg, l, a, y));
            assert(is_lost(a, pkts(h, a)[w].k, pkts(h, a)[w].pn));
            assert(false);
        }
    }
    lemma_looked_block(h, cfg, l, a, b);
}

/// On such acts, two packets of one space lost together are lost with only losses between.
pub proof fn lemma_together_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, j: int)
    requires
        looked(h, cfg, l, a),
        0 <= i < pkts(h, a).len(),
        0 <= j < pkts(h, a).len(),
        pkts(h, a)[i].k == pkts(h, a)[j].k,
        lost_together(h, cfg, l, a, pkts(h, a)[i], pkts(h, a)[j]),
    ensures
        one_run(a, pkts(h, a)[i], pkts(h, a)[j]),
{
    reveal(looked);
    reveal(one_run);
    let (x, y) = (pkts(h, a)[i], pkts(h, a)[j]);
    let (m, n) = choose|m: int, n: int| 0 <= m < a.len() && 0 <= n < a.len() && (#[trigger] a[m] matches Act::Lost { k, pn, .. } && k == x.k && pn == x.pn) && (
    #[trigger] a[n] matches Act::Lost { k, pn, .. } && k == y.k && pn == y.pn) && {
        ||| forall|i: int| m <= i <= n || n <= i <= m ==> (#[trigger] a[i]) is Lost
        ||| still_between(a, m, n) && loser(h, cfg, l, a, m, x) == loser(h, cfg, l, a, n, y) && (loser(h, cfg, l, a, m, x) is None ==> due_lost(
            h,
            cfg,
            l,
            a,
            m,
            x,
        ) && due_lost(h, cfg, l, a, n, y))
    };
    if !losses_between(a, m, n) {
        assert(one_look(h, cfg, l, a, m, n, x, y));
        assert(loses(a, m, x) && loses(a, n, y));
    }
    assert(losses_between(a, m, n));
}

/// So each pair that `persistent_judged` judges is one that `home_judged` proves.
pub proof fn lemma_judged_looked(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, to: Addr, i: int, j: int)
    requires
        looked(h, cfg, l, b),
        persistent_judged(h, cfg, l, b, to, i, j),
    ensures
        judged_in_run(h, cfg, l, b, to, i, j),
{
    lemma_together_run(h, cfg, l, b, i, j);
}

pub proof fn lemma_seen_looked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int)
    requires
        looked(h, cfg, l, a),
        persistent_seen(h, cfg, l, a, to, i, j),
    ensures
        seen_in_run(h, cfg, l, a, to, i, j),
{
    let n = choose|n: int| 0 < n <= a.len() && #[trigger] persistent_judged(h, cfg, l, a.take(n), to, i, j);
    lemma_looked_take(h, cfg, l, a, n);
    lemma_judged_looked(h, cfg, l, a.take(n), to, i, j);
    assert(judged_in_run(h, cfg, l, a.take(n), to, i, j));
}

/// What the frames decided stays.
pub proof fn lemma_fate_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, m: int, x: Pkt)
    requires
        fate(h, cfg, l, q, o, n, x) is Some,
        0 <= n <= m <= o->Opened_p.frames.len(),
    ensures
        fate(h, cfg, l, q, o, m, x) == fate(h, cfg, l, q, o, n, x),
    decreases m - n,
{
    if n < m {
        lemma_fate_stays(h, cfg, l, q, o, n, m - 1, x);
    }
}

/// A packet that the frames after `f` declare lost, one of them does.
proof fn lemma_first_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, f: int, n: int, x: Pkt) -> (m: int)
    requires
        0 <= f <= n <= o->Opened_p.frames.len(),
        fate(h, cfg, l, q, o, n, x) == Some(true),
        fate(h, cfg, l, q, o, f, x) != Some(true),
    ensures
        f < m <= n,
        lost_by_frame(h, cfg, l, q, o, x, m),
    decreases n,
{
    if fate(h, cfg, l, q, o, n - 1, x) == Some(true) {
        lemma_first_frame(h, cfg, l, q, o, f, n - 1, x)
    } else {
        n
    }
}

/// So the statement's `loser` of a packet lost by the packet `o` is a frame: not after `f`, if the first `f` took it, and after it otherwise.
proof fn lemma_loser_side(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, m: int, q: Seq<Act>, o: Act, f: int, x: Pkt)
    requires
        0 <= m <= c.len(),
        latest_opened(c.take(m)) == Some(q.len() as int),
        q.len() < m,
        c.take(q.len() as int) == q,
        c[q.len() as int] == o,
        0 <= f <= o->Opened_p.frames.len(),
        fate(h, cfg, l, q, o, o->Opened_p.frames.len() as int, x) == Some(true),
        fate(h, cfg, l, q, o, 0, x) is None,
    ensures
        loser(h, cfg, l, c, m, x) matches Some(g) && (fate(h, cfg, l, q, o, f, x) == Some(true) ==> g <= f) && (fate(h, cfg, l, q, o, f, x) is None ==> f < g),
{
    let b = c.take(m);
    let n = o->Opened_p.frames.len() as int;
    assert(b.take(q.len() as int) =~= q);
    assert(b[q.len() as int] == o);
    let top = if fate(h, cfg, l, q, o, f, x) == Some(true) { f } else { n };
    let from = if fate(h, cfg, l, q, o, f, x) is None { f } else { 0 };
    let w = lemma_first_frame(h, cfg, l, q, o, from, top, x);
    let g = choose|g: int| #[trigger] lost_by_frame(h, cfg, l, q, o, x, g);
    // one frame alone declares it
    if g < w {
        lemma_fate_stays(h, cfg, l, q, o, g, w - 1, x);
    } else if w < g {
        lemma_fate_stays(h, cfg, l, q, o, w, g - 1, x);
    }
}

/// Acts that send nothing add no packet.
proof fn lemma_no_pkts(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        forall|i: int| 0 <= i < b.len() ==> !((#[trigger] b[i]) is Sent),
    ensures
        pkts(h, a + b) == pkts(h, a),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b[b.len() - 1]);
        lemma_no_pkts(h, a, b.drop_last());
        assert(pkts(h, a + b) =~= pkts(h, a + b.drop_last()));
    }
}

/// The step of `r` from `i` to `v` that made the loss `e` of their acts, where its own acts stand, and they are all losses.
proof fn lemma_lost_from(r: LdRun, addrs: Map<PathId, Addr>, i: int, v: int, e: int) -> (w: int)
    requires
        0 <= i <= v <= r.steps.len(),
        0 <= e < run_acts(r, addrs, i, v).len(),
        run_acts(r, addrs, i, v)[e] is Lost,
        forall|u: int| i <= u < v ==> !((#[trigger] r.steps[u]).act is Evicted) && picks_in(r.at(u), r.steps[u].act),
    ensures
        i <= w < v,
        r.steps[w].act matches LdAct::Lost { k, .. } && ({
            let (s, d) = (run_acts(r, addrs, i, w).len() as int, detects(r.at(w), r.steps[w].act));
            &&& s <= e < s + d.len()
            &&& s + d.len() <= run_acts(r, addrs, i, v).len()
            &&& d[e - s].lost
            &&& run_acts(r, addrs, i, v)[e] matches Act::Lost { k: k2, pn, .. } && k2 == k && pn == d[e - s].r.pn
            &&& forall|g: int| s <= g < s + d.len() ==> (#[trigger] run_acts(r, addrs, i, v)[g]) is Lost
        }),
    decreases v - i,
{
    let xs = run_acts(r, addrs, i, v - 1);
    let (a, act) = (r.at(v - 1), r.steps[v - 1].act);
    let ys = step_acts(a, act, r.steps[v - 1].to, addrs);
    assert(run_acts(r, addrs, i, v) == xs + ys);
    if e < xs.len() {
        assert((xs + ys)[e] == xs[e]);
        let w = lemma_lost_from(r, addrs, i, v - 1, e);
        let (s, d) = (run_acts(r, addrs, i, w).len() as int, detects(r.at(w), r.steps[w].act));
        assert forall|g: int| s <= g < s + d.len() implies (#[trigger] run_acts(r, addrs, i, v)[g]) is Lost by {
            assert((xs + ys)[g] == xs[g]);
        }
        w
    } else {
        let y = e - xs.len();
        assert((xs + ys)[e] == ys[y]);
        assert(!(act is Evicted) && picks_in(a, act));
        match act {
            LdAct::Lost { k, n, mad, .. } => {
                assert(ys == lost_acts(k, a.fl[sp(k)], n, a.v.rtt, mad));
                let d = detects(a, act);
                assert(d.len() == ys.len());
                assert(d[y].r == a.fl[sp(k)][y]);
                assert forall|g: int| xs.len() <= g < xs.len() + d.len() implies (#[trigger] run_acts(r, addrs, i, v)[g]) is Lost by {
                    assert((xs + ys)[g] == ys[g - xs.len()]);
                }
            },
            LdAct::Pump { mad, .. } => {
                crate::decided::lemma_step_is(a, act, r.steps[v - 1].to, addrs);
                assert(false) by {
                    lemma_pump_no_loss(a.v, r.steps[v - 1].to.v, mad, addrs, y);
                }
            },
            LdAct::Acked { .. } => {},
            LdAct::Pto { .. } => {},
            _ => {},
        }
        v - 1
    }
}

/// The controller's steps lose nothing.
proof fn lemma_pump_no_loss(v: SpecRecovery, w: SpecRecovery, mad: u64, addrs: Map<PathId, Addr>, y: int)
    requires
        0 <= y < pump_acts(v, w, mad, addrs).len(),
    ensures
        !(pump_acts(v, w, mad, addrs)[y] is Lost),
{
    if controller_takes(v) is Some {
        let b = v.backlog[0];
        lemma_persist_no_loss(w, b, addrs, b.next + 1int);
    }
}

proof fn lemma_persist_no_loss(v: SpecRecovery, b: SpecRecBatch, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|x: int| 0 <= x < persist_acts(v, b, addrs, n).len() ==> !((#[trigger] persist_acts(v, b, addrs, n)[x]) is Lost),
    decreases n,
{
    if n > 0 {
        lemma_persist_no_loss(v, b, addrs, n - 1);
        let (xs, ys) = (persist_acts(v, b, addrs, n - 1), persist_acts(v, b, addrs, n));
        assert forall|x: int| 0 <= x < ys.len() implies !((#[trigger] ys[x]) is Lost) by {
            if x < xs.len() {
                assert(ys[x] == xs[x]);
            }
        }
    }
}

/// The acts of one packet's steps, whose loss passes are parted by frame, keep the list looked.
#[verifier::spinoff_prover]
pub proof fn lemma_looked_frames(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, addrs: Map<PathId, Addr>, i: int, v: int)
    requires
        looked(h, cfg, l, a),
        y is Opened,
        0 <= i <= v <= r.steps.len(),
        crate::home_ack::apart_all(pkts(h, a)),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        parted(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        forall|u: int| i <= u < v ==> !((#[trigger] r.steps[u]).act is Evicted) && picks_in(r.at(u), r.steps[u].act),
    ensures
        looked(h, cfg, l, a.push(y) + run_acts(r, addrs, i, v)),
{
    reveal(looked);
    let ys = run_acts(r, addrs, i, v);
    let c = a.push(y) + ys;
    let t = a.len() as int;
    let n = y->Opened_p.frames.len() as int;
    let xs = pkts(h, a);
    crate::woven::lemma_steps_rec(r, addrs, i, v);
    assert(c =~= a + (seq![y] + ys));
    assert forall|e: int| 0 <= e < (seq![y] + ys).len() implies !((#[trigger] (seq![y] + ys)[e]) is Sent) by {
        if e > 0 {
            assert((seq![y] + ys)[e] == ys[e - 1]);
            assert(is_rec(ys[e - 1]));
        }
    }
    lemma_no_pkts(h, a, seq![y] + ys);
    assert(c[t] == y);
    assert(c.take(t) =~= a);
    assert forall|m: int, m2: int, j: int, j2: int| #![trigger one_look(h, cfg, l, c, m, m2, pkts(h, c)[j], pkts(h, c)[j2])] 0 <= j < pkts(h, c).len() && 0 <= j2 < pkts(h, c).len()
        && one_look(h, cfg, l, c, m, m2, pkts(h, c)[j], pkts(h, c)[j2]) && loses(c, m, pkts(h, c)[j]) && loses(c, m2, pkts(h, c)[j2]) && pkts(h, c)[j].k == pkts(h, c)[j2].k
        implies losses_between(c, m, m2) by {
        let (x, x2) = (xs[j], xs[j2]);
        assert(c[m] is Lost && c[m2] is Lost);
        assert(m != t && m2 != t);
        if m < t && m2 < t {
            assert(c.take(m) =~= a.take(m));
            assert(c.take(m2) =~= a.take(m2));
            assert(c[m] == a[m] && c[m2] == a[m2]);
            assert(still_between(a, m, m2)) by {
                assert forall|e: int| m <= e <= m2 || m2 <= e <= m implies !((#[trigger] a[e]) is Tick || a[e] is Opened || a[e] is Sent) by {
                    assert(c[e] == a[e]);
                }
            }
            assert(one_look(h, cfg, l, a, m, m2, x, x2));
            assert(loses(a, m, x) && loses(a, m2, x2));
            assert(losses_between(a, m, m2));
            assert forall|e: int| m <= e <= m2 || m2 <= e <= m implies (#[trigger] c[e]) is Lost by {
                assert(c[e] == a[e]);
            }
        } else if m < t || m2 < t {
            // the packet opened lies between them
            assert(c[t] is Opened);
        } else {
            let (e, e2) = (m - t - 1, m2 - t - 1);
            assert(c[m] == ys[e] && c[m2] == ys[e2]);
            let w = lemma_lost_from(r, addrs, i, v, e);
            let w2 = lemma_lost_from(r, addrs, i, v, e2);
            let (s, d) = (run_acts(r, addrs, i, w).len() as int, detects(r.at(w), r.steps[w].act));
            let (s2, d2) = (run_acts(r, addrs, i, w2).len() as int, detects(r.at(w2), r.steps[w2].act));
            if w == w2 {
                assert forall|g: int| m <= g <= m2 || m2 <= g <= m implies (#[trigger] c[g]) is Lost by {
                    assert(c[g] == ys[g - t - 1]);
                    assert(s <= g - t - 1 < s + d.len());
                }
            } else {
                // two passes: of different frames, so of two losers
                assert(latest_opened(c.take(m)) == Some(t)) by {
                    lemma_latest(c, t, m);
                }
                assert(latest_opened(c.take(m2)) == Some(t)) by {
                    lemma_latest(c, t, m2);
                }
                if w < w2 {
                    lemma_two_passes(h, cfg, l, a, y, r, i, v, c, m, w, e - s, x, m2, w2, e2 - s2, x2);
                } else {
                    lemma_two_passes(h, cfg, l, a, y, r, i, v, c, m2, w2, e2 - s2, x2, m, w, e - s, x);
                }
                assert(false);
            }
        }
    }
}

/// After a packet's frames no look of theirs is one that found a packet due (each loss has its frame), and the packet ended the looks before.
pub proof fn lemma_swept_frames(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, addrs: Map<PathId, Addr>, i: int, v: int)
    requires
        y is Opened,
        0 <= i <= v <= r.steps.len(),
        crate::home_ack::apart_all(pkts(h, a)),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        parted(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        forall|u: int| i <= u < v ==> !((#[trigger] r.steps[u]).act is Evicted) && picks_in(r.at(u), r.steps[u].act),
    ensures
        swept(h, cfg, l, a.push(y) + run_acts(r, addrs, i, v)),
{
    let ys = run_acts(r, addrs, i, v);
    let c = a.push(y) + ys;
    let t = a.len() as int;
    let n = y->Opened_p.frames.len() as int;
    crate::woven::lemma_steps_rec(r, addrs, i, v);
    assert(c =~= a + (seq![y] + ys));
    assert forall|e: int| 0 <= e < (seq![y] + ys).len() implies !((#[trigger] (seq![y] + ys)[e]) is Sent) by {
        if e > 0 {
            assert((seq![y] + ys)[e] == ys[e - 1]);
            assert(is_rec(ys[e - 1]));
        }
    }
    lemma_no_pkts(h, a, seq![y] + ys);
    assert(c[t] == y);
    assert(c.take(t) =~= a);
    assert forall|j: int| 0 <= j < pkts(h, c).len() implies !spent(h, cfg, l, c, (#[trigger] pkts(h, c)[j]).k) by {
        if spent(h, cfg, l, c, pkts(h, c)[j].k) {
            let (m, x) = choose|m: int, x: Pkt| #![trigger loses(c, m, x)] loses(c, m, x) && x.k == pkts(h, c)[j].k && pkts(h, c).contains(x) && still_between(c, m, c.len() - 1)
                && loser(h, cfg, l, c, m, x) is None && due_lost(h, cfg, l, c, m, x);
            assert(m > t) by {
                if m <= t {
                    assert(m <= t <= c.len() - 1);
                    assert(c[t] is Opened);
                }
            }
            let e = m - t - 1;
            assert(c[m] == ys[e]);
            let w = lemma_lost_from(r, addrs, i, v, e);
            let (s, d) = (run_acts(r, addrs, i, w).len() as int, detects(r.at(w), r.steps[w].act));
            lemma_frames_one(h, cfg, l, a, y, r, i, v, w, e - s, x);
            assert forall|g: int| t < g < c.len() implies is_rec(#[trigger] c[g]) by {
                assert(c[g] == ys[g - t - 1]);
            }
            assert(latest_opened(c.take(m)) == Some(t)) by {
                lemma_latest(c, t, m);
            }
            lemma_loser_side(h, cfg, l, c, m, a, y, n, x);
        }
    }
}

/// After an `Opened` that only recovery's acts follow, it is the last.
proof fn lemma_latest(c: Seq<Act>, t: int, z: int)
    requires
        0 <= t < z <= c.len(),
        c[t] is Opened,
        forall|e: int| t < e < c.len() ==> is_rec(#[trigger] c[e]),
    ensures
        latest_opened(c.take(z)) == Some(t),
    decreases z,
{
    let b = c.take(z);
    assert(b.drop_last() =~= c.take(z - 1));
    if z - 1 > t {
        assert(b.last() == c[z - 1]);
        assert(is_rec(c[z - 1]));
        lemma_latest(c, t, z - 1);
    }
}

/// What a pass of frames `..f` took, `x`, is fated `true` there.
proof fn lemma_fates_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, f: int, s: LdState, act: LdAct, d: int, x: Pkt)
    requires
        doom_at(h, cfg, l, a, y, f, s, act),
        0 <= d < detects(s, act).len(),
        detects(s, act)[d].lost,
        detects(s, act)[d].r.pn == x.pn,
        x.k == y->Opened_p.kind,
        x.counts,
        pkts(h, a).contains(x),
    ensures
        fate(h, cfg, l, a, y, f, x) == Some(true),
{
    let j = choose|j: int| 0 <= j < pkts(h, a).len() && pkts(h, a)[j] == x;
    assert(doom(h, cfg, l, a, y, f, detects(s, act)[d]));
}

/// A loss by an earlier step and one by a later are of two losers.
proof fn lemma_two_passes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, v: int, c: Seq<Act>, m: int, w: int, d: int, x: Pkt, m2: int, w2: int, d2: int, x2: Pkt)
    requires
        y is Opened,
        crate::home_ack::apart_all(pkts(h, a)),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        parted(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        i <= w < w2 < v,
        r.steps[w].act matches LdAct::Lost { k, .. } && k == x.k,
        r.steps[w2].act matches LdAct::Lost { k, .. } && k == x2.k,
        0 <= d < detects(r.at(w), r.steps[w].act).len(),
        0 <= d2 < detects(r.at(w2), r.steps[w2].act).len(),
        detects(r.at(w), r.steps[w].act)[d].lost,
        detects(r.at(w2), r.steps[w2].act)[d2].lost,
        detects(r.at(w), r.steps[w].act)[d].r.pn == x.pn,
        detects(r.at(w2), r.steps[w2].act)[d2].r.pn == x2.pn,
        pkts(h, a).contains(x),
        pkts(h, a).contains(x2),
        c.take(a.len() as int) == a,
        a.len() < c.len(),
        c[a.len() as int] == y,
        a.len() < m <= c.len(),
        a.len() < m2 <= c.len(),
        latest_opened(c.take(m)) == Some(a.len() as int),
        latest_opened(c.take(m2)) == Some(a.len() as int),
    ensures
        loser(h, cfg, l, c, m, x) != loser(h, cfg, l, c, m2, x2),
{
    let n = y->Opened_p.frames.len() as int;
    lemma_frames_one(h, cfg, l, a, y, r, i, v, w, d, x);
    lemma_frames_one(h, cfg, l, a, y, r, i, v, w2, d2, x2);
    reveal(parted);
    assert(r.steps[w].act is Lost && r.steps[w2].act is Lost);
    let f = choose|f: int| 0 <= f <= n && #[trigger] doom_at(h, cfg, l, a, y, f, r.at(w), r.steps[w].act) && unfated(h, cfg, l, a, y, f, r.at(w2), r.steps[w2].act);
    lemma_fates_at(h, cfg, l, a, y, f, r.at(w), r.steps[w].act, d, x);
    assert(fate(h, cfg, l, a, y, f, x2) is None) by {
        let xs = pkts(h, a);
        let j = choose|j: int| 0 <= j < xs.len() && xs[j] == x2;
        assert(fate(h, cfg, l, a, y, f, xs[j]) is None);
    }
    lemma_loser_side(h, cfg, l, c, m, a, y, f, x);
    lemma_loser_side(h, cfg, l, c, m2, a, y, f, x2);
}

proof fn lemma_frames_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, v: int, w: int, d: int, x: Pkt)
    requires
        y is Opened,
        crate::home_ack::apart_all(pkts(h, a)),
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        parted(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, v),
        i <= w < v,
        r.steps[w].act matches LdAct::Lost { k, .. } && k == x.k,
        0 <= d < detects(r.at(w), r.steps[w].act).len(),
        detects(r.at(w), r.steps[w].act)[d].lost,
        detects(r.at(w), r.steps[w].act)[d].r.pn == x.pn,
        pkts(h, a).contains(x),
    ensures
        x.counts && x.k == y->Opened_p.kind && fate(h, cfg, l, a, y, 0, x) is None && fate(h, cfg, l, a, y, y->Opened_p.frames.len() as int, x) == Some(true),
{
    reveal(doomed);
    reveal(parted);
    let n = y->Opened_p.frames.len() as int;
    let (s, act, xs) = (r.at(w), r.steps[w].act, pkts(h, a));
    let ds = detects(s, act);
    let jx = choose|j: int| 0 <= j < xs.len() && xs[j] == x;
    assert(r.steps[w].act is Lost);
    assert(named(h, a, y, s, act) && unfated(h, cfg, l, a, y, 0, s, act));
    assert(doom_at(h, cfg, l, a, y, n, s, act));
    assert(doom(h, cfg, l, a, y, n, ds[d]));
    // its space is the packet's
    let k = act->Lost_k;
    assert(ds[d].space == sp(k) as nat);
    assert(x.k == y->Opened_p.kind);
    assert(ds[d].lost);
    let j = choose|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == y->Opened_p.kind && xs[j].pn == ds[d].r.pn && xs[j].counts;
    assert(j == jx);
    assert(fate(h, cfg, l, a, y, 0, xs[j]) is None);
    lemma_fates_at(h, cfg, l, a, y, n, s, act, d, x);
}

} // verus!
