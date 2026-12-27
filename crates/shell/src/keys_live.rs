//! `keys_gone` of `master::act_ok`: each packet that a life opened is of a space whose keys the packets before it, those of its own datagram too,
//! had left in use (RFC 9001 §4.9.1, §4.9.2). quictls's record has no Initial packet behind a Handshake one (`unbroken`), and a life is told by the
//! record of its connection; by induction over the run. A packet refused: row audit-late-initial.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_rest::*;
use crate::exact::*;
use crate::h3_run::acts_before;
use crate::heard::*;
use crate::heard_step::*;
use crate::live_rx::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::*;
use crate::strip::*;
use crate::theorem::*;
use crate::timely::*;
use crate::why_run::*;
use quic::route::ConnId;
use quictls::api_spec::qs_acts::got_pkts;
use quictls::api_spec::qs_link::initials_early;

verus! {

/// `opened_live` of every life.
#[verifier::opaque]
pub open spec fn all_live(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> opened_live(h, cfg, #[trigger] ls[j], ls[j].acts)
}

/// The life of a slot, by its connection's record.
#[verifier::spinoff_prover]
proof fn lemma_slot_live(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId)
    requires
        heard_ok(s, w),
        all_led(s, w),
        s.cfg == cfg,
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
    ensures
        opened_live(h, cfg, w.ls[w.who[c]], w.ls[w.who[c]].acts),
{
    let (m, q) = (w.ls[w.who[c]], s.slots[c].q);
    assert(slot_told(s.hist, s.cfg, m, q)) by {
        reveal(heard_ok);
    }
    assert(initials_early(got_pkts(q.log))) by {
        reveal(all_led);
    }
    assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    lemma_told_live(h, cfg, m, q.log);
}

/// A life that opened nothing new.
#[verifier::spinoff_prover]
proof fn lemma_live_grows(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        life_grows(l, m),
        opened_live(h, cfg, l, l.acts),
        forall|i: int| l.acts.len() <= i < m.acts.len() ==> !((#[trigger] m.acts[i]) is Opened),
    ensures
        opened_live(h, cfg, m, m.acts),
{
    reveal(opened_live);
    let (a, b) = (l.acts, m.acts);
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Opened implies !discarded(h, cfg, m, b.take(i), b[i]->Opened_p.kind) by {
        assert(i < a.len());
        assert(a =~= b.take(a.len() as int));
        assert(a[i] == b[i] && a.take(i) =~= b.take(i));
        lemma_blind_tls(h, cfg, l, m, a.take(i));
        lemma_blind_tls(h, cfg, m, m, a.take(i));
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
proof fn lemma_live_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_live(h, cfg, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let z = k - 1;
        lemma_live_upto(h, cfg, run, units, z);
        lemma_adds(h, cfg, run, units, z);
        crate::wrote::lemma_led_heard(h, cfg, run, units, k);
        lemma_led_known(h, cfg, run, units, k);
        crate::home_pto::lemma_view_in(h, cfg, run, units, k);
        crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, k);
        let (w, w2) = (led_of(run, units, z).0, led_of(run, units, k).0);
        assert(grows(w.ls, w2.ls)) by {
            reveal(unit_adds);
        }
        assert forall|j: int| 0 <= j < w2.ls.len() implies opened_live(h, cfg, #[trigger] w2.ls[j], w2.ls[j].acts) by {
            let m = w2.ls[j];
            let n = acts_before(w, j).len() as int;
            if exists|i: int| n <= i < m.acts.len() && (#[trigger] m.acts[i]) is Opened {
                let i = choose|i: int| n <= i < m.acts.len() && (#[trigger] m.acts[i]) is Opened;
                let c = crate::refused_when::lemma_taker_at(h, cfg, run, units, z, j, i);
                lemma_slot_live(h, cfg, run[k], w2, c);
            } else if j < w.ls.len() {
                assert(life_grows(w.ls[j], m));
                assert(opened_live(h, cfg, w.ls[j], w.ls[j].acts)) by {
                    reveal(all_live);
                }
                lemma_live_grows(h, cfg, w.ls[j], m);
            } else {
                reveal(opened_live);
            }
        }
    }
    reveal(all_live);
}

// ---- the clause ----------------------------------------------------------------------------------------------------------------

/// No packet that the life opened was of a space whose keys were gone.
#[verifier::opaque]
pub open spec fn keys_there(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Opened { p, .. } ==> !keys_gone(h, cfg, l, l.acts.take(n), p.kind))
}

/// Of the lives of a run, with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_keys_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, m: Life)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        same_life(ls[j], m),
    ensures
        keys_there(h, cfg, m),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_live_upto(h, cfg, run, units, units.len() as int);
    assert(opened_live(h, cfg, ls[j], ls[j].acts)) by {
        reveal(lives_are);
        reveal(all_live);
    }
    assert(strip(m.acts) == strip(ls[j].acts) && m.tp == ls[j].tp) by {
        reveal(same_life);
    }
    lemma_blind_live(h, cfg, m, ls[j], m.acts);
    assert(keys_there(h, cfg, m)) by {
        reveal(keys_there);
        reveal(keys_gone);
        reveal(opened_live);
    }
}

} // verus!
