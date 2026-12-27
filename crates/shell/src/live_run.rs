//! Each packet that a life opened found the keys of its space in use, the packets before it in its datagram counted (`master::keys_gone`,
//! RFC 9001 §4.9.1, §4.9.2), whatever became of the connection. At every view its log has no Initial packet after a Handshake one (quictls
//! `unbroken`), and the life's acts are that log (`heard::told_by`). By induction over the run, and with loss recovery's acts.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::live_rx::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::rested::*;
use crate::strip::*;
use crate::theorem::*;
use crate::why_run::*;
use crate::wrote::*;
use quic::route::ConnId;
use quictls::api_spec::tls_broke::unbroken;

verus! {

/// The life of a slot at a view.
#[verifier::spinoff_prover]
proof fn lemma_live_slot(h: Seq<Ev>, s: SpecServer, b: int, r: Led, c: ConnId)
    requires
        lives_at(s, b, r),
        s.hist.is_prefix_of(h),
        r.0.who.contains_key(c),
        unbroken(s.slots[c].q),
    ensures
        opened_live(h, s.cfg, r.0.ls[r.0.who[c]], r.0.ls[r.0.who[c]].acts),
{
    let (w, q) = (r.0, s.slots[c].q);
    let l = w.ls[w.who[c]];
    assert(slot_told(s.hist, s.cfg, l, q)) by {
        reveal(heard_ok);
    }
    assert(l.acts =~= l.acts.take(l.acts.len() as int));
    lemma_told_idle(s.hist, h, s.cfg.chains, l, l, q.log);
    lemma_told_live(h, s.cfg, l, q.log);
}

/// Which keys are gone depends on the life's parameters alone.
#[verifier::spinoff_prover]
proof fn lemma_live_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, k: quic::payload::PacketKind)
    requires
        m.tp == l.tp,
    ensures
        discarded(h, cfg, m, a, k) == discarded(h, cfg, l, a, k),
{
    hide(tls);
    lemma_blind_tls(h, cfg, l, l, a);
    lemma_blind_tls(h, cfg, m, l, a);
}

/// A life that took nothing more.
proof fn lemma_live_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        opened_live(h, cfg, l, l.acts),
        m.tp == l.tp,
        acts_idle(l.acts, m.acts),
    ensures
        opened_live(h, cfg, m, m.acts),
{
    hide(discarded);
    reveal(opened_live);
    let (a, b) = (l.acts, m.acts);
    assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Opened implies !discarded(h, cfg, m, b.take(i), b[i]->Opened_p.kind) by {
        if i < a.len() {
            assert(b.take(a.len() as int)[i] == a[i]);
            assert(b.take(i) =~= a.take(i));
            lemma_live_same(h, cfg, l, m, a.take(i), a[i]->Opened_p.kind);
        }
    }
}

#[verifier::opaque]
spec fn all_live(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> opened_live(h, cfg, #[trigger] ls[j], ls[j].acts)
}

/// One unit, on one life.
#[verifier::spinoff_prover]
proof fn lemma_live_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        all_live(h, cfg, led_of(run, units, k).0.ls),
        0 <= j < led_of(run, units, k + 1).0.ls.len(),
    ensures
        opened_live(h, cfg, led_of(run, units, k + 1).0.ls[j], led_of(run, units, k + 1).0.ls[j].acts),
{
    hide(server_ok_run);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (old, u, new, at) = (run[k], units[k], run[k + 1], place_of(run, units, k));
    let (w, w2) = (r.0, r2.0);
    if led(w2, j) {
        let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
        lemma_view_rested(h, cfg, run, units, k + 1);
        crate::compose::lemma_run_cfg(h, cfg, run, units, k + 1);
        lemma_led_known(h, cfg, run, units, k + 1);
        assert(unbroken(new.slots[c].q)) by {
            reveal(all_led);
        }
        lemma_live_slot(h, new, drawn_to(run, units, k + 1), r2, c);
    } else {
        lemma_led_step(h, cfg, run, units, k);
        assert(r2 == led_next(old, u, new, at, r));
        crate::parted::lemma_filled_in(old, u, new, at, r, j);
        crate::parted::lemma_left_stays(old, u, new, w, j);
        lemma_stayed_idle(w.ls[j].acts, w2.ls[j].acts);
        assert(life_grows(w.ls[j], w2.ls[j]));
        reveal(all_live);
        lemma_live_kept(h, cfg, w.ls[j], w2.ls[j]);
    }
}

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
        lemma_live_upto(h, cfg, run, units, k - 1);
        assert forall|j: int| 0 <= j < led_of(run, units, k).0.ls.len() implies opened_live(
            h,
            cfg,
            #[trigger] led_of(run, units, k).0.ls[j],
            led_of(run, units, k).0.ls[j].acts,
        ) by {
            lemma_live_unit(h, cfg, run, units, k - 1, j);
        }
    }
    reveal(all_live);
}

/// Of every life of a run, and of the same life with loss recovery's acts, `m`.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_live(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, m: Life)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        same_life(ls[j], m),
    ensures
        opened_live(h, cfg, m, m.acts),
{
    hide(server_ok_run);
    lemma_live_upto(h, cfg, run, units, units.len() as int);
    reveal(all_live);
    assert(opened_live(h, cfg, ls[j], ls[j].acts)) by {
        reveal(lives_are);
    }
    assert(strip(ls[j].acts) == strip(m.acts) && m.tp == ls[j].tp) by {
        reveal(same_life);
    }
    lemma_blind_live(h, cfg, m, ls[j], m.acts);
}

} // verus!
