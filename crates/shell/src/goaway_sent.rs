//! A GOAWAY goes only from a server that was asked to stop (RFC 9114 §5.2, part of master clause A, `master::frame_ok`): what a life
//! sent on our control stream past the SETTINGS it sent after a clock read that came after the request. At a view, a connection with no
//! GOAWAY wrote its preamble alone, and one that has any had the clock read since the stop (`early.rs`); a transmit writes nothing.
//! docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::born_on::begun_asked;
use crate::early::lemma_goaway_clocked;
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::parted::{lemma_view, lemma_wrote_outs};
use crate::stand::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use h3::api::h3_ctrl_ok;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::route::ConnId;

verus! {

/// Frame `f` after the acts `a`.
pub open spec fn goaway_let(h: Seq<Ev>, a: Seq<Act>, f: SpecFrame) -> bool {
    f matches SpecFrame::Stream { stream_id, offset, data, .. } ==> stream_id == 3 && offset + data.len() > ctrl_preamble().len() ==> (
        last_tick(a) matches Some(t) && stopped(h, t))
}

pub open spec fn dgram_goaway(h: Seq<Ev>, a: Seq<Act>, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> goaway_let(h, a, #[trigger] ps[j].frames[i])
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn goaways_after(h: Seq<Ev>, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_goaway(h, l.acts.take(n), ps))
}

/// A connection with no GOAWAY wrote no more than its preamble on our control stream.
#[verifier::spinoff_prover]
proof fn lemma_preamble_alone(s: SpecServer, c: ConnId)
    requires
        slots_held(s),
        slots_answered(s),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.h3.v_goaways().len() == 0,
        out_of(s.slots[c].q).contains_key(3),
    ensures
        out_of(s.slots[c].q)[3] == ctrl_preamble(),
{
    let v = s.slots[c].q.h3s;
    reveal(conn_replied);
    reveal(quic::api_spec::h3s_ensures::h3s_own_at);
    lemma_out_of(s.slots[c].q);
    reveal(h3_ctrl_ok);
    assert(v.v_emitted(3) == (v.emitted)(3));
    assert(goaway_frames(v.h3.v_goaways()) =~= Seq::<u8>::empty()) by {
        reveal(goaway_frames);
    }
    assert(ctrl_preamble() + goaway_frames(v.h3.v_goaways()) =~= ctrl_preamble());
}

/// The clock was read since the stop: the life's last read came after it.
#[verifier::spinoff_prover]
proof fn lemma_last_late(h: Seq<Ev>, h1: Seq<Ev>, l: Life)
    requires
        h1.is_prefix_of(h),
        stop_clocked(h1),
        ticks_ok(h1, l),
        !over(l),
        l.acts.len() > 0,
        !stopped(h, born(l)),
    ensures
        last_tick(l.acts) matches Some(t) && stopped(h, t),
{
    let (i, k) = choose|i: int, k: int| 0 <= i < k < h1.len() && #[trigger] h1[i] is Stop && #[trigger] h1[k] is Clock;
    let a = l.acts;
    assert(h[i] == h1[i]);
    assert(born(l) <= i);
    assert(ticked(l, k));
    let z = choose|z: int| 0 <= z < l.acts.len() && #[trigger] l.acts[z] == (Act::Tick { at: k });
    crate::came::lemma_tick_last(a);
    let t = last_tick(a)->0;
    let x = choose|x: int| 0 <= x < a.len() && #[trigger] a[x] == (Act::Tick { at: t }) && forall|y: int| x < y < a.len() ==> !(#[trigger] a[y] is Tick);
    assert(z <= x);
    assert(i < t);
}

/// The slot `c` of view `k` has a GOAWAY.
#[verifier::spinoff_prover]
pub proof fn lemma_stopped_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.h3.v_goaways().len() > 0,
    ensures
        last_tick(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts) matches Some(t) && stopped(h, t),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let j = w.who[c];
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(world_ok(s, w)) by {
        reveal(led_at);
    }
    assert(s.slots.dom().contains(c));
    lemma_grown(h, cfg, run, units, ls, k, j);
    crate::born_on::lemma_begun_asked(h, cfg, run, units, ls, j);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_goaway_clocked(h, cfg, run, units, k, c);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    assert(!stopped(h, born(w.ls[j]))) by {
        reveal(begun_asked);
        assert(life_grows(w.ls[j], ls[j]));
        assert(w.ls[j].acts[0] == ls[j].acts[0]);
    }
    lemma_last_late(h, s.hist, w.ls[j]);
}

#[verifier::spinoff_prover]
proof fn lemma_goaway_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
    ensures
        dgram_goaway(h, ls[j].acts.take(n), ls[j].acts[n]->Sent_ps),
{
    hide(server_ok_run);
    let l = ls[j];
    let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
    let (old, u, new, w) = (run[k], units[k], run[k + 1], led_of(run, units, k).0);
    let (c, now) = (u->Transmit_slot, u->Transmit_now);
    let xs = crate::gens::chain_acts(old, c, now, new);
    assert(0 <= k < units.len() && u is Transmit && w.who.contains_key(c) && w.who[c] == j && 0 <= i < xs.len() && l.acts.take(n) == w.ls[j].acts + xs.take(i)
        && l.acts[n] == xs[i]) by {
        reveal(sent_in);
        reveal(crate::gens::chain_acts);
    }
    if old.slots[c].q.h3s.h3.v_goaways().len() > 0 {
        lemma_stopped_at(h, cfg, run, units, ls, k, c);
        assert forall|x: int| 0 <= x < xs.take(i).len() implies !((#[trigger] xs.take(i)[x]) is Tick) by {
            reveal(crate::gens::chain_acts);
        }
        crate::lives::lemma_last_tick_more(w.ls[j].acts, xs.take(i));
    } else {
        lemma_preamble_sent(h, cfg, run, units, k, c, i);
    }
}

/// Send `i` of a transmit of a connection that has no GOAWAY.
#[verifier::spinoff_prover]
proof fn lemma_preamble_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit && units[k]->Transmit_slot == c,
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.h3.v_goaways().len() == 0,
        0 <= i < crate::gens::chain_acts(run[k], c, units[k]->Transmit_now, run[k + 1]).len(),
    ensures
        forall|x: int, y: int|
            #![trigger crate::gens::chain_acts(run[k], c, units[k]->Transmit_now, run[k + 1])[i]->Sent_ps[x].frames[y]]
            0 <= x < crate::gens::chain_acts(run[k], c, units[k]->Transmit_now, run[k + 1])[i]->Sent_ps.len() && 0 <= y < crate::gens::chain_acts(
                run[k], c, units[k]->Transmit_now, run[k + 1])[i]->Sent_ps[x].frames.len() ==> (crate::gens::chain_acts(
                run[k], c, units[k]->Transmit_now, run[k + 1])[i]->Sent_ps[x].frames[y] matches SpecFrame::Stream { stream_id, offset, data, .. }
                ==> stream_id == 3 ==> offset + data.len() <= ctrl_preamble().len()),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let now = u->Transmit_now;
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(unit_ok(old, u, new));
    let q = new.slots[c].q;
    crate::goaway::lemma_unit_quiet(old, u, new, c);
    lemma_view(h, cfg, run, units, k + 1);
    lemma_wrote_upto(h, cfg, run, units, k + 1);
    assert(slots_said(new)) by {
        reveal(led_at);
    }
    assert(new.slots.contains_key(c));
    assert(all_from(out_of(q), sent_log(q)));
    let ps = crate::gens::chain_acts(old, c, now, new)[i]->Sent_ps;
    let m = old.slots[c].q.h3s.conn.v_out_log().len() + i;
    crate::gens::lemma_chain_is(old, c, now, new);
    assert(0 <= m < sent_log(q).len() && sent_log(q)[m] == ps) by {
        reveal(crate::gens::chain_acts);
        crate::asks::lemma_sent_logged(old, c, now, new);
    }
    assert(crate::wrote::packets_from(out_of(q), ps));
    if out_of(q).contains_key(3) {
        lemma_preamble_alone(new, c);
    }
    assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() implies ((#[trigger] ps[x].frames[y]) matches SpecFrame::Stream {
        stream_id, offset, data, .. } ==> stream_id == 3 ==> offset + data.len() <= ctrl_preamble().len()) by {
        assert(frame_from(out_of(q), ps[x].frames[y]));
    }
}

/// Of the lives of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_goaways_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        goaways_after(h, ls[j]),
{
    hide(server_ok_run);
    reveal(goaways_after);
    let l = ls[j];
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_goaway(h, l.acts.take(n), ps)) by {
        if l.acts[n] is Sent {
            lemma_goaway_at(h, cfg, run, units, ls, j, n);
        }
    }
}

/// And of the same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_after_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        crate::strip::same_life(l, m),
        goaways_after(h, l),
    ensures
        goaways_after(h, m),
{
    reveal(goaways_after);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_goaway(h, m.acts.take(i), ps)) by {
        if m.acts[i] is Sent {
            let n = crate::blind::lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[n] == m.acts[i]);
        }
    }
}

} // verus!
