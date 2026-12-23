//! **Two live objects of MIR share no address** (`lone`), all that the rows of system calls ask of where MIR has its objects. A cut need say it only of the
//! objects that were there when the run began (`lone_below`), and those never move: the locals lie in stretches of their own (`ef_frame::laid`), the blocks
//! apart above all others (`eff_abi::housed`).
use crate::ef_seg::Bk;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{calm, same_place};
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_older::{aged, older};
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{in_slot, is_local, laid, lemma_laid_low, lemma_slots_apart};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{is_block, low, mem_rep};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::whole::mem_apart;
use ctmir::sem_eff::Mem;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{room, Obj};
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::apart;
use vstd::prelude::*;

verus! {

pub open spec fn apart_at(mem: Mem, i: int, j: int) -> bool {
    let (o, u) = (mem.objs[i], mem.objs[j]);
    o.live && u.live && o.size > 0 && u.size > 0 ==> apart(o.addr, o.size, u.addr, u.size)
}

pub open spec fn lone(mem: Mem) -> bool { lone_below(mem, mem.objs.len()) }

/// The first `f` objects.
#[verifier::opaque]
pub open spec fn lone_below(mem: Mem, f: nat) -> bool {
    f <= mem.objs.len() && forall|i: int, j: int| 0 <= i < f && 0 <= j < f && i != j ==> #[trigger] apart_at(mem, i, j)
}

pub proof fn lemma_lone_apart(mem: Mem)
    requires mem_apart(mem),
    ensures lone(mem),
{
    reveal(lone_below);
    assert forall|i: int, j: int| 0 <= i < mem.objs.len() && 0 <= j < mem.objs.len() && i != j implies #[trigger] apart_at(mem, i, j) by {
        let o = mem.objs[i];
        if o.live && mem.objs[j].live {
            let m1 = Mem { objs: mem.objs.update(i, Obj { live: false, ..o }), ..mem };
            assert(room(m1, o.addr, o.size, o.align));
            assert(m1.objs[j] == mem.objs[j]);
        }
    }
}

/// Objects that stay where they are, or die, stay apart.
pub proof fn lemma_lone_kept(mem: Mem, m2: Mem, f: nat)
    requires
        lone_below(mem, f), f <= m2.objs.len(),
        forall|k: int| 0 <= k < f ==> (#[trigger] m2.objs[k]).addr == mem.objs[k].addr && m2.objs[k].size == mem.objs[k].size && (m2.objs[k].live ==> mem.objs[k].live),
    ensures lone_below(m2, f),
{
    reveal(lone_below);
    assert forall|i: int, j: int| 0 <= i < f && 0 <= j < f && i != j implies #[trigger] apart_at(m2, i, j) by {
        assert(apart_at(mem, i, j));
        assert(m2.objs[i].addr == mem.objs[i].addr && m2.objs[j].addr == mem.objs[j].addr);
    }
}

/// A step of a run moves none.
pub proof fn lemma_lone_older(mem: Mem, m2: Mem, f: nat)
    requires lone_below(mem, f), older(mem, m2),
    ensures lone_below(m2, f),
{
    assert(f <= mem.objs.len()) by { reveal(lone_below); }
    reveal(older);
    reveal(aged);
    assert forall|k: int| 0 <= k < f implies (#[trigger] m2.objs[k]).addr == mem.objs[k].addr && m2.objs[k].size == mem.objs[k].size && (m2.objs[k].live ==> mem.objs[k].live) by { assert(aged(mem.objs[k], m2.objs[k], mem.log.len() == m2.log.len())); }
    lemma_lone_kept(mem, m2, f);
}

pub proof fn lemma_lone_calm(b: Bk, v: Vw, f: nat)
    requires calm(b, v), lone_below(b.mem0, f),
    ensures lone_below(v.mem, f),
{
    assert(f <= b.mem0.objs.len()) by { reveal(lone_below); }
    assert forall|k: int| 0 <= k < f implies (#[trigger] v.mem.objs[k]).addr == b.mem0.objs[k].addr && v.mem.objs[k].size == b.mem0.objs[k].size && (v.mem.objs[k].live ==> b.mem0.objs[k].live) by { assert(same_place(b.mem0.objs[k as nat as int], (b.l0.at)(k as nat), v.mem.objs[k], (v.l.at)(k as nat))); }
    lemma_lone_kept(b.mem0, v.mem, f);
}

/// **Every two are apart**, where the first `f` are.
#[verifier::spinoff_prover]
pub proof fn thm_lone(kn: Known, mem: Mem, l: Lie, s: MState, f: nat, all: Seq<nat>)
    requires mem_rep(kn, mem, l, s), laid(mem, l, f, all), lone_below(mem, f),
    ensures lone(mem),
{
    reveal(lone_below);
    lemma_laid_low(mem, l, f, all);
    assert forall|i: int, j: int| 0 <= i < mem.objs.len() && 0 <= j < mem.objs.len() && i != j implies #[trigger] apart_at(mem, i, j) by {
        let (o, u) = (mem.objs[i], mem.objs[j]);
        if o.live && u.live && o.size > 0 && u.size > 0 {
            let (bi, bj) = (is_block(mem, l, i as nat), is_block(mem, l, j as nat));
            if bi { crate::ef_room::lemma_block_high(kn, mem, l, s, i as nat); }
            if bj { crate::ef_room::lemma_block_high(kn, mem, l, s, j as nat); }
            if bi && bj {
                crate::ef_room::lemma_blocks_apart(mem, l, s, kn.recs, i as nat, j as nat);
            } else if !bi && !bj {
                if i < f && j < f { assert(apart_at(mem, i, j)); } else { lemma_two(mem, l, f, all, i, j); }
            }
        }
    }
}

/// Two that are no blocks, not both of the first.
proof fn lemma_two(mem: Mem, l: Lie, f: nat, all: Seq<nat>, i: int, j: int)
    requires
        laid(mem, l, f, all), 0 <= i < mem.objs.len(), 0 <= j < mem.objs.len(), i != j, i >= f || j >= f,
        mem.objs[i].live, mem.objs[j].live, !is_block(mem, l, i as nat), !is_block(mem, l, j as nat),
    ensures apart(mem.objs[i].addr, mem.objs[i].size, mem.objs[j].addr, mem.objs[j].size),
{
    let (o, u) = (mem.objs[i], mem.objs[j]);
    if i < f {
        let y = choose|y: int| #[trigger] is_local(mem, f, all, j as nat, y);
        if in_slot(o, i as nat) { lemma_slots_apart(o, i as nat, u, (f + y) as nat); }
    } else {
        let x = choose|x: int| #[trigger] is_local(mem, f, all, i as nat, x);
        if j < f {
            if in_slot(u, j as nat) { lemma_slots_apart(o, (f + x) as nat, u, j as nat); }
        } else {
            let y = choose|y: int| #[trigger] is_local(mem, f, all, j as nat, y);
            lemma_slots_apart(o, (f + x) as nat, u, (f + y) as nat);
        }
    }
}

} // verus!
