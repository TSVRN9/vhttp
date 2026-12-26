//! **No global that is only read ever names the allocator's records**, in any run of MIR: a constant names what the compiler gave a number, and no step changes it
//! (`ctmir::sem_eff_rom`). `ef_warm` asks for it where the allocator is set up.
#[cfg(verus_keep_ghost)]
use crate::ef_begin::*;
#[cfg(verus_keep_ghost)]
use crate::ef_run::adv;
#[cfg(verus_keep_ghost)]
use crate::ef_tame::{main_at, main_shuns, shuns};
#[cfg(verus_keep_ghost)]
use crate::ef_warm::unnamed;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{frozen, word_at};
#[cfg(verus_keep_ghost)]
use crate::whole::main_mem;
use ctmir::mir::*;
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_keep::{kept, obj_kept};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::step;
use vstd::prelude::*;

verus! {

/// The pointers in `bs` name none but the first `n` objects.
pub open spec fn names_low(bs: Seq<AB>, n: nat) -> bool { forall|i: int| 0 <= i < bs.len() ==> ((#[trigger] bs[i]) matches AB::By(_, Some(Prov::Obj { id, .. })) ==> id < n) }

#[verifier::opaque]
pub open spec fn rom_low(mem: Mem, n: nat) -> bool { forall|k: nat| #[trigger] frozen(mem, k) ==> names_low(mem.objs[k as int].bytes, n) }

proof fn lemma_low_kept(a: Mem, c: Mem, n: nat)
    requires rom_low(a, n), kept(0, a, c),
    ensures rom_low(c, n),
{
    reveal(rom_low);
    reveal(kept);
    assert forall|k: nat| #[trigger] frozen(c, k) implies names_low(c.objs[k as int].bytes, n) by {
        assert(k < a.objs.len());
        assert(obj_kept(a.objs[k as int], c.objs[k as int]));
        assert(frozen(a, k));
    }
}

proof fn lemma_low_adv(m: MirCrate, e: EEnv, c: Cfg, k: nat, n: nat)
    requires rom_low(c.mem, n),
    ensures adv(m, e, c, k) matches St::Go(c1) ==> rom_low(c1.mem, n),
    decreases k,
{
    hide(step);
    reveal_with_fuel(adv, 2);
    if k > 0 {
        ctmir::sem_eff_rom::thm_rom(m, e, c);
        if let St::Go(c1) = step(m, e, c) {
            lemma_low_kept(c.mem, c1.mem, n);
            lemma_low_adv(m, e, c1, (k - 1) as nat, n);
            assert(adv(m, e, c, k) == adv(m, e, c1, (k - 1) as nat));
        } else { assert(!(adv(m, e, c, k) is Go)); }
    }
}

proof fn lemma_low_unnamed(mem: Mem, n: nat)
    requires rom_low(mem, n),
    ensures unnamed(mem, n as int),
{
    reveal(rom_low);
    assert forall|j: nat, i: int| #![trigger mem.objs[j as int].bytes[i]] frozen(mem, j) && 0 <= i < mem.objs[j as int].bytes.len() implies
        !(word_at(mem.objs[j as int].bytes, mem.objs[j as int].addr, i) matches Some(p) && p.prov matches Some(Prov::Obj { id, .. }) && id == n) by {
        let bs = mem.objs[j as int].bytes;
        let w = crate::eff_abi::word_of(mem.objs[j as int].addr, i);
        assert(names_low(bs, n));
        if 0 <= w && w + 8 <= bs.len() { assert(bs.subrange(w, w + 8)[0] == bs[w]); }
    }
}

/// The compiler's constants name one another.
proof fn lemma_low_start(m: MirCrate, e: EEnv, at: nat)
    ensures rom_low(main_mem(m, e, at), m.allocs@.len()),
{
    reveal(rom_low);
    let (mem, n) = (main_mem(m, e, at), m.allocs@.len());
    assert forall|k: nat| #[trigger] frozen(mem, k) implies names_low(mem.objs[k as int].bytes, n) by {
        assert(k < n);
        assert(mem.objs[k as int] == glob_obj(m, e, k));
        if let GlobalAlloc::Memory(a) = m.allocs@[k as int].alloc {
            assert forall|i: int| 0 <= i < mem.objs[k as int].bytes.len() implies ((#[trigger] mem.objs[k as int].bytes[i]) matches AB::By(_, Some(Prov::Obj { id, .. })) ==> id < n) by {
                assert(mem.objs[k as int].bytes[i] == abyte(m, e, a, i as nat)->Some_0);
                lemma_low_byte(m, e, a, i as nat);
            }
        }
    }
}

proof fn lemma_low_byte(m: MirCrate, e: EEnv, a: Allocation, i: nat)
    ensures abyte(m, e, a, i) matches Some(AB::By(_, Some(Prov::Obj { id, .. }))) ==> id < m.allocs@.len(),
{
    if let Some(k) = prov_row(a, i) {
        ctmir::sem_subset::lemma_find(a.provenance.ptrs@, |r: (usize, AllocId)| r.0 <= i && i < r.0 + 8, 0);
        let (o, id) = a.provenance.ptrs@[k as int];
        ctmir::sem_subset::lemma_find(m.allocs@, |r: AllocRow| r.id == id, 0);
        if let (Some(p), Some(off)) = (alloc_pv(m, e, id), ctmir::sem::le(a, o as nat, 8)) { ctmir::sem_eff_agree_b::lemma_enc((p.addr + off) as nat, 8, p.prov); }
    }
}

/// `bad`, or a constant that names the records.
pub open spec fn or_named(m: MirCrate, bad: spec_fn(Cfg) -> bool) -> spec_fn(Cfg) -> bool { |c: Cfg| bad(c) || !unnamed(c.mem, m.allocs@.len() as int) }

/// **So a hypothesis on the runs need not speak of it.**
pub proof fn thm_unnamed(m: MirCrate, i: nat, bad: spec_fn(Cfg) -> bool)
    requires main_shuns(m, i, bad),
    ensures main_shuns(m, i, or_named(m, bad)),
{
    let n = m.allocs@.len();
    assert forall|e: EEnv, at: nat, mode: u64, c: Cfg| !e.strict && crate::ef_tame::recs_fit(at) && #[trigger] main_at(m, i, e, at, mode, c) implies shuns(m, e, c, or_named(m, bad)) by {
        assert(shuns(m, e, c, bad));
        let b = m.insts@[i as int].body->Some_0;
        lemma_low_start(m, e, at);
        ctmir::sem_eff_rom::lemma_enter(m, e, main_mem(m, e, at), i, b, vs0(m, b, at, mode), None, None);
        lemma_low_kept(main_mem(m, e, at), c.mem, n);
        assert forall|k: nat| (#[trigger] adv(m, e, c, k) matches St::Go(c1) ==> !or_named(m, bad)(c1)) by {
            lemma_low_adv(m, e, c, k, n);
            if let St::Go(c1) = adv(m, e, c, k) { lemma_low_unnamed(c1.mem, n); }
        }
    }
}

} // verus!
