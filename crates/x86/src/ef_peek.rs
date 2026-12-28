//! **What the machine would write next.** At a store the machine waits until MIR has shown that the place may be written, so MIR's write comes first, and MIR says nothing of the padding in what it writes
//! (`ef_store::log_un`). Here the machine goes on over a copy of the facts to which each such place, and each that it reads, is added. Nothing is claimed of the writes that come out: they are hints.
use crate::decode::decode;
use crate::elf::Image;
use crate::isa::{Instr, Mem, Opnd};
#[cfg(verus_keep_ghost)]
use crate::tv_cut::{lemma_facts_ext, lemma_ms_ext};
use crate::tv_glue::{one, Gl};
use crate::tv_mem::Wr;
use crate::tv_seg::arena_clone;
use crate::tv_mx::ms_clone;
use crate::tv_step::Go;
use crate::tv_step_opnd::sym_ea;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// How many instructions are looked at.
const FAR: usize = 64;

/// And how many once a branch has been met whose side is known: LLVM swaps two structs word by word in a loop that goes round a constant number of times.
const ROUND: usize = 640;

/// How many bytes from its address on a store or a load is taken to be allowed.
const ROOM: u64 = 64;

/// The place that an instruction stores to.
fn dst_of(i: &Instr) -> Option<Mem> {
    match *i {
        Instr::Mov { dst: Opnd::Mem(mm), .. } | Instr::Alu { dst: Opnd::Mem(mm), .. } | Instr::Sse { dst: Opnd::Mem(mm), .. } | Instr::Setcc { dst: Opnd::Mem(mm), .. } | Instr::Un { dst: Opnd::Mem(mm), .. } => Some(mm),
        _ => None,
    }
}

/// The place that an instruction loads from: what the machine reads of MIR's memory it may read once MIR's block has shown so.
fn src_of(i: &Instr) -> Option<Mem> {
    match *i {
        Instr::Mov { src: Opnd::Mem(mm), .. } | Instr::Movx { src: Opnd::Mem(mm), .. } | Instr::Alu { src: Opnd::Mem(mm), .. } | Instr::Sse { src: Opnd::Mem(mm), .. } => Some(mm),
        _ => None,
    }
}

/// The facts with the permission for the store or the load at `m.pc`, if it is one.
fn allow(g: &Gl, a: &mut Arena, fs: &mut Vec<Fact>, m: &MS)
    requires old(a).wf(), ms_in(old(a).ns@, g.stk, *m), facts_in(old(a).ns@, old(fs)@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(fs)@),
{
    let ghost (a0, f0) = (*a, fs@);
    proof { lemma_ext(a0, a0); }
    let p = m.pc;
    if p < g.sym || g.code.len() < 15 || p - g.sym > (g.code.len() - 15) as u64 { return; }
    let o = (p - g.sym) as usize;
    let mm = match decode(vstd::slice::slice_subrange(g.code.as_slice(), o, o + 15), p) { Some((i, _)) => match dst_of(&i) { Some(mm) => (mm, true), None => match src_of(&i) { Some(mm) => (mm, false), None => return } }, None => return };
    let (mm, w) = mm;
    if mm.rip { return; }
    let x = sym_ea(a, g.stk, m, mm);
    let ghost a1 = *a;
    let k = konst(a, ROOM);
    let ghost a2 = *a;
    let t = intern(a, Node::Can(w, x, k));
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        lemma_facts_ext(a0, *a, f0);
    }
    if known(a, fs, t).is_some() { return; }
    fs.push(Fact { t, v: 1 });
    proof {
        assert forall|j: int| 0 <= j < fs@.len() implies (#[trigger] fs@[j]).t < a.ns@.len() by { if j < f0.len() { assert(fs@[j] == f0[j]); } }
    }
}

/// The facts with the permissions for a copy as the registers `m` tell it: to `rdi`, from `rsi`, `rdx` bytes.
fn allow_copy(g: &Gl, a: &mut Arena, fs: &mut Vec<Fact>, m: &MS)
    requires old(a).wf(), ms_in(old(a).ns@, g.stk, *m), facts_in(old(a).ns@, old(fs)@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(fs)@),
{
    let ghost (a0, f0) = (*a, fs@);
    proof { assert(m.g@[2] < a0.ns@.len() && m.g@[6] < a0.ns@.len() && m.g@[7] < a0.ns@.len()); }
    let t = intern(a, Node::Can(true, m.g[7], m.g[2]));
    let ghost a1 = *a;
    let u = intern(a, Node::Can(false, m.g[6], m.g[2]));
    proof { lemma_ext_trans(a0, a1, *a); lemma_facts_ext(a0, *a, f0); }
    fs.push(Fact { t, v: 1 });
    fs.push(Fact { t: u, v: 1 });
    proof { assert forall|j: int| 0 <= j < fs@.len() implies (#[trigger] fs@[j]).t < a.ns@.len() by { if j < f0.len() { assert(fs@[j] == f0[j]); } } }
}

/// `n` instructions from `m` on, a copy by `memcpy` as one, or as many as go: how many did, and the state after them if all did.
fn ahead(img: &Image, g: &Gl, a: &mut Arena, facts: &Vec<Fact>, m: &MS, n: usize, far: usize) -> (r: (usize, Option<MS>))
    requires n <= far, old(a).wf(), ms_in(old(a).ns@, g.stk, *m), facts_in(old(a).ns@, facts@),
    ensures r.1 is Some ==> final(a).wf() && ext(*old(a), *final(a)),
{
    let ghost a0 = *a;
    let mut fs = crate::ef_path::facts_copy(facts);
    let mut m1 = ms_clone(m, m.pc);
    proof { lemma_ext(a0, a0); crate::tv_glue::lemma_view(a0.ns@, g.stk, *m, m1); }
    let mut k: usize = 0;
    let mut n = n;
    while k < n
        invariant a.wf(), ext(a0, *a), ms_in(a.ns@, g.stk, m1), facts_in(a.ns@, fs@), k <= n <= far,
        decreases far - k,
    {
        let ghost a1 = *a;
        k += 1;
        if m1.pc < g.sym || m1.pc - g.sym >= g.code.len() as u64 {
            allow_copy(g, a, &mut fs, &m1);
            let ghost a2 = *a;
            proof { lemma_ms_ext(a1, a2, g.stk, m1); lemma_ext_trans(a0, a1, a2); }
            match crate::ef_copy::copy(img, g, a, &fs, &m1) { Some((m2, _)) => { m1 = m2; }, None => return (k - 1, None) }
            proof { lemma_ext_trans(a0, a2, *a); lemma_facts_ext(a2, *a, fs@); }
            continue;
        }
        allow(g, a, &mut fs, &m1);
        let ghost a2 = *a;
        proof { lemma_ms_ext(a1, a2, g.stk, m1); lemma_ext_trans(a0, a1, a2); }
        match one(g, a, &fs, &mut m1) {
            Some((Go::On, _)) => { proof { lemma_ext_trans(a0, a2, *a); lemma_facts_ext(a2, *a, fs@); } },
            Some((Go::Br { c, t, f }, _)) => {
                proof { lemma_ext_trans(a0, a2, *a); lemma_facts_ext(a2, *a, fs@); }
                let to = match known(a, &fs, c) { Some(v) => if v == 1 { t } else { f }, None => return (k - 1, None) };
                n = far;
                let ghost m2 = m1;
                m1 = ms_clone(&m1, to);
                proof { crate::tv_glue::lemma_view(a.ns@, g.stk, m2, m1); }
            },
            _ => return (k - 1, None),
        }
    }
    (k, Some(m1))
}

/// The log with its places as the facts have them: `log_un` finds a place by its distance from MIR's, and a register may hold an index that a fact makes a number.
fn placed(a: &mut Arena, facts: &Vec<Fact>, log: Vec<Wr>) -> (r: Vec<Wr>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let mut r: Vec<Wr> = Vec::new();
    let mut i: usize = 0;
    while i < log.len()
        invariant a0.wf(), a.wf(), ext(a0, *a), facts_in(a0.ns@, facts@),
        decreases log.len() - i,
    {
        let w = log[i];
        let ghost a1 = *a;
        proof { lemma_facts_ext(a0, a1, facts@); }
        let at = if w.at < a.ns.len() { crate::tv_mx::simp(a, facts, w.at, 16) } else { w.at };
        proof { lemma_ext(a1, a1); lemma_ext_trans(a0, a1, *a); }
        r.push(Wr { at, n: w.n, t: w.t });
        i += 1;
    }
    r
}

/// The log as it may be when the machine comes to the next branch of which nobody knows the side, or the next call or return.
fn peek_raw(img: &Image, g: &Gl, a: &mut Arena, facts: &Vec<Fact>, m: &MS) -> (r: Vec<Wr>)
    requires old(a).wf(), ms_in(old(a).ns@, g.stk, *m), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let mut b = arena_clone(a);
    proof { assert(b.ns@ == a0.ns@); }
    let (k, all) = ahead(img, g, &mut b, facts, m, FAR, ROUND);
    if let Some(m1) = all { *a = b; return m1.log; }
    let mut b = arena_clone(a);
    proof { assert(b.ns@ == a0.ns@); }
    match ahead(img, g, &mut b, facts, m, k, k).1 { Some(m1) => { *a = b; m1.log }, None => m.log.clone() }
}

/// The same, by `placed`.
pub fn peek(img: &Image, g: &Gl, a: &mut Arena, facts: &Vec<Fact>, m: &MS) -> (r: Vec<Wr>)
    requires old(a).wf(), ms_in(old(a).ns@, g.stk, *m), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)),
{
    let ghost a0 = *a;
    let log = peek_raw(img, g, a, facts, m);
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, facts@); }
    let r = placed(a, facts, log);
    proof { lemma_ext_trans(a0, a1, *a); }
    r
}

} // verus!
