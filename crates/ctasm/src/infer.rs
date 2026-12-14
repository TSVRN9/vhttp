//! Inference (docs/design/ct-asm.md §6.3, §8, §9): the worklist fixpoint that builds a root's certificate, with
//! context-sensitive call re-analysis, loop widening and an explicit fuel. Unproved beyond termination and memory
//! safety: `judge::check_cert` validates whatever it returns. `Err` names the pc and the rule that failed, or fuel.
//!
//! The certificate is a set of entries per pc. A state reaching a pc is dropped if an entry is above it
//! (`le_x`: this is the memo of §8, keyed by callee pc and entry state, since the return address sits in the
//! state), else joined into an entry whose return addresses it keeps (`infer_call::ctx_ok`), else it opens a new
//! entry, each state first put in normal form (`infer_norm::norm_x`: claims grow as 2^k over k stores otherwise). An
//! entry joined a 4th time widens. Recursion grows `rsp` without bound and hits `MAX_STACK`.
use crate::decode::decode;
use crate::elf::Image;
use crate::infer_call::*;
use crate::infer_norm::norm_x;
use crate::post_x::{post_x, ranges_ok_x};
use crate::seed::Seed;
use crate::taint::*;
use crate::taint_ops::{clone_state, join_x, le_x};
use ctmir::pipeline::cat;
use vstd::prelude::*;

verus! {

fn hex(v: u64) -> (r: Vec<u8>) {
    let mut r: Vec<u8> = Vec::new();
    let mut k: u64 = 0;
    while k < 16
        invariant k <= 16,
        decreases 16 - k,
    {
        let n = ((v >> (60 - 4 * k)) & 15) as u8;
        r.push(if n < 10 { b'0' + n } else if n < 16 { b'a' + (n - 10) } else { b'?' });
        k += 1;
    }
    r
}

fn fail(msg: &[u8], pc: u64) -> (r: Vec<u8>) {
    cat(&cat(msg, b" at pc 0x"), &hex(pc))
}

pub fn lower_bound(at: &Vec<(u64, AbsState)>, pc: u64) -> (r: usize)
    ensures r <= at.len(),
{
    let mut lo = 0;
    let mut hi = at.len();
    while lo < hi
        invariant lo <= hi, hi <= at.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if at[mid].0 < pc { lo = mid + 1; } else { hi = mid; }
    }
    lo
}

/// The instruction at image offset `pc` and its length.
fn fetch(img: &Image, pc: u64) -> (r: Option<(crate::isa::Instr, usize)>) {
    let mut k = 0;
    while k < img.segs.len()
        invariant k <= img.segs.len(),
        decreases img.segs.len() - k,
    {
        let s = &img.segs[k];
        if s.vaddr <= pc && pc - s.vaddr < s.data.len() as u64 {
            return decode(&s.data, s.vaddr, (pc - s.vaddr) as usize);
        }
        k += 1;
    }
    None
}

/// Record `s` at `pc`: covered, joined into an entry, or a new entry; the changed entry is queued.
fn absorb(at: &mut Vec<(u64, AbsState)>, work: &mut Vec<(u64, AbsState)>, pc: u64, s: AbsState) {
    let s = crate::infer_norm::points_x(norm_x(s));
    let lb = lower_bound(at, pc);
    let mut k = lb;
    while k < at.len() && at[k].0 == pc
        invariant lb <= k <= at.len(),
        decreases at.len() - k,
    {
        if le_x(&s, &at[k].1) { return; }
        k += 1;
    }
    let end = k;
    k = lb;
    while k < end
        invariant k <= end <= at.len(),
        decreases end - k,
    {
        if wf_x(&at[k].1) && wf_x(&s) {
            let d = at[k].1.depth;
            let mut j = join_x(&at[k].1, &s, d >= 3);
            if ctx_ok(&at[k].1, &s, &j) {
                j = norm_x(j);
                j.depth = if d < u64::MAX { d + 1 } else { d };
                let c = clone_state(&j);
                at.set(k, (pc, j));
                work.push((pc, c));
                return;
            }
        }
        k += 1;
    }
    let mut s = s;
    s.depth = 0;
    let c = clone_state(&s);
    at.insert(end, (pc, s));
    work.push((pc, c));
}

/// One pass at stack depth `d`: the entries and the stack they need, and the fuel left.
fn run(img: &Image, sym: u64, seed: &Seed, fuel: u64, d: u64) -> (r: Result<(Vec<(u64, AbsState)>, u64, u64), Vec<u8>>) {
    let s0 = seed_state_x(seed);
    let mut at: Vec<(u64, AbsState)> = Vec::new();
    let mut work: Vec<(u64, AbsState)> = Vec::new();
    at.push((sym, clone_state(&s0)));
    work.push((sym, s0));
    let mut fuel = fuel;
    let mut need: u64 = 0;
    while work.len() > 0
        invariant true,
        decreases fuel,
    {
        if fuel == 0 { return Err(cat(b"fuel", b"")); }
        fuel -= 1;
        let (pc, s) = match work.pop() { Some(p) => p, None => { return Err(cat(b"ctasm: empty worklist", b"")); } };
        if !wf_x(&s) || !ranges_ok_x(&s) { return Err(fail(b"ctasm: ill-formed state", pc)); }
        if too_deep(&s) { return Err(fail(b"ctasm: recursion or stack bound", pc)); }
        need = stack_need(&s, need);
        let (i, n) = match fetch(img, pc) { Some(p) => p, None => { return Err(fail(b"ctasm: undecodable", pc)); } };
        if n as u64 > u64::MAX - pc { return Err(fail(b"ctasm: pc overflow", pc)); }
        let mut succ = match post_x(img, seed, d, i, pc, n as u64, &s) {
            Some(v) => v,
            None => { return Err(fail(b"ctasm: rule fails", pc)); },
        };
        while succ.len() > 0
            invariant true,
            decreases succ.len(),
        {
            match succ.pop() { Some((p2, s2)) => absorb(&mut at, &mut work, p2, s2), None => {} }
        }
    }
    Ok((at, need, fuel))
}

pub fn infer(img: &Image, sym: u64, seed: &Seed, fuel: u64) -> (r: Result<Cert, Vec<u8>>) {
    // pass 1 at the stack bound finds the depth `d` the root needs, pass 2 re-derives the entries at exactly `d`
    let (_, need, left) = match run(img, sym, seed, fuel, MAX_STACK as u64 + 128) { Ok(x) => x, Err(e) => { return Err(e); } };
    match run(img, sym, seed, left, need) {
        Ok((at, need2, _)) => Ok(Cert { at, depth: if need2 > need { need2 } else { need } }),
        Err(e) => Err(e),
    }
}

} // verus!
