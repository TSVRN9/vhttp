//! Inference's premise pruning for gdom edges (docs/design/ct-asm.md §17.4, INF-2): an edge's `Pre` windows and frame
//! equality of a variable that no other premise names only carry its own window across the step, which its `Post`
//! window already states, yet each costs a Fourier-Motzkin elimination per edge. In a callee every caller frame's slot brings four window rows
//! and a frame equality, so most of an edge's premises are these. Untrusted: a skipped premise is one the witness does
//! not use, and `gcert_x` checks the witness against the whole premise list.
use crate::gdom::*;
use crate::rel::Var;
use crate::taint::*;
use crate::taint_ops::{eq_kind, slot_at_x};
use vstd::prelude::*;

verus! {

fn vkey(v: Var) -> (u8, i128) {
    match v {
        Var::G(r) => (0, crate::infer_call::gx(r) as i128),
        Var::S(o) => (1, o),
        Var::L(k) => (2, k as i128),
    }
}

fn base(x: EV) -> Var { match x { EV::Pre(v) => v, EV::Post(v) => v } }

fn is_live(live: &Vec<(u8, i128)>, k: (u8, i128)) -> bool {
    let mut i = 0;
    while i < live.len()
        invariant i <= live.len(),
        decreases live.len() - i,
    {
        if live[i].0 == k.0 && live[i].1 == k.1 { return true; }
        i += 1;
    }
    false
}

fn add_all(live: &mut Vec<(u8, i128)>, ts: &Vec<(EV, i128)>) {
    let mut i = 0;
    while i < ts.len()
        invariant i <= ts.len(),
        decreases ts.len() - i,
    {
        let k = vkey(base(ts[i].0));
        if !is_live(live, k) { live.push(k); }
        i += 1;
    }
}

fn all_dead(live: &Vec<(u8, i128)>, ts: &Vec<(EV, i128)>) -> bool {
    let mut i = 0;
    while i < ts.len()
        invariant i <= ts.len(),
        decreases ts.len() - i,
    {
        if is_live(live, vkey(base(ts[i].0))) { return false; }
        i += 1;
    }
    true
}

fn same_val(x: AbsVal, y: AbsVal) -> bool {
    let lt = match (x.range.lt, y.range.lt) {
        (None, None) => true,
        (Some((s, c)), Some((t, d))) => c == d && match (s, t) { (Sym::ViewLen(i), Sym::ViewLen(j)) => i == j },
        _ => false,
    };
    eq_kind(x.kind, y.kind) && x.range.lo == y.range.lo && x.range.hi == y.range.hi && lt
}

/// `v` has the same window in `a` as in `b`: its `Post` window then says what its `Pre` window and frame equality do.
fn same_win(a: &AbsState, b: &AbsState, v: Var) -> bool {
    match v {
        Var::G(r) => {
            let k = crate::infer_call::gx(r);
            k < a.gpr.len() && k < b.gpr.len() && same_val(a.gpr[k], b.gpr[k])
        },
        Var::S(o) => match (slot_at_x(&a.stk, o), slot_at_x(&b.stk, o)) {
            (Some(x), Some(y)) => same_val(x, y),
            (None, None) => true,
            _ => false,
        },
        Var::L(k) => {
            let k = k as usize;
            if k < a.lens.len() && k < b.lens.len() { a.lens[k].0 == b.lens[k].0 && a.lens[k].1 == b.lens[k].1 } else { k >= a.lens.len() && k >= b.lens.len() }
        },
    }
}

/// Every variable of `ts` is a key of `live`, or else has a different window in `a` and `b` (then made live).
fn wins_differ(live: &mut Vec<(u8, i128)>, a: &AbsState, b: &AbsState, ts: &Vec<(EV, i128)>) {
    let mut i = 0;
    while i < ts.len()
        invariant i <= ts.len(),
        decreases ts.len() - i,
    {
        let v = base(ts[i].0);
        let k = vkey(v);
        if !is_live(live, k) && !same_win(a, b, v) { live.push(k); }
        i += 1;
    }
}

/// Every term is over `Pre`: a window of the state before the step.
fn all_pre(ts: &Vec<(EV, i128)>) -> bool {
    let mut i = 0;
    while i < ts.len()
        invariant i <= ts.len(),
        decreases ts.len() - i,
    {
        match ts[i].0 { EV::Post(_) => { return false; }, EV::Pre(_) => {} }
        i += 1;
    }
    true
}

/// `Post(v) = Pre(v)`, either orientation: a frame equality.
fn frame_eq(f: &LFX) -> bool {
    if f.ts.len() != 2 || f.c != 0 { return false; }
    let (x, a) = f.ts[0];
    let (y, b) = f.ts[1];
    let same = match (x, y) {
        (EV::Post(v), EV::Pre(w)) => { let (p, q) = (vkey(v), vkey(w)); p.0 == q.0 && p.1 == q.1 },
        (EV::Pre(v), EV::Post(w)) => { let (p, q) = (vkey(v), vkey(w)); p.0 == q.0 && p.1 == q.1 },
        _ => false,
    };
    same && ((a == 1 && b == -1) || (a == -1 && b == 1))
}

/// The inequality and equality premises to skip: the `Pre` windows (`p.pi[blo..bhi)`, `p_bound`'s) and frame
/// equalities of variables named by no other premise, by no congruence and not by `d` (the edge's `!=` form, which j2
/// bounds), and whose window `a` and `b` give alike. Their `Post` windows stay: a target entry's fact may name the variable, and its witness reads them. With
/// the `Pre` side gone, no `Pre` variable of theirs is left to eliminate, which is the work saved.
pub fn prune(p: &PremX, a: &AbsState, b: &AbsState, blo: usize, bhi: usize, d: &Option<Vec<(EV, i128)>>) -> (r: (Vec<bool>, Vec<bool>)) {
    let mut live: Vec<(u8, i128)> = Vec::new();
    let mut k = 0;
    while k < p.pi.len()
        invariant k <= p.pi.len(),
        decreases p.pi.len() - k,
    {
        if k < blo || k >= bhi { add_all(&mut live, &p.pi[k].ts); }
        k += 1;
    }
    let mut k = 0;
    while k < p.pe.len()
        invariant k <= p.pe.len(),
        decreases p.pe.len() - k,
    {
        if !frame_eq(&p.pe[k]) { add_all(&mut live, &p.pe[k].ts); }
        k += 1;
    }
    let mut k = 0;
    while k < p.pc.len()
        invariant k <= p.pc.len(),
        decreases p.pc.len() - k,
    {
        add_all(&mut live, &p.pc[k].ts);
        k += 1;
    }
    match d { Some(x) => add_all(&mut live, x), None => {} }
    // a variable whose window the step changes keeps its `Pre` window and frame equality: they may be tighter
    let mut k = blo;
    while k < bhi && k < p.pi.len()
        invariant blo <= k,
        decreases p.pi.len() - k,
    {
        wins_differ(&mut live, a, b, &p.pi[k].ts);
        k += 1;
    }
    // a window over several variables (a length plus an offset) keeps them together: close `live` over the windows
    let mut changed = true;
    let mut round: usize = 0;
    while changed && round < p.pi.len()
        invariant round <= p.pi.len(),
        decreases p.pi.len() - round,
    {
        changed = false;
        round += 1;
        let mut k = blo;
        while k < bhi && k < p.pi.len()
            invariant blo <= k,
            decreases p.pi.len() - k,
        {
            if !all_dead(&live, &p.pi[k].ts) {
                let n0 = live.len();
                add_all(&mut live, &p.pi[k].ts);
                if live.len() != n0 { changed = true; }
            }
            k += 1;
        }
    }
    let mut si: Vec<bool> = Vec::new();
    let mut k = 0;
    while k < p.pi.len()
        invariant k <= p.pi.len(),
        decreases p.pi.len() - k,
    {
        si.push(blo <= k && k < bhi && all_pre(&p.pi[k].ts) && all_dead(&live, &p.pi[k].ts));
        k += 1;
    }
    let mut se: Vec<bool> = Vec::new();
    let mut k = 0;
    while k < p.pe.len()
        invariant k <= p.pe.len(),
        decreases p.pe.len() - k,
    {
        se.push(frame_eq(&p.pe[k]) && all_dead(&live, &p.pe[k].ts));
        k += 1;
    }
    (si, se)
}

} // verus!
