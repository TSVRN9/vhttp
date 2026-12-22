//! Untrusted inference of relative certificates (Task 16 F3): `check_cert_rel` re-validates every result, so a bug
//! here costs coverage, never soundness. Callees with a constant absolute bound keep their absolute certificate
//! (`build_cert`: counted loops, facts); every other fn gets constant potentials from a monotone fixpoint over all its
//! blocks at once, with tick income `income_poly`'s constant part at each tick call, tried at `k1 = 1, 2, 4, .., 2^20`;
//! a non-constant charge (an extend's `Elems(src)`) is carried back as a non-constant potential (`fn_lins`) until a
//! tick of exactly that amount pays it (`k1 · Elems(src)`), and refused (`NotConstant`) if it reaches block 0. A cycle (a loop or a recursion) no tick pays grows on every pass and is refused when the
//! pass bound runs out: nothing reads a loop count, and `callee_order` is not consulted (recursion is admitted when
//! certificate validation admits it).
#[allow(unused_imports)]
use crate::check::check_wf;
#[allow(unused_imports)]
use crate::cost::*;
#[allow(unused_imports)]
use crate::cost_check::{atom_eq, check_cert, exec_sym_block, exec_sym_stmts, mono_copy, poly_add, poly_copy, poly_eq, pull_post, term_charge};
#[allow(unused_imports)]
use crate::cost_rel::*;
#[allow(unused_imports)]
use crate::cost_rel_check::{income_poly, revalidate_rel};
use crate::loops::build_cert;
#[allow(unused_imports)]
use crate::syntax::*;
use vstd::prelude::*;

verus! {

/// Why no relative bound.
/// `Unvalidated`: the root's inferred certificate did not re-validate (`revalidate_rel` dropped it).
pub enum RelWhy { UnpaidCycle, NotConstant, NotWf, Unvalidated }

/// The value of a polynomial with no atoms, saturating; `None` if it has an atom.
fn const_of(q: &Poly) -> Option<u64> {
    let mut s: u64 = 0;
    let mut i: usize = 0;
    while i < q.monos.len()
        decreases q.monos.len() - i,
    {
        if q.monos[i].atoms.len() != 0 { return None; }
        s = s.saturating_add(q.monos[i].coef);
        i += 1;
    }
    Some(s)
}

fn const_poly(c: u64) -> Poly {
    let mut ms: Vec<Mono> = Vec::new();
    if c > 0 { ms.push(Mono { coef: c, atoms: Vec::new() }); }
    Poly { monos: ms }
}

fn nones(n: usize) -> (r: Vec<Option<Poly>>)
    ensures r@.len() == n,
{
    let mut r: Vec<Option<Poly>> = Vec::new();
    while r.len() < n
        invariant r@.len() <= n,
        decreases n - r.len(),
    {
        r.push(None);
    }
    r
}

/// The fns whose absolute certificate gives a constant bound, callees first (`n` passes over the fns).
#[verifier::loop_isolation(false)]
fn abs_const(p: &Program) -> (r: (Vec<Option<Poly>>, Vec<Option<Cert>>))
    ensures r.0@.len() == p.fns@.len(), r.1@.len() == p.fns@.len(),
{
    let n = p.fns.len();
    let mut sums = nones(n);
    let mut certs: Vec<Option<Cert>> = Vec::new();
    while certs.len() < n
        invariant certs@.len() <= n,
        decreases n - certs.len(),
    {
        certs.push(None);
    }
    let mut pass: usize = 0;
    while pass < n
        invariant sums@.len() == n, certs@.len() == n, n == p.fns@.len(),
        decreases n - pass,
    {
        let mut changed = false;
        let mut g: usize = 0;
        while g < n
            invariant sums@.len() == n, certs@.len() == n, n == p.fns@.len(),
            decreases n - g,
        {
            let open = match &sums[g] { None => true, Some(_) => false };
            if open && callees_have(p, g, &sums) {
                if let Ok(c) = build_cert(p, g, &sums) {
                    if c.blocks.len() > 0 {
                        let s = poly_copy(&c.blocks[0].pot);
                        if const_of(&s).is_some() {
                            let mut trial = clone_sums(&sums);
                            trial.set(g, Some(s));
                            if check_cert(p, g, &c, &trial) {
                                sums = trial;
                                certs.set(g, Some(c));
                                changed = true;
                            }
                        }
                    }
                }
            }
            g += 1;
        }
        if !changed { break; }
        pass += 1;
    }
    (sums, certs)
}

fn clone_sums(s: &Vec<Option<Poly>>) -> (r: Vec<Option<Poly>>)
    ensures r@.len() == s@.len(),
{
    let mut r: Vec<Option<Poly>> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant i <= s@.len(), r@.len() == i,
        decreases s.len() - i,
    {
        r.push(match &s[i] { Some(q) => Some(poly_copy(q)), None => None });
        i += 1;
    }
    r
}

/// Every callee of fn `g` (other than `g`) has a summary.
#[verifier::loop_isolation(false)]
fn callees_have(p: &Program, g: usize, sums: &Vec<Option<Poly>>) -> bool {
    if g >= p.fns.len() { return false; }
    let mut b: usize = 0;
    while b < p.fns[g].blocks.len()
        decreases p.fns@[g as int].blocks@.len() - b,
    {
        if let Term::Call(Callee::Fn(h), _, _, _) = &p.fns[g].blocks[b].term {
            if *h == g || *h >= sums.len() { return false; }
            if let None = &sums[*h] { return false; }
        }
        b += 1;
    }
    true
}

/// The successors of a terminator.
fn succs(t: &Term) -> Vec<usize> {
    let mut v: Vec<usize> = Vec::new();
    match t {
        Term::Goto(b) => v.push(*b),
        Term::Assert(_, _, b) => v.push(*b),
        Term::Call(_, _, _, b) => v.push(*b),
        Term::Switch(_, ts, o) => {
            v.push(*o);
            let mut j: usize = 0;
            while j < ts.len()
                decreases ts.len() - j,
            {
                v.push(ts[j].1);
                j += 1;
            }
        },
        _ => {},
    }
    v
}

/// `q`'s constant monomials summed (saturating), and its other monomials.
fn split_poly(q: &Poly) -> (u64, Poly) {
    let mut c: u64 = 0;
    let mut ms: Vec<Mono> = Vec::new();
    let mut i: usize = 0;
    while i < q.monos.len()
        decreases q.monos.len() - i,
    {
        if q.monos[i].atoms.len() == 0 { c = c.saturating_add(q.monos[i].coef); } else { ms.push(mono_copy(&q.monos[i])); }
        i += 1;
    }
    (c, Poly { monos: ms })
}

/// `q` less up to `budget` of its monomials `c · a`.
fn pay_lin(q: Poly, a: &Atom, budget: u64) -> Poly {
    let mut left = budget;
    let mut ms: Vec<Mono> = Vec::new();
    let mut i: usize = 0;
    while i < q.monos.len()
        decreases q.monos.len() - i,
    {
        let m = &q.monos[i];
        let hit = m.atoms.len() == 1 && atom_eq(&m.atoms[0], a);
        if hit && m.coef <= left { left = left - m.coef; }
        else if hit { ms.push(Mono { coef: m.coef - left, atoms: mono_copy(m).atoms }); left = 0; }
        else { ms.push(mono_copy(m)); }
        i += 1;
    }
    Poly { monos: ms }
}

/// Block `b`'s tick income at `k1` as `check_rel_block` reads it (`income_poly`, no facts): its constant part, and
/// the atom `a` of a `k1 · a` part.
fn block_income(p: &Program, g: usize, b: usize, k1: u64) -> (u64, Option<Atom>) {
    if g >= p.fns.len() || b >= p.fns[g].blocks.len() { return (0, None); }
    let blk = &p.fns[g].blocks[b];
    // only a tick has an income (`income_poly`), and the state before a terminator is the costly part
    match &blk.term { Term::Call(Callee::Fn(h), _, _, _) if *h < p.fns.len() && matches!(p.fns[*h].mark, Mark::Tick) => {}, _ => return (0, None) }
    let facts: Vec<Fact> = Vec::new();
    let es = exec_sym_stmts(&p.fns[g], &blk.stmts, &facts);
    let inc = income_poly(p, k1, &blk.term, &es, &facts);
    let (c, lin) = split_poly(&inc);
    if lin.monos.len() == 1 && lin.monos[0].atoms.len() == 1 { (c, Some(crate::cost_check::atom_copy(&lin.monos[0].atoms[0]))) } else { (c, None) }
}

/// One pass over block `b` of fn `g` for its non-constant potential (6', Task 16 review I1): its charge's non-constant
/// part and its successors' (which must agree), pulled back to the block's start, less a tick's `k1 · a` income.
#[verifier::loop_isolation(false)]
fn block_lin(p: &Program, g: usize, b: usize, lins: &Vec<Poly>, sums: &Vec<Option<Poly>>, k1: u64) -> Result<Poly, RelWhy> {
    if g >= p.fns.len() || b >= p.fns[g].blocks.len() { return Err(RelWhy::NotWf); }
    let body = &p.fns[g];
    let blk = &body.blocks[b];
    let empty = Poly { monos: Vec::new() };
    match &blk.term { Term::Abort | Term::Return => return Ok(empty), _ => {} }
    let facts: Vec<Fact> = Vec::new();
    let charge = match term_charge(p, &blk.term, sums) { Some(c) => c, None => return Err(RelWhy::NotConstant) };
    let (_, ch) = split_poly(&charge);
    let up_ch = if ch.monos.len() == 0 { empty } else {
        let es = exec_sym_stmts(body, &blk.stmts, &facts);
        match pull_post(&ch, &es, &facts) { Some((up, _)) => up, None => return Err(RelWhy::NotConstant) }
    };
    let ss = succs(&blk.term);
    let mut succ: Option<usize> = None;
    let mut j: usize = 0;
    while j < ss.len()
        decreases ss.len() - j,
    {
        let t = ss[j];
        if t < lins.len() && lins[t].monos.len() > 0 {
            match succ {
                Some(u) => if u < lins.len() && !poly_eq(&lins[u], &lins[t]) { return Err(RelWhy::NotConstant); },
                None => { succ = Some(t); },
            }
        }
        j += 1;
    }
    let total = match succ {
        Some(t) if t < lins.len() => {
            let e = exec_sym_block(body, blk, &facts);
            let up_s = match pull_post(&lins[t], &e, &facts) { Some((up, _)) => up, None => return Err(RelWhy::NotConstant) };
            match poly_add(&up_ch, &up_s) { Some(q) => q, None => return Err(RelWhy::NotConstant) }
        },
        _ => up_ch,
    };
    match block_income(p, g, b, k1) {
        (_, Some(a)) => Ok(pay_lin(total, &a, k1)),
        _ => Ok(total),
    }
}

/// Fn `g`'s non-constant potentials at `k1`: `Err` if they do not settle, or block 0 keeps one (summaries are constant).
#[verifier::loop_isolation(false)]
fn fn_lins(p: &Program, g: usize, sums: &Vec<Option<Poly>>, k1: u64) -> Result<Vec<Poly>, RelWhy> {
    if g >= p.fns.len() { return Err(RelWhy::NotWf); }
    let nb = p.fns[g].blocks.len();
    let mut lins: Vec<Poly> = Vec::new();
    while lins.len() < nb
        decreases nb - lins.len(),
    {
        lins.push(Poly { monos: Vec::new() });
    }
    let bound = nb.saturating_add(1);
    let mut pass: usize = 0;
    while pass < bound
        decreases bound - pass,
    {
        let mut changed = false;
        let mut b: usize = nb;
        while b > 0
            decreases b,
        {
            b -= 1;
            let q = block_lin(p, g, b, &lins, sums, k1)?;
            if b < lins.len() && !poly_eq(&q, &lins[b]) {
                lins.set(b, q);
                changed = true;
            }
        }
        if !changed {
            if lins.len() > 0 && lins[0].monos.len() > 0 { return Err(RelWhy::NotConstant); }
            return Ok(lins);
        }
        pass += 1;
    }
    Err(RelWhy::NotConstant)
}

/// One pass over block `b` of fn `g`: its constant potential from its successors', its charge's constant part and its
/// income's (`fn_lins` carries the rest).
#[verifier::loop_isolation(false)]
fn block_need(p: &Program, g: usize, b: usize, pots: &Vec<Vec<u64>>, sums: &Vec<Option<Poly>>, k1: u64) -> Option<u64> {
    if g >= p.fns.len() || g >= pots.len() || b >= p.fns[g].blocks.len() { return None; }
    let blk = &p.fns[g].blocks[b];
    if let Term::Abort = &blk.term { return Some(0); }
    let k = (blk.stmts.len() as u64).saturating_add(1);
    if let Term::Return = &blk.term { return Some(k); }
    let charge = match term_charge(p, &blk.term, sums) { Some(c) => split_poly(&c).0, None => return None };
    let ss = succs(&blk.term);
    let mut best: u64 = 0;
    let mut j: usize = 0;
    while j < ss.len()
        decreases ss.len() - j,
    {
        let s = ss[j];
        if s < pots[g].len() && pots[g][s] > best { best = pots[g][s]; }
        j += 1;
    }
    let need = k.saturating_add(charge).saturating_add(best);
    let inc = block_income(p, g, b, k1).0;
    Some(if need > inc { need - inc } else { 0 })
}

/// The fixpoint at `k1` for the fns `fixed` leaves open; `None` if it does not settle within the pass bound or a charge
/// is not constant (`NotConstant`).
#[verifier::loop_isolation(false)]
fn fixpoint(p: &Program, fixed: &Vec<Option<Poly>>, k1: u64) -> Result<(Vec<Vec<u64>>, Vec<Vec<Poly>>, Vec<Option<Poly>>), RelWhy> {
    let n = p.fns.len();
    let mut pots: Vec<Vec<u64>> = Vec::new();
    let mut total: usize = 0;
    let mut g: usize = 0;
    while g < n
        decreases n - g,
    {
        let nb = p.fns[g].blocks.len();
        let mut row: Vec<u64> = Vec::new();
        while row.len() < nb
            decreases nb - row.len(),
        {
            row.push(0);
        }
        pots.push(row);
        total = total.saturating_add(nb);
        g += 1;
    }
    let mut sums = clone_sums(fixed);
    if sums.len() != n { return Err(RelWhy::NotWf); }
    let mut g: usize = 0;
    while g < n
        invariant sums@.len() == n,
        decreases n - g,
    {
        let open = match &sums[g] { None => true, Some(_) => false };
        if open { sums.set(g, Some(const_poly(0))); }
        g += 1;
    }
    let bound = total.saturating_add(n).saturating_add(2).saturating_mul(2);
    let mut pass: usize = 0;
    while pass < bound
        decreases bound - pass,
    {
        let mut changed = false;
        let mut g: usize = 0;
        while g < n
            decreases n - g,
        {
            let open = match &fixed[g] { None => true, Some(_) => false };
            if open && g < pots.len() && g < sums.len() {
                let nb = p.fns[g].blocks.len();
                let mut b: usize = nb;
                while b > 0
                    decreases b,
                {
                    b -= 1;
                    match block_need(p, g, b, &pots, &sums, k1) {
                        Some(v) => if g < pots.len() && b < pots[g].len() && v > pots[g][b] {
                            if v == u64::MAX { return Err(RelWhy::UnpaidCycle); }
                            let mut row = pots[g].clone();
                            row.set(b, v);
                            pots.set(g, row);
                            changed = true;
                        },
                        None => return Err(RelWhy::NotConstant),
                    }
                }
                if g < pots.len() && pots[g].len() > 0 { sums.set(g, Some(const_poly(pots[g][0]))); }
            }
            g += 1;
        }
        if !changed {
            let mut lins: Vec<Vec<Poly>> = Vec::new();
            let mut g: usize = 0;
            while g < n
                decreases n - g,
            {
                let open = match &fixed[g] { None => true, Some(_) => false };
                lins.push(if open { fn_lins(p, g, &sums, k1)? } else { Vec::new() });
                g += 1;
            }
            return Ok((pots, lins, sums));
        }
        pass += 1;
    }
    Err(RelWhy::UnpaidCycle)
}

/// Relative certificates for every fn: `Ok((k1, sums, certs))` with each `Some` summary validated (`cert_rel_for`).
#[verifier::loop_isolation(false)]
pub fn analyze_rel(p: &Program) -> (r: Result<(u64, Vec<Option<Poly>>, Vec<Cert>), RelWhy>)
    ensures r matches Ok((k1, sums, certs)) ==> sums@.len() == p.fns@.len() && certs@.len() == p.fns@.len()
        && forall|g: int| 0 <= g < sums@.len() && sums@[g] is Some ==> cert_rel_for(*p, g as nat, certs@[g], sums@, k1 as nat),
{
    if !check_wf(p) { return Err(RelWhy::NotWf); }
    let n = p.fns.len();
    let (fixed, abs_certs) = abs_const(p);
    let mut why = RelWhy::UnpaidCycle;
    let mut k1: u64 = 1;
    let mut tries: usize = 21;
    while tries > 0
        decreases tries,
    {
        match fixpoint(p, &fixed, k1) {
            Ok((pots, lins, sums0)) => {
                let mut certs: Vec<Cert> = Vec::new();
                let mut g: usize = 0;
                while g < n
                    invariant certs@.len() == g, g <= n, n == p.fns@.len(),
                    decreases n - g,
                {
                    let c = match &abs_certs[g] {
                        Some(c) => clone_cert(c),
                        None => {
                            let mut blocks: Vec<BlockCert> = Vec::new();
                            if g < pots.len() {
                                let mut b: usize = 0;
                                while b < pots[g].len()
                                    decreases pots@[g as int]@.len() - b,
                                {
                                    let c = const_poly(pots[g][b]);
                                    let pot = if g < lins.len() && b < lins[g].len() {
                                        match poly_add(&c, &lins[g][b]) { Some(q) => q, None => c }
                                    } else { c };
                                    blocks.push(BlockCert { facts: Vec::new(), pot });
                                    b += 1;
                                }
                            }
                            Cert { blocks }
                        },
                    };
                    certs.push(c);
                    g += 1;
                }
                if sums0.len() == n {
                    let sums = revalidate_rel(p, &certs, sums0, k1);
                    let root = n > 0 && match &sums[0] { Some(_) => true, None => false };
                    if root { return Ok((k1, sums, certs)); }
                    why = RelWhy::Unvalidated;
                }
            },
            Err(RelWhy::NotConstant) => { why = RelWhy::NotConstant; },
            Err(w) => { why = w; },
        }
        k1 = k1.saturating_mul(2);
        tries -= 1;
    }
    Err(why)
}

#[verifier::loop_isolation(false)]
fn clone_cert(c: &Cert) -> Cert {
    let mut blocks: Vec<BlockCert> = Vec::new();
    let mut b: usize = 0;
    while b < c.blocks.len()
        decreases c.blocks.len() - b,
    {
        let mut facts: Vec<Fact> = Vec::new();
        let mut i: usize = 0;
        while i < c.blocks[b].facts.len()
            decreases c.blocks@[b as int].facts@.len() - i,
        {
            facts.push(crate::cost_check::fact_copy(&c.blocks[b].facts[i]));
            i += 1;
        }
        blocks.push(BlockCert { facts, pot: poly_copy(&c.blocks[b].pot) });
        b += 1;
    }
    Cert { blocks }
}

} // verus!
