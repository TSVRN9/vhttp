//! The verified validator for relative certificates (Task 16 F3): hybrid certificates, the absolute ones plus tick
//! income. A block not ending in a tick call is `check_cost_block`'s (an absolute block obligation is a relative one,
//! `lemma_step_rel`); a tick-call block is checked like a `Call(Fn)` block there, its potential raised by a lower
//! bound of the call's income (`income_poly`). `check_cert_rel` ensures `cert_rel_for`.
#[allow(unused_imports)]
use crate::cost::*;
#[allow(unused_imports)]
use crate::cost_check::*;
#[allow(unused_imports)]
use crate::cost_rel::*;
#[allow(unused_imports)]
use crate::cost_sym::*;
#[allow(unused_imports)]
use crate::ct::*;
#[allow(unused_imports)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::syntax::*;
use vstd::prelude::*;

verus! {

/// A one-monomial constant's value.
proof fn lemma_mono_c(r: Poly)
    requires r.monos@.len() == 1, r.monos@[0].atoms@.len() == 0,
        forall|fr: Frame| #[trigger] poly_val(fr, r) == r.monos@[0].coef as nat * atoms_val(fr, r.monos@[0].atoms@),
    ensures forall|fr: Frame| #[trigger] poly_val(fr, r) == poly_c(r), poly_c(r) == r.monos@[0].coef as nat,
{
    assert(r.monos@.drop_first() =~= Seq::<Mono>::empty());
    assert(monos_c(r.monos@.drop_first()) == 0);
    assert forall|fr: Frame| #[trigger] poly_val(fr, r) == poly_c(r) by {
        assert(r.monos@[0].atoms@ =~= Seq::<Atom>::empty());
        assert(atoms_val(fr, r.monos@[0].atoms@) == 1);
    }
}

/// `c · atoms` as a one-monomial polynomial.
fn mono_poly(c: u64, atoms: Vec<Atom>) -> (r: Poly)
    ensures forall|fr: Frame| #[trigger] poly_val(fr, r) == c as nat * atoms_val(fr, atoms@),
        r.monos@.len() == 1, r.monos@[0].coef == c, r.monos@[0].atoms@ == atoms@,
{
    let m = Mono { coef: c, atoms };
    let mut ms: Vec<Mono> = Vec::new();
    ms.push(m);
    let r = Poly { monos: ms };
    proof {
        assert forall|fr: Frame| #[trigger] poly_val(fr, r) == c as nat * atoms_val(fr, m.atoms@) by {
            assert(r.monos@.drop_first() =~= Seq::<Mono>::empty());
            assert(monos_val(fr, r.monos@.drop_first()) == 0);
        }
    }
    r
}

/// A lower bound, at the block's start, of the income of a tick call: `k1 · a` when the amount is a local whose value
/// is exactly `a` at the start (`pull_exact`: 6', `tick(b, src.len() as u64)` reads `Elems(src)`); else `k1 · k` for a
/// constant amount `k >= 1`, else `k1` (a tick is worth at least 1); 0 for any other terminator.
pub fn income_poly(p: &Program, k1: u64, t: &Term, es: &Eff, facts: &Vec<Fact>) -> (r: Poly)
    ensures
        t matches Term::Call(Callee::Fn(g), args, _, _) ==> forall|pre: Frame, post: Frame, s: nat|
            facts_hold(pre, facts@) && #[trigger] eff_sound(eff_view(*es), pre, post, s)
                ==> poly_val(pre, r) <= income(*p, k1 as nat, g as nat, post, args@),
{
    let none = mono_poly(0, Vec::new());
    proof { lemma_mono_c(none); }
    let (g, args) = match t { Term::Call(Callee::Fn(g), args, _, _) => (*g, args), _ => return none };
    if g >= p.fns.len() || !matches!(p.fns[g].mark, Mark::Tick) { return none; }
    if args.len() >= 2 {
        if let Operand::Copy(q) = &args[1] {
            if q.proj.len() == 0 {
                let x = q.local;
                if let Some(img) = pull_exact(&es.rel, facts, &Atom::Val(x, IntTy::U64)) {
                    let ghost gi = img;
                    let mut atoms: Vec<Atom> = Vec::new();
                    atoms.push(img);
                    let r = mono_poly(k1, atoms);
                    proof {
                        let ghost a = args@;
                        assert forall|pre: Frame, post: Frame, s: nat|
                            facts_hold(pre, facts@) && #[trigger] eff_sound(eff_view(*es), pre, post, s)
                                implies poly_val(pre, r) <= income(*p, k1 as nat, g as nat, post, a) by {
                            assert(pull_ctx(es.rel@, facts@, pre, post));
                            let w = atom_val(post, Atom::Val(x, IntTy::U64));
                            assert(w == atom_val(pre, gi));
                            lemma_atoms1(pre, r.monos@[0].atoms@);
                            lemma_read_empty(post, *q);
                            let v = nth(op_vals(post, a), 1);
                            assert(v == eval_op(post, a[1]).0);
                            assert(v == nth(post.locals, x as nat));
                            lemma_uval_bounds(IntTy::U64, as_int(v));
                            assert(w <= tick_amt(as_int(v)));
                            lemma_mul_le_nat(k1 as nat, w, tick_amt(as_int(v)));
                        }
                    }
                    return r;
                }
            }
        }
    }
    let c = if args.len() >= 2 {
        match &args[1] {
            Operand::Const(_, n) => if *n > 0 && *n <= u64::MAX as u128 {
                match k1.checked_mul(*n as u64) { Some(c) => c, None => k1 }
            } else { k1 },
            _ => k1,
        }
    } else { k1 };
    let r = mono_poly(c, Vec::new());
    proof {
        let ghost a = args@;
        lemma_mono_c(r);
        assert forall|pre: Frame, post: Frame, s: nat|
            facts_hold(pre, facts@) && #[trigger] eff_sound(eff_view(*es), pre, post, s)
                implies poly_val(pre, r) <= income(*p, k1 as nat, g as nat, post, a) by {
            let v = nth(op_vals(post, a), 1);
            let amt = tick_amt(as_int(v));
            lemma_mul_ge(k1 as nat, amt);
            if a.len() >= 2 {
                assert(v == eval_op(post, a[1]).0);
                if let Operand::Const(_, n) = a[1] {
                    if n > 0 && n <= u64::MAX as u128 && (k1 as nat) * (n as nat) <= u64::MAX as nat {
                        assert(amt == n as nat);
                    }
                }
            }
        }
    }
    r
}

proof fn lemma_mul_ge(k1: nat, a: nat)
    requires a >= 1,
    ensures k1 <= k1 * a,
{
    vstd::arithmetic::mul::lemma_mul_inequality(1, a as int, k1 as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(k1 as int, a as int);
    assert(1 * (k1 as int) == k1 as int);
}

proof fn lemma_mul_le_nat(k1: nat, a: nat, b: nat)
    requires a <= b,
    ensures k1 * a <= k1 * b,
{
    vstd::arithmetic::mul::lemma_mul_inequality(a as int, b as int, k1 as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(k1 as int, a as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(k1 as int, b as int);
}

pub open spec fn block_rel_checked(p: Program, f: nat, b: nat, c: Cert, sums: Seq<Option<Poly>>, k1: nat) -> bool {
    forall|ls: Seq<FnLab>, fr: Frame| #![trigger plc(p, ls, f, fr), block_rel_ok(p, f, b, c, sums, k1, fr)]
        ok_prog(p, ls) && plc(p, ls, f, fr) && facts_hold(fr, c.blocks@[b as int].facts@) && frame_len_ok(fr)
            ==> block_rel_ok(p, f, b, c, sums, k1, fr)
}

/// A tick-call block's obligation from `check_cost_block`'s premises with the potential raised by the income bound.
proof fn lemma_block_tick(p: Program, ls: Seq<FnLab>, f: nat, b: nat, c: Cert, sums: Seq<Option<Poly>>, k1: nat, fr: Frame,
    upc: Poly, crc: Poly, charge: Poly, inc: Poly, pot2: Poly)
    requires
        ok_prog(p, ls), f < p.fns@.len(), b < p.fns@[f as int].blocks@.len(), plc(p, ls, f, fr),
        facts_hold(fr, c.blocks@[b as int].facts@), frame_len_ok(fr),
        p.fns@[f as int].blocks@[b as int].term matches Term::Call(Callee::Fn(_), _, _, _),
        ({
            let blk = p.fns@[f as int].blocks@[b as int];
            let facts = c.blocks@[b as int].facts@;
            let fr1 = exec_stmts(blk.stmts@, 0, fr).0;
            &&& edges_ok(c, sym_block(p.fns@[f as int], blk, facts), facts, pot2, upc, crc, blk.stmts@.len() + 1)
            &&& poly_val(fr1, charge) + poly_val(fr, crc) <= poly_val(fr, upc)
            &&& charge_covers(p, blk.term, sums, charge, fr1)
            &&& poly_val(fr, pot2) == poly_val(fr, c.blocks@[b as int].pot) + poly_val(fr, inc)
            &&& blk.term matches Term::Call(Callee::Fn(g), args, _, _) && poly_val(fr, inc) <= income(p, k1, g as nat, fr1, args@)
        }),
    ensures block_rel_ok(p, f, b, c, sums, k1, fr),
{
    let blk = p.fns@[f as int].blocks@[b as int];
    let facts = c.blocks@[b as int].facts@;
    let k = blk.stmts@.len();
    let fr1 = exec_stmts(blk.stmts@, 0, fr).0;
    let e = sym_block(p.fns@[f as int], blk, facts);
    let pot = poly_val(fr, c.blocks@[b as int].pot);
    if let Term::Call(Callee::Fn(g), args, dst, next) = blk.term {
        let (cf, wb, _) = call_enter(p, g as nat, fr1, args@);
        let inc = income(p, k1, g as nat, fr1, args@);
        lemma_sym_block_sound(p, ls, f, b, blk, facts, fr);
        assert forall|out: Frame, n: nat| frame_len_ok(out) && n <= poly_val(cf, sums[g as int].unwrap())
            implies #[trigger] call_out_ok(c, next as nat, pot + inc, k, fr1, wb, dst, out, n) by {
            let post = call_leave(fr1, out, wb, dst).0;
            assert(eff_sound(e, fr, post, next as nat));
            assert(e.edge[0] == (next, carry(e.rel, facts)));
            lemma_edge_taken(c, e, facts, pot2, upc, crc, k + 1, fr, post, next, 0, poly_val(fr1, charge));
        }
    }
}

/// `check_rel_block`'s claim for a tick-call block, from the exec checks' ensures.
proof fn lemma_tick_checked(p: Program, f: nat, b: nat, c: Cert, sums: Seq<Option<Poly>>, k1: nat, upc: Poly, crc: Poly, charge: Poly,
    inc: Poly, pot2: Poly)
    requires
        f < p.fns@.len(), b < p.fns@[f as int].blocks@.len(), c.blocks@.len() == p.fns@[f as int].blocks@.len(),
        p.fns@[f as int].blocks@[b as int].term matches Term::Call(Callee::Fn(_), _, _, _),
        ({
            let blk = p.fns@[f as int].blocks@[b as int];
            let facts = c.blocks@[b as int].facts@;
            let es = sym_stmts(p.fns@[f as int], blk.stmts@, facts);
            &&& forall|pre: Frame, post: Frame, s: nat| facts_hold(pre, facts) && #[trigger] eff_sound(es, pre, post, s)
                    ==> poly_val(post, charge) + poly_val(pre, crc) <= poly_val(pre, upc)
            &&& forall|fr: Frame| #[trigger] charge_covers(p, blk.term, sums, charge, fr)
            &&& blk.term matches Term::Call(Callee::Fn(g), args, _, _) ==> forall|pre: Frame, post: Frame, s: nat|
                    facts_hold(pre, facts) && #[trigger] eff_sound(es, pre, post, s) ==> poly_val(pre, inc) <= income(p, k1, g as nat, post, args@)
            &&& forall|fr: Frame| #[trigger] poly_val(fr, pot2) == poly_val(fr, c.blocks@[b as int].pot) + poly_val(fr, inc)
            &&& edges_ok(c, sym_block(p.fns@[f as int], blk, facts), facts, pot2, upc, crc, blk.stmts@.len() + 1)
        }),
    ensures block_rel_checked(p, f, b, c, sums, k1),
{
    let blk = p.fns@[f as int].blocks@[b as int];
    let facts = c.blocks@[b as int].facts@;
    assert forall|ls: Seq<FnLab>, fr: Frame| #![trigger plc(p, ls, f, fr), block_rel_ok(p, f, b, c, sums, k1, fr)]
        ok_prog(p, ls) && plc(p, ls, f, fr) && facts_hold(fr, facts) && frame_len_ok(fr)
            implies block_rel_ok(p, f, b, c, sums, k1, fr) by {
        lemma_sym_stmts_sound(p, ls, f, b, blk, facts, fr);
        let fr1 = exec_stmts(blk.stmts@, 0, fr).0;
        assert(eff_sound(sym_stmts(p.fns@[f as int], blk.stmts@, facts), fr, fr1, 0));
        assert(charge_covers(p, blk.term, sums, charge, fr1));
        if let Term::Call(Callee::Fn(g), args, _, _) = blk.term {
            assert(poly_val(fr, inc) <= income(p, k1, g as nat, fr1, args@));
        }
        lemma_block_tick(p, ls, f, b, c, sums, k1, fr, upc, crc, charge, inc, pot2);
    }
}

/// `check_cost_block` with tick income: `r ==> block_rel_checked`.
pub fn check_rel_block(p: &Program, f: usize, b: usize, c: &Cert, sums: &Vec<Option<Poly>>, k1: u64) -> (r: bool)
    ensures r ==> block_rel_checked(*p, f as nat, b as nat, *c, sums@, k1 as nat),
{
    if f >= p.fns.len() { return false; }
    let body = &p.fns[f];
    if b >= body.blocks.len() || c.blocks.len() != body.blocks.len() { return false; }
    let blk = &body.blocks[b];
    let g = match &blk.term {
        Term::Call(Callee::Fn(g), _, _, _) => if *g < p.fns.len() && matches!(p.fns[*g].mark, Mark::Tick) { Some(*g) } else { None },
        _ => None,
    };
    if g.is_none() {
        if !check_cost_block(p, f, b, c, sums) { return false; }
        proof {
            assert forall|ls: Seq<FnLab>, fr: Frame| #![trigger plc(*p, ls, f as nat, fr), block_rel_ok(*p, f as nat, b as nat, *c, sums@, k1 as nat, fr)]
                ok_prog(*p, ls) && plc(*p, ls, f as nat, fr) && facts_hold(fr, c.blocks@[b as int].facts@) && frame_len_ok(fr)
                    implies block_rel_ok(*p, f as nat, b as nat, *c, sums@, k1 as nat, fr) by {
                assert(block_step_ok(*p, f as nat, b as nat, *c, sums@, fr));
                lemma_step_rel(*p, f as nat, b as nat, *c, sums@, k1 as nat, fr);
            }
        }
        return true;
    }
    let facts = &c.blocks[b].facts;
    let pot = &c.blocks[b].pot;
    let k = blk.stmts.len() as u64;
    if k == u64::MAX { return false; }
    let e = exec_sym_block(body, blk, facts);
    let es = exec_sym_stmts(body, &blk.stmts, facts);
    let charge = match term_charge(p, &blk.term, sums) { Some(x) => x, None => return false };
    let (upc, crc) = match pull_post(&charge, &es, facts) { Some(x) => x, None => return false };
    let inc = income_poly(p, k1, &blk.term, &es, facts);
    let pot2 = match poly_add(pot, &inc) { Some(x) => x, None => return false };
    if !check_edges(c, &e, facts, &pot2, &upc, &crc, k + 1) { return false; }
    proof { lemma_tick_checked(*p, f as nat, b as nat, *c, sums@, k1 as nat, upc, crc, charge, inc, pot2); }
    true
}

/// A relative certificate's `true` is `cert_rel_for`.
pub fn check_cert_rel(p: &Program, f: usize, c: &Cert, sums: &Vec<Option<Poly>>, k1: u64) -> (r: bool)
    ensures r ==> cert_rel_for(*p, f as nat, *c, sums@, k1 as nat),
{
    if f >= p.fns.len() || f >= sums.len() || c.blocks.len() != p.fns[f].blocks.len() || c.blocks.len() == 0 { return false; }
    if c.blocks[0].facts.len() != 0 { return false; }
    match &sums[f] {
        Some(s) => if !poly_eq(s, &c.blocks[0].pot) { return false; },
        None => return false,
    }
    let mut b: usize = 0;
    while b < c.blocks.len()
        invariant
            b <= c.blocks@.len(), c.blocks@.len() == p.fns@[f as int].blocks@.len(), f < p.fns@.len(), f < sums@.len(),
            c.blocks@.len() > 0, c.blocks@[0].facts@.len() == 0, sums@[f as int] is Some,
            poly_same(sums@[f as int].unwrap(), c.blocks@[0].pot),
            forall|i: nat| i < b ==> #[trigger] block_rel_checked(*p, f as nat, i, *c, sums@, k1 as nat),
        decreases c.blocks.len() - b,
    {
        if !poly_canonical(&c.blocks[b].pot) || !check_rel_block(p, f, b, c, sums, k1) { return false; }
        b += 1;
    }
    proof {
        let (pp, ff, cc, ss, kk) = (*p, f as nat, *c, sums@, k1 as nat);
        assert forall|ls: Seq<FnLab>, i: nat, fr: Frame| #![trigger plc(pp, ls, ff, fr), block_rel_ok(pp, ff, i, cc, ss, kk, fr)]
            i < cc.blocks@.len() && ok_prog(pp, ls) && plc(pp, ls, ff, fr)
                && facts_hold(fr, cc.blocks@[i as int].facts@) && frame_len_ok(fr)
                implies block_rel_ok(pp, ff, i, cc, ss, kk, fr) by {
            assert(block_rel_checked(pp, ff, i, cc, ss, kk));
        }
    }
    true
}

/// `revalidate` for relative certificates: drops every summary whose certificate no longer validates, until stable.
pub fn revalidate_rel(p: &Program, certs: &Vec<Cert>, sums: Vec<Option<Poly>>, k1: u64) -> (r: Vec<Option<Poly>>)
    requires certs@.len() == p.fns@.len(), sums@.len() == p.fns@.len(),
    ensures r@.len() == p.fns@.len(),
        forall|g: int| 0 <= g < r@.len() && r@[g] is Some ==> cert_rel_for(*p, g as nat, certs@[g], r@, k1 as nat),
{
    let n = p.fns.len();
    let mut sums = sums;
    let mut pass: usize = n;
    while pass > 0
        invariant sums@.len() == n, n == p.fns@.len(), certs@.len() == n,
        decreases pass,
    {
        let mut changed = false;
        let mut g: usize = 0;
        while g < n
            invariant
                g <= n, sums@.len() == n, n == p.fns@.len(), certs@.len() == n,
                !changed ==> forall|j: int| 0 <= j < g && sums@[j] is Some ==> cert_rel_for(*p, j as nat, certs@[j], sums@, k1 as nat),
            decreases n - g,
        {
            let some = match &sums[g] { Some(_) => true, None => false };
            if some && !check_cert_rel(p, g, &certs[g], &sums, k1) {
                sums.set(g, None);
                changed = true;
            }
            g += 1;
        }
        if !changed { return sums; }
        pass -= 1;
    }
    let mut r: Vec<Option<Poly>> = Vec::new();
    while r.len() < n
        invariant r@.len() <= n, forall|g: int| 0 <= g < r@.len() ==> r@[g] is None,
        decreases n - r.len(),
    {
        r.push(None);
    }
    r
}

} // verus!
