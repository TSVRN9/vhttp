//! Labels of one run: raw copies and statements.
#[allow(unused_imports)]
use crate::leak_ca::*;
#[allow(unused_imports)]
use crate::leak_cm::*;
#[allow(unused_imports)]
use crate::leak_cp::*;
#[allow(unused_imports)]
use crate::leak_cr::*;
#[allow(unused_imports)]
use crate::leak_ct::*;
#[allow(unused_imports)]
use crate::leak_cv::*;
#[allow(unused_imports)]
use crate::leak_cw::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::store_to;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rval::*;
#[cfg(verus_keep_ghost)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{layout, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ raw copies

/// A pointer's word around offset `x` of a region.
proof fn lemma_cat_word(r: Reg, x: int, d: Pd, j: u8)
    requires
        wf(r.cells@),
        r.rep ==> r.cells@.len() > 0,
        cat(r, x) == Cell::P(d, j),
    ensures
        j < 8,
        forall|h: int| 0 <= h < 8 ==> (#[trigger] cat(r, x - j + h)) == Cell::P(d, h as u8),
{
    let (l, i, z) = (r.cells@, pos(r, x), r.cells@.len() as int);
    assert(l[i] == Cell::P(d, j));
    assert(whole(l, i));
    assert forall|h: int| 0 <= h < 8 implies (#[trigger] cat(r, x - j + h)) == Cell::P(d, h as u8) by {
        assert(l[i - j + h] == Cell::P(d, h as u8));
        if r.rep { lemma_rep_at(x, h - j, z); assert(x + (h - j) == x - j + h); }
    }
}

/// The cells of a raw copy may go where they go.
proof fn lemma_mv_cto(c: Cert, d1: Pd, d2: Pd, z: nat, lim: Option<nat>, s: int, q: int, n: nat)
    requires
        regs_ok(c),
        d1.reg < c.regs@.len() && d2.reg < c.regs@.len(),
        mv_ok(c, d1, d2, z, lim),
        pin(d1, s) && pin(d2, q),
        roomy(reg_of(c, d1.reg as nat), s, n * z) && roomy(reg_of(c, d2.reg as nat), q, n * z),
        lim matches Some(k) ==> n * z <= k,
    ensures
        cto(mend(cut(reg_of(c, d1.reg as nat), s, n * z)), cut(reg_of(c, d2.reg as nat), q, n * z)),
{
    let (r1, r2) = (reg_of(c, d1.reg as nat), reg_of(c, d2.reg as nat));
    let w = n * z;
    let (v, k) = (cut(r1, s, w), cut(r2, q, w));
    assert(reg_ok(c, c.regs@[d1.reg as int]) && reg_ok(c, c.regs@[d2.reg as int]));
    if z == 0 { assert(w == 0) by (nonlinear_arith) requires w == n * z, z == 0; } else {
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n as int, z as int);
        assert forall|i: int| 0 <= i < w implies cto1(#[trigger] mend(v)[i], k[i]) && (isn(mend(v)[i]) || whole(k, i)) by {
            assert(mv1(r1, r2, s, q, i, z));
            let (a, b) = (v[i], k[i]);
            assert(a == cat(r1, s + i) && b == cat(r2, q + i));
            if let Cell::P(d, j) = a {
                lemma_cat_word(r1, s + i, d, j);
                if !(b is S) {
                    lemma_rep_block(i, j as int, z as int, w as int);
                    assert(whole(v, i)) by { assert forall|h: int| 0 <= h < 8 implies (#[trigger] v[i - j + h]) == Cell::P(d, h as u8) by { assert(cat(r1, s + i - j + h) == Cell::P(d, h as u8)); } }
                    if let Cell::P(e, g) = b {
                        lemma_cat_word(r2, q + i, e, g);
                        assert(g == j);
                        assert(whole(k, i)) by { assert forall|h: int| 0 <= h < 8 implies (#[trigger] k[i - j + h]) == Cell::P(e, h as u8) by { assert(cat(r2, q + i - j + h) == Cell::P(e, h as u8)); } }
                    }
                }
            } else { assert(whole(v, i)); }
        }
    }
}

/// **A raw copy** of `n` values.
pub proof fn lemma_mv(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, d1: Pd, d2: Pd, p: PV, q: PV, t: Ty, n: nat, ap: bool, lim: Option<nat>)
    requires
        regs_ok(c),
        mok(c, rm, mem),
        !e.strict,
        ptok(c, rm, mem, d1, p),
        ptok(c, rm, mem, d2, q),
        szal(m, t) matches Some((z, _)) && mv_ok(c, d1, d2, z, lim) && (lim matches Some(k) ==> n * z <= k),
    ensures
        copy_mem(m, e, mem, t, p, q, n, ap) matches Ok(m2) ==> kpt(c, rm, mem, m2),
        move_to(labs(c, rm, mem), mem, p, q, n * szal(m, t)->Some_0.0),
{
    let (z, al) = szal(m, t)->Some_0;
    let w = n * z;
    if w > 0 && target(mem, p, w) is Some && target(mem, q, w) is Some {
        lemma_at(c, rm, mem, d1, p, w);
        lemma_at(c, rm, mem, d2, q, w);
        let (r1, r2) = (reg_of(c, d1.reg as nat), reg_of(c, d2.reg as nat));
        let ((i, o), (_, o2)) = (target(mem, p, w)->Some_0, target(mem, q, w)->Some_0);
        let (s1, s2) = (pos(r1, o as int), pos(r2, o2 as int));
        let v = cut(r1, s1, w);
        let bs = mem.objs[i as int].bytes.subrange(o as int, (o + w) as int);
        lemma_mv_cto(c, d1, d2, z, lim, s1, s2, n);
        lemma_mended(c, rm, mem, v, bs);
        lemma_write1(c, rm, mem, d2, q, mend(v), bs, al);
        lemma_mend(v);
        lemma_jup_cls(v, mend(v));
        lemma_lle_trans(clss(v), clss(mend(v)), cl_at(labs(c, rm, mem), mem, q, w));
    }
}

// ------------------------------------------------------------------ objects made and ended

/// The end of an object.
pub proof fn lemma_dead(c: Cert, rm: Rm, mem: Mem, id: nat)
    requires
        mok(c, rm, mem),
    ensures
        kpt(c, rm, mem, kill(mem, id)),
{
    let b = kill(mem, id);
    assert forall|k: int| 0 <= k < rm.len() implies ook(c, rm, b, reg_of(c, #[trigger] rm[k]), b.objs[k]) by {
        assert(ook(c, rm, mem, reg_of(c, rm[k]), mem.objs[k]));
        lemma_raw_later(c, rm, rm, mem, b, cut(reg_of(c, rm[k]), 0, mem.objs[k].size), mem.objs[k].bytes);
    }
    assert(labs(c, rm, b) =~= labs(c, rm, mem));
}

/// The end of the locals.
pub proof fn lemma_dead_all(c: Cert, rm: Rm, mem: Mem, ids: Seq<nat>, n: nat)
    requires
        mok(c, rm, mem),
    ensures
        kpt(c, rm, mem, kill_all(mem, ids, n)),
    decreases n,
{
    if n == 0 || n > ids.len() { } else {
        lemma_dead_all(c, rm, mem, ids, (n - 1) as nat);
        lemma_dead(c, rm, kill_all(mem, ids, (n - 1) as nat), ids[n - 1]);
    }
}

/// An object made: its region is chosen for it.
pub proof fn lemma_made(c: Cert, rm: Rm, mem: Mem, a: Option<nat>, n: nat, al: nat, kd: OKind, bs: Seq<AB>, g: nat)
    requires
        mok(c, rm, mem),
        g < c.regs@.len(),
        !reg_of(c, g).rep ==> n == reg_of(c, g).cells@.len(),
        raw(c, rm, mem, cut(reg_of(c, g), 0, n), bs),
    ensures
        new_obj(mem, a, n, al, kd, bs) matches Ok((id, m1)) ==> {
            &&& id == rm.len() && mok(c, rm.push(g), m1) && placed(mem, m1)
            &&& labs(c, rm.push(g), m1) == labs(c, rm, mem).push(clss(cut(reg_of(c, g), 0, n)))
        },
{
    if let Ok((id, b)) = new_obj(mem, a, n, al, kd, bs) {
        let rn = rm.push(g);
        assert(rm.is_prefix_of(rn));
        assert(placed(mem, b));
        lemma_raw_later(c, rm, rn, mem, b, cut(reg_of(c, g), 0, n), bs);
        assert forall|k: int| 0 <= k < rn.len() implies (#[trigger] rn[k]) < c.regs@.len() && ook(c, rn, b, reg_of(c, rn[k]), b.objs[k]) by {
            if k < rm.len() {
                assert(rn[k] == rm[k]);
                assert(ook(c, rm, mem, reg_of(c, rm[k]), mem.objs[k]));
                lemma_raw_later(c, rm, rn, mem, b, cut(reg_of(c, rm[k]), 0, mem.objs[k].size), mem.objs[k].bytes);
            }
        }
        assert(labs(c, rn, b) =~= labs(c, rm, mem).push(clss(cut(reg_of(c, g), 0, n))));
    }
}

// ------------------------------------------------------------------ statements

/// A statement's memory: as the certificate says, and every object where it was.
pub open spec fn aft(c: Cert, rm: Rm, rn: Rm, m: MirCrate, e: EEnv, a: Mem, b: Mem, fr: EFr, ls: Seq<usize>) -> bool { here(c, rn, m, e, b, fr, ls) && rm.is_prefix_of(rn) && placed(a, b) }

proof fn lemma_kpt_aft(c: Cert, rm: Rm, m: MirCrate, e: EEnv, a: Mem, b: Mem, fr: EFr, ls: Seq<usize>)
    requires
        here(c, rm, m, e, a, fr, ls),
        kpt(c, rm, a, b),
    ensures
        aft(c, rm, rm, m, e, a, b, fr, ls),
{
}

proof fn lemma_aassign(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, p: Place, rv: Rvalue)
    requires
        here(c, rm, m, e, mem, fr, ls),
        astmt(c, m, b, ls, StatementKind::Assign(p, rv)),
    ensures
        assign_to(m, e, labs(c, rm, mem), b, mem, fr, p, rv),
        assign(m, e, b, mem, fr, p, rv) matches Ok(m2) ==> kpt(c, rm, mem, m2),
{
    hide(place); hide(rval); hide(place_pub); hide(rval_to); hide(aplace); hide(arval); hide(wr); hide(mok); hide(labs); hide(vok); hide(regs_ok); hide(ptok);
    hide(store); hide(store_to); hide(locs_ok); hide(kpt); hide(glob_w); hide(szal); hide(wf);
    let a = aplace(c, m, b, ls, p)->Some_0;
    let k = arval(c, m, b, ls, rv, a.ty)->Some_0;
    let lm = labs(c, rm, mem);
    lemma_aplace(c, rm, m, e, b, mem, fr, ls, p);
    lemma_arval(c, rm, m, e, b, mem, fr, ls, rv, a.ty);
    let ks = choose|ks: Seq<Seq<Cb>>| #[trigger] rval_to(m, e, lm, b, mem, fr, rv, a.ty, ks, clss(k));
    if let Ok(pl) = place(m, e, b, mem, fr, p) {
        lemma_write_to(c, rm, mem, a.d, pl.p, k);
        if let Ok(bs) = rval(m, e, b, mem, fr, rv, pl.ty) {
            if let Some((_, al)) = szal(m, pl.ty) { lemma_write(c, rm, mem, a.d, pl.p, k, bs, al); }
        }
    }
    assert(assign_by(m, e, lm, b, mem, fr, p, rv, ks, clss(k)));
}

proof fn lemma_tag_in(m: MirCrate, t: Ty, k: nat, n: nat)
    requires
        tag_fits(m, t, n),
    ensures
        tag_of(m, t, k) matches Ok(Some((o, z, _))) ==> o + z <= n,
{
}

proof fn lemma_adiscr(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, p: Place, v: nat)
    requires
        here(c, rm, m, e, mem, fr, ls),
        aplace(c, m, b, ls, p) matches Some(a) && (szal(m, a.ty) matches Some((n, _)) && tag_fits(m, a.ty, n)) && nok(reg_of(c, a.d.reg as nat).cells@),
    ensures
        discr_to(m, e, labs(c, rm, mem), b, mem, fr, p),
        set_discr(m, e, b, mem, fr, p, v) matches Ok(m2) ==> kpt(c, rm, mem, m2),
{
    hide(place); hide(place_pub); hide(aplace); hide(mok); hide(labs); hide(vok); hide(regs_ok); hide(ptok); hide(store); hide(load); hide(locs_ok); hide(glob_w);
    hide(szal); hide(tag_of); hide(tag_fits); hide(active); hide(enc);
    let a = aplace(c, m, b, ls, p)->Some_0;
    lemma_aplace(c, rm, m, e, b, mem, fr, ls, p);
    if let Ok(pl) = place(m, e, b, mem, fr, p) {
        let (n, al) = szal(m, a.ty)->Some_0;
        lemma_tag_in(m, a.ty, v, n);
        if let Ok(x) = load(false, mem, pl.p, n, al) {
            lemma_load_len(mem, pl.p, n, al);
            if let Ok(t) = tag_of(m, a.ty, v) {
                match t {
                    Some((o, z, w)) => lemma_poke(c, rm, mem, a.d, pl.p, n, al, o, w, z),
                    None => {
                        lemma_poke(c, rm, mem, a.d, pl.p, n, al, 0, 0, 0);
                        assert(over(x, 0, enc(0, 0, None)) =~= x) by { reveal(enc); }
                    },
                }
            }
        }
    }
}

proof fn lemma_load_len(mem: Mem, p: PV, n: nat, al: nat)
    ensures
        load(false, mem, p, n, al) matches Ok(x) ==> x.len() == n,
{
}

/// A public operand of a run.
pub proof fn lemma_apub(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, x: Operand)
    requires
        here(c, rm, m, e, mem, fr, ls),
        apub(c, m, b, ls, x),
    ensures
        op_pub(m, e, labs(c, rm, mem), b, mem, fr, x),
{
    hide(oper_to); hide(aop); hide(regs_ok); hide(mok); hide(labs); hide(glob_w); hide(locs_ok);
    lemma_aop(c, rm, m, e, b, mem, fr, ls, x);
    let l = aop(c, m, b, ls, x)->Some_0;
    lemma_nos_pb(l);
    assert(oper_to(m, e, labs(c, rm, mem), b, mem, fr, x, clss(l)));
}

/// An operand's type.
pub proof fn lemma_aty(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, x: Operand)
    requires
        here(c, rm, m, e, mem, fr, ls),
        aty(c, m, b, ls, x) is Some,
    ensures
        oper(m, e, b, mem, fr, x) matches Ok(v) ==> v.ty == aty(c, m, b, ls, x)->Some_0,
{
    hide(place); hide(aplace); hide(regs_ok); hide(mok); hide(labs); hide(glob_w); hide(locs_ok); hide(ptok); hide(pd_ok); hide(tnorm); hide(load);
    match x {
        Operand::Copy(p) => lemma_aplace(c, rm, m, e, b, mem, fr, ls, p),
        Operand::Move(p) => lemma_aplace(c, rm, m, e, b, mem, fr, ls, p),
        _ => {},
    }
}

/// A pointer operand of a run: where it points.
pub proof fn lemma_aptr_arg(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, x: Operand)
    requires
        here(c, rm, m, e, mem, fr, ls),
        aop(c, m, b, ls, x) matches Some(l) && aptrs(l) is Some,
    ensures
        op_pub(m, e, labs(c, rm, mem), b, mem, fr, x),
        pd_ok(c, aptrs(aop(c, m, b, ls, x)->Some_0)->Some_0.0),
        oper(m, e, b, mem, fr, x) matches Ok(v) ==> (ptr_arg(v) matches Ok(p) ==> ptok(c, rm, mem, aptrs(aop(c, m, b, ls, x)->Some_0)->Some_0.0, p)),
{
    hide(oper); hide(aop); hide(regs_ok); hide(mok); hide(labs); hide(glob_w); hide(locs_ok); hide(ptok); hide(pd_ok); hide(aptrs); hide(split_ptr); hide(op_pub); hide(raw);
    hide(oper_to); hide(wf); hide(pds_ok);
    let l = aop(c, m, b, ls, x)->Some_0;
    lemma_aop(c, rm, m, e, b, mem, fr, ls, x);
    let bs = match oper(m, e, b, mem, fr, x) { Ok(v) => v.bs, Err(_) => blank(l.len()) };
    if oper(m, e, b, mem, fr, x) is Err { lemma_raw_blank(c, rm, mem, l); }
    lemma_aptrs(c, rm, mem, l, bs);
    lemma_apub(c, rm, m, e, b, mem, fr, ls, x);
}

proof fn lemma_acno(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, x: CopyNonOverlapping)
    requires
        here(c, rm, m, e, mem, fr, ls),
        acno(c, m, b, ls, x),
    ensures
        cno_to(m, e, labs(c, rm, mem), b, mem, fr, x),
        copy_no(m, e, b, mem, fr, x) matches Ok(m2) ==> kpt(c, rm, mem, m2),
{
    hide(oper); hide(aop); hide(aty); hide(regs_ok); hide(mok); hide(labs); hide(glob_w); hide(locs_ok); hide(ptok); hide(aptrs); hide(split_ptr); hide(op_pub);
    hide(copy_mem); hide(move_to); hide(mv_ok); hide(kpt); hide(szal); hide(apub); hide(ptr_arg); hide(num_arg); hide(pointee);
    let (l, r) = (aop(c, m, b, ls, x.src)->Some_0, aop(c, m, b, ls, x.dst)->Some_0);
    lemma_aptr_arg(c, rm, m, e, b, mem, fr, ls, x.src);
    lemma_aptr_arg(c, rm, m, e, b, mem, fr, ls, x.dst);
    lemma_apub(c, rm, m, e, b, mem, fr, ls, x.count);
    lemma_aty(c, rm, m, e, b, mem, fr, ls, x.src);
    if let (Ok(s), Ok(d), Ok(n)) = (oper(m, e, b, mem, fr, x.src), oper(m, e, b, mem, fr, x.dst), oper(m, e, b, mem, fr, x.count)) {
        if let (Ok(p), Ok(q), Ok(k), Some(t)) = (ptr_arg(s), ptr_arg(d), num_arg(n), pointee(m, s.ty)) {
            lemma_mv(c, rm, m, e, mem, aptrs(l)->Some_0.0, aptrs(r)->Some_0.0, p, q, t, k, true, None);
        }
    }
}

proof fn lemma_alive(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, x: nat)
    requires
        here(c, rm, m, e, mem, fr, ls),
        ls_ok(c, m, b, ls),
        x < ls.len(),
    ensures
        live(m, e, b, mem, fr, x) matches Ok((m2, f2)) ==> {
            &&& aft(c, rm, rm.push(ls[x as int] as nat), m, e, mem, m2, f2, ls)
            &&& labs(c, rm.push(ls[x as int] as nat), m2) == labs(c, rm, mem).push(clss(cut(reg_of(c, ls[x as int] as nat), 0, szal(m, b.locals@[x as int].ty)->Some_0.0)))
        },
{
    hide(mok); hide(labs); hide(szal); hide(mshape); hide(regs_ok); hide(raw); hide(new_obj);
    let g = ls[x as int] as nat;
    if live(m, e, b, mem, fr, x) is Ok {
        let (z, al) = szal(m, b.locals@[x as int].ty)->Some_0;
        let m0 = kill(mem, fr.locs[x as int]);
        lemma_dead(c, rm, mem, fr.locs[x as int]);
        assert(rm.len() == mem.objs.len() && regs_ok(c) && reg_ok(c, c.regs@[g as int])) by { reveal(mok); reveal(regs_ok); }
        lemma_raw_blank(c, rm, m0, cut(reg_of(c, g), 0, z));
        lemma_made(c, rm, m0, (e.stack)(mshape(m0), z, al), z, al, OKind::Stack, blank(z), g);
        let rn = rm.push(g);
        assert(rm.is_prefix_of(rn));
        let (m2, f2) = live(m, e, b, mem, fr, x)->Ok_0;
        assert(locs_ok(c, rn, f2.locs, ls)) by {
            assert forall|i: int| 0 <= i < f2.locs.len() implies (#[trigger] f2.locs[i]) < rn.len() && rn[f2.locs[i] as int] == ls[i] && ls[i] < c.regs@.len() by { if i != x { assert(f2.locs[i] == fr.locs[i]); } }
        }
        assert(glob_w(m, rn)) by { assert forall|k: int| 0 <= k < m.allocs@.len() implies k < rn.len() && #[trigger] rn[k] == 0 by { assert(rm[k] == 0); } }
    }
}

/// The outcome of a statement: memory as the certificate says after it, classes `l2`, and the frame but for its locals.
pub open spec fn sgood(c: Cert, rm: Rm, rn: Rm, m: MirCrate, e: EEnv, mem: Mem, fr: EFr, ls: Seq<usize>, r: Result<(Mem, EFr), Er>, l2: Lm) -> bool {
    r matches Ok((m2, f2)) ==> aft(c, rm, rn, m, e, mem, m2, f2, ls) && l2 == labs(c, rn, m2) && f2 == (EFr { locs: f2.locs, ..fr })
}

proof fn lemma_skeep(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, fr: EFr, ls: Seq<usize>, r: Result<Mem, Er>)
    requires
        here(c, rm, m, e, mem, fr, ls),
        r matches Ok(m2) ==> kpt(c, rm, mem, m2),
    ensures
        sgood(c, rm, rm, m, e, mem, fr, ls, keep(r, fr), labs(c, rm, mem)),
{
    hide(mok); hide(labs); hide(locs_ok); hide(regs_ok); hide(glob_w);
}

proof fn lemma_slive(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, x: usize) -> (l2: Lm)
    requires
        here(c, rm, m, e, mem, fr, ls),
        ls_ok(c, m, b, ls),
    ensures
        stmt_to(m, e, labs(c, rm, mem), b, mem, fr, StatementKind::StorageLive(x), l2),
        sgood(c, rm, srm(b, ls, StatementKind::StorageLive(x), rm), m, e, mem, fr, ls, live(m, e, b, mem, fr, x as nat), l2),
{
    hide(aft); hide(here); hide(live); hide(labs); hide(szal); hide(cut); hide(clss);
    let lm = labs(c, rm, mem);
    lemma_live_open(m, e, b, mem, fr, x as nat);
    if x < b.locals@.len() {
        assert(ls.len() == b.locals@.len());
        lemma_alive(c, rm, m, e, b, mem, fr, ls, x as nat);
        let z = match szal(m, b.locals@[x as int].ty) { Some((z, _)) => z, None => 0 };
        let l = clss(cut(reg_of(c, ls[x as int] as nat), 0, z));
        assert(l.len() == z) by { reveal(cut); reveal(clss); }
        assert(grow1(lm, lm.push(l), z));
        lm.push(l)
    } else { lm }
}

/// **A statement of a run** has memory as the certificate says after it, and meets the rule for two runs.
pub proof fn lemma_astmt(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, s: StatementKind) -> (l2: Lm)
    requires
        here(c, rm, m, e, mem, fr, ls),
        ls_ok(c, m, b, ls),
        astmt(c, m, b, ls, s),
    ensures
        stmt_to(m, e, labs(c, rm, mem), b, mem, fr, s, l2),
        sgood(c, rm, srm(b, ls, s, rm), m, e, mem, fr, ls, stmt(m, e, b, mem, fr, s), l2),
{
    hide(here); hide(ls_ok); hide(assign); hide(assign_to); hide(set_discr); hide(discr_to); hide(live); hide(copy_no); hide(cno_to); hide(op_pub); hide(oper); hide(labs);
    hide(aplace); hide(arval); hide(wr); hide(acno); hide(apub); hide(tag_fits); hide(szal); hide(kill); hide(kpt); hide(sgood); hide(grow1);
    let lm = labs(c, rm, mem);
    match s {
        StatementKind::Assign(p, rv) => {
            lemma_aassign(c, rm, m, e, b, mem, fr, ls, p, rv);
            lemma_skeep(c, rm, m, e, mem, fr, ls, assign(m, e, b, mem, fr, p, rv));
            lm
        },
        StatementKind::SetDiscriminant { place, variant_index } => {
            lemma_adiscr(c, rm, m, e, b, mem, fr, ls, place, variant_index as nat);
            lemma_skeep(c, rm, m, e, mem, fr, ls, set_discr(m, e, b, mem, fr, place, variant_index as nat));
            lm
        },
        StatementKind::StorageLive(x) => lemma_slive(c, rm, m, e, b, mem, fr, ls, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(x)) => {
            lemma_acno(c, rm, m, e, b, mem, fr, ls, x);
            lemma_skeep(c, rm, m, e, mem, fr, ls, copy_no(m, e, b, mem, fr, x));
            lm
        },
        _ => { lemma_splain(c, rm, m, e, b, mem, fr, ls, s); lm },
    }
}

proof fn lemma_splain(c: Cert, rm: Rm, m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ls: Seq<usize>, s: StatementKind)
    requires
        here(c, rm, m, e, mem, fr, ls),
        astmt(c, m, b, ls, s),
        !(s is Assign || s is SetDiscriminant || s is StorageLive),
        !(s matches StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(_))),
    ensures
        stmt_to(m, e, labs(c, rm, mem), b, mem, fr, s, labs(c, rm, mem)),
        sgood(c, rm, srm(b, ls, s, rm), m, e, mem, fr, ls, stmt(m, e, b, mem, fr, s), labs(c, rm, mem)),
{
    hide(here); hide(op_pub); hide(oper); hide(labs); hide(apub); hide(kill); hide(kpt); hide(sgood); hide(assign); hide(set_discr); hide(live); hide(copy_no); hide(assign_to);
    hide(discr_to); hide(cno_to); hide(acno); hide(aplace); hide(arval); hide(grow1);
    assert(mok(c, rm, mem) && kpt(c, rm, mem, mem)) by { reveal(here); reveal(kpt); }
    lemma_skeep(c, rm, m, e, mem, fr, ls, Ok(mem));
    lemma_skeep(c, rm, m, e, mem, fr, ls, Err(Er::Unsup));
    lemma_sgood_err(c, rm, m, e, mem, fr, ls);
    match s {
        StatementKind::StorageDead(x) => {
            if x < fr.locs.len() {
                lemma_dead(c, rm, mem, fr.locs[x as int]);
                lemma_skeep(c, rm, m, e, mem, fr, ls, Ok(kill(mem, fr.locs[x as int])));
            }
        },
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => lemma_apub(c, rm, m, e, b, mem, fr, ls, x),
        _ => {},
    }
}

proof fn lemma_sgood_err(c: Cert, rm: Rm, m: MirCrate, e: EEnv, mem: Mem, fr: EFr, ls: Seq<usize>)
    ensures
        forall|r: Er| #[trigger] sgood(c, rm, rm, m, e, mem, fr, ls, Err(r), labs(c, rm, mem)),
{
}

proof fn lemma_live_open(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, x: nat)
    ensures
        live(m, e, b, mem, fr, x) matches Ok((_, f2)) ==> x < b.locals@.len() && x < fr.locs.len() && f2 == (EFr { locs: f2.locs, ..fr }) && szal(m, b.locals@[x as int].ty) is Some,
{
}

} // verus!
