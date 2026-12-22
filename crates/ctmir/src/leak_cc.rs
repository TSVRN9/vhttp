//! **The certificate's check**, as a predicate: instances, their blocks' ends, and what a call of a leaf may do. No proof.
#[allow(unused_imports)]
use crate::leak_ca::*;
#[allow(unused_imports)]
use crate::leak_ct::*;
#[cfg(verus_keep_ghost)]
use crate::leak_term::item_of;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, inst_idx, is_mut_ref, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{on, rb, Wit};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ leaves

pub open spec fn nosn(ks: Seq<Cs>) -> bool { forall|i: int| 0 <= i < ks.len() ==> nos(#[trigger] ks[i]) }

pub open spec fn pubn(ks: Seq<Cs>) -> bool { forall|i: int| 0 <= i < ks.len() ==> pubw(#[trigger] ks[i]) }

/// The cells of `d`'s region that a pointer moved up from it can reach.
pub open spec fn reach(r: Reg, d: Pd, i: int) -> bool { 0 <= i < r.cells@.len() && (r.rep || d.lo <= i) }

/// Nothing secret from `d` on.
pub open spec fn rpub(c: Cert, d: Pd) -> bool { let r = reg_of(c, d.reg as nat); forall|i: int| #[trigger] reach(r, d, i) ==> !(r.cells@[i] is S) }

/// Only secrets from `d` on.
pub open spec fn rsec(c: Cert, d: Pd) -> bool { let r = reg_of(c, d.reg as nat); forall|i: int| #[trigger] reach(r, d, i) ==> r.cells@[i] is S }

/// The region of `d` takes any number.
pub open spec fn rnum(c: Cert, d: Pd) -> bool { nok(reg_of(c, d.reg as nat).cells@) }

/// The number that known bytes are.
pub open spec fn kval(l: Cs) -> Option<nat>
    decreases l.len(),
{
    if l.len() == 0 { Some(0) } else { match (l[0], kval(l.drop_first())) { (Cell::K(x), Some(r)) => Some(x as nat + 256 * r), _ => None } }
}

/// Calls that only fill a buffer: `read` and `getrandom`.
pub open spec fn fills(n: Option<nat>) -> bool { n == Some(0nat) || n == Some(318nat) }

/// **A system call.** Where a fn runs whose reads are secret, the number is known, and `read` and `getrandom` fill secret bytes. Every
/// other call hands over public bytes only.
pub open spec fn asys(c: Cert, hot: bool, ks: Seq<Cs>) -> bool {
    let nr = kval(ks[0]);
    &&& ks.len() == 7 && nosn(ks) && forall|i: int| 0 <= i < 7 ==> aptr(#[trigger] ks[i]) is Some
    &&& if fills(nr) { let d = aptr(ks[if nr == Some(0nat) { 2 } else { 1 }])->Some_0; rnum(c, d) && (hot ==> rsec(c, d)) } else {
        (hot ==> nr is Some) && forall|i: int| 1 <= i < 7 ==> rpub(c, aptr(#[trigger] ks[i])->Some_0) && rnum(c, aptr(ks[i])->Some_0)
    }
}

/// The start of a new block in region `g`.
pub open spec fn newp(g: usize) -> Cs { pw(Pd { reg: g, lo: 0, hi: 1, st: 1 }) }

pub open spec fn heapr(c: Cert, g: usize) -> bool { g < c.regs@.len() && reg_of(c, g as nat).rep && nok(reg_of(c, g as nat).cells@) }

/// The leaves without a type argument, and those that only ask for a size.
pub open spec fn aleaf0(c: Cert, hot: bool, l: Leaf, ks: Seq<Cs>, n: nat, g: usize) -> Option<Cs> {
    let yes = Some(num(n, true));
    match l {
        Leaf::SatAdd | Leaf::SatSub | Leaf::Ctpop | Leaf::Cttz | Leaf::Ctlz => Some(num(n, nosn(ks))),
        Leaf::Known => yes,
        Leaf::ExactDiv | Leaf::Exit => if nosn(ks) { yes } else { None },
        Leaf::Cmp => match (aptrs(ks[0]), aptrs(ks[1])) { (Some((d, _)), Some((e, _))) => if nosn(ks) && rpub(c, d) && rpub(c, e) { yes } else { None }, _ => None },
        Leaf::Alloc | Leaf::AllocZ => if nosn(ks) && heapr(c, g) { Some(newp(g)) } else { None },
        Leaf::Dealloc => if nosn(ks) { yes } else { None },
        Leaf::Realloc => match aptrs(ks[0]) { Some((d, _)) => if nosn(ks) && heapr(c, g) && d.reg == g { Some(newp(g)) } else { None }, None => None },
        Leaf::Syscall => if n == 8 && asys(c, hot, ks) { yes } else { None },
        _ => None,
    }
}

/// The leaves on a pointer to a `t`.
pub open spec fn aleaf1(c: Cert, m: MirCrate, l: Leaf, t: Ty, ks: Seq<Cs>, n: nat) -> Option<Cs> {
    let yes = Some(num(n, true));
    match (aptrs(ks[0]), szal(m, t)) {
        (Some((d, _)), Some((z, _))) => match l {
            Leaf::PtrDist => if nosn(ks) { yes } else { None },
            Leaf::ArithOffset => if nosn(ks) && n == 8 { Some(pw(smear(reg_of(c, d.reg as nat), d, 1))) } else { None },
            Leaf::WriteBytes => if nosn(ks) && rnum(c, d) { yes } else { None },
            _ => match aptrs(ks[1]) {
                Some((e, _)) => match l {
                    Leaf::Swap => match (rd(c, m, d, t), rd(c, m, e, t)) { (Some(x), Some(y)) => if wr(c, d, y) && wr(c, e, x) { yes } else { None }, _ => None },
                    Leaf::Copy => if nosn(ks) && mv_ok(c, d, e, z, None) { yes } else { None },
                    Leaf::RawEq => if rpub(c, d) && rpub(c, e) { yes } else { None },
                    _ => None,
                },
                None => None,
            },
        },
        _ => None,
    }
}

/// **A leaf call** with type argument `t` and arguments of cells `ks`: the cells of its result, of `n` bytes. A new block is in region `g`.
pub open spec fn aleaf(c: Cert, m: MirCrate, hot: bool, l: Leaf, t: Option<Ty>, ks: Seq<Cs>, n: nat, g: usize) -> Option<Cs> {
    if l is Nop || l is Inhabited { Some(num(n, true)) } else if ks.len() != nargs_of(l) { None } else {
        match l {
            Leaf::SizeOf | Leaf::AlignOf => if aptrs(ks[0]) is Some { Some(num(n, true)) } else { None },
            Leaf::Swap | Leaf::WriteBytes | Leaf::Copy | Leaf::PtrDist | Leaf::ArithOffset | Leaf::RawEq => match t { Some(t) => aleaf1(c, m, l, t, ks, n), None => None },
            _ => aleaf0(c, hot, l, ks, n, g),
        }
    }
}

// ------------------------------------------------------------------ calls

/// The cells of the parameters, a `spread_arg`'s arguments as one tuple.
pub open spec fn aparams(m: MirCrate, b: Body, ks: Seq<Cs>) -> Option<Seq<Cs>> {
    match b.spread_arg {
        None => Some(ks),
        Some(l) => if 0 < l < b.locals@.len() && l <= ks.len() + 1 {
            match (szal(m, b.locals@[l as int].ty), layout(m, b.locals@[l as int].ty)) {
                (Some((n, _)), Some(y)) => match offs_of(y.fields) {
                    Some(os) => {
                        let rest = ks.subrange(l - 1, ks.len() as int);
                        if os.len() != rest.len() { None } else {
                            match mended(abuild(Seq::new(rest.len(), |i: int| off_at(os, i as nat)), rest, n, rest.len())) { Some(k) => Some(ks.take(l - 1).push(k)), None => None }
                        }
                    },
                    None => None,
                },
                _ => None,
            }
        } else { None },
    }
}

/// Parameter `i`, of cells `p`, in its local.
pub open spec fn aparam(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, i: int, p: Cs) -> bool {
    let t = b.locals@[i + 1].ty;
    &&& szal(m, t) matches Some((n, _)) && n == p.len() && (tc(m, t, p, tfuel(m)) matches Some(v) && cto(v, cut(reg_of(c, ls[i + 1] as nat), 0, n)))
    &&& is_mut_ref(m, t) ==> nos(p)
}

/// **A call into `b`** with arguments of cells `ks`, its locals in the regions `ls`.
pub open spec fn aenter(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, ks: Seq<Cs>) -> bool {
    aparams(m, b, ks) matches Some(ps) && ps.len() == b.arg_count && b.arg_count < b.locals@.len() && forall|i: int| 0 <= i < ps.len() ==> aparam(c, m, b, ls, i, #[trigger] ps[i])
}

/// The cells of what an instance returns, as its caller gets them: a number that a declassifier returns is public.
pub open spec fn aret(c: Cert, m: MirCrate, dc: Set<nat>, q: Qi) -> Option<Cs> {
    match m.insts@[q.j as int].body {
        Some(b) => if q.ls@.len() == 0 || b.locals@.len() == 0 { None } else {
            match rd(c, m, at0(q.ls@[0]), b.locals@[0].ty) { Some(v) => Some(if dc.contains(q.j as nat) && prim(m, b.locals@[0].ty) is Some { fill(Cell::N, v.len()) } else { v }), None => None }
        },
        None => None,
    }
}

/// A call of `insts[j]` as instance `q`, for a result at `to`.
pub open spec fn acall(c: Cert, m: MirCrate, dc: Set<nat>, hot: bool, q: usize, j: nat, ks: Seq<Cs>, to: Option<Pd>) -> bool {
    &&& q < c.qs@.len() && c.qs@[q as int].j == j && (hot ==> c.qs@[q as int].hot)
    &&& j < m.insts@.len() && leaf_of(m.insts@[j as int]) is None && (m.insts@[j as int].body matches Some(b) && aenter(c, m, b, c.qs@[q as int].ls@, ks))
    &&& to matches Some(d) ==> (aret(c, m, dc, c.qs@[q as int]) matches Some(v) && wr(c, d, v))
}

/// A call through a pointer: everything is public.
pub open spec fn aind(c: Cert, m: MirCrate, hot: bool, ks: Seq<Cs>, to: Option<(Pd, Ty)>) -> bool {
    !hot && pubn(ks) && (to matches Some((d, t)) ==> (szal(m, t) matches Some((n, _)) ==> tc(m, t, fill(Cell::W, n), tfuel(m)) matches Some(v) && wr(c, d, v)))
}

/// The arguments' types.
pub open spec fn atys(c: Cert, m: MirCrate, b: Body, ls: Seq<usize>, xs: Seq<Operand>) -> Option<Seq<Ty>> {
    if forall|i: int| 0 <= i < xs.len() ==> aty(c, m, b, ls, #[trigger] xs[i]) is Some { Some(Seq::new(xs.len(), |i: int| aty(c, m, b, ls, xs[i])->Some_0)) } else { None }
}

/// The cells of the arguments as the callee takes them, the last tuple as its fields.
pub open spec fn aflat(m: MirCrate, x: Inst, ts: Seq<Ty>, ks: Seq<Cs>) -> Option<Seq<Cs>> {
    if !rust_call(x) { Some(ks) } else if ts.len() == 0 || ks.len() != ts.len() { None } else {
        match (rigid(m, ts.last()), layout(m, ts.last())) {
            (Some(RigidTy::Tuple(us)), Some(l)) => match offs_of(l.fields) {
                Some(os) => if forall|i: int| 0 <= i < us@.len() ==> afield(m, os, ks.last(), i, #[trigger] us@[i]) {
                    Some(ks.drop_last() + Seq::new(us@.len(), |i: int| csub(ks.last(), off_at(os, i as nat)->Some_0, szal(m, us@[i])->Some_0.0)))
                } else { None },
                None => None,
            },
            _ => None,
        }
    }
}

/// Field `i`, of type `t`, of a tuple is inside it, and cuts no pointer.
pub open spec fn afield(m: MirCrate, os: Seq<MachineSize>, k: Cs, i: int, t: Ty) -> bool {
    match (off_at(os, i as nat), szal(m, t)) { (Some(o), Some((z, _))) => o + z <= k.len() && wf(csub(k, o, z)), _ => false }
}

/// A call of what `f` names, on arguments of types `ts` and cells `ks`, for a result of type `t` at `d`.
pub open spec fn aitem(c: Cert, m: MirCrate, dc: Set<nat>, hot: bool, s: Site, f: Ty, ts: Seq<Ty>, ks: Seq<Cs>, d: Pd, t: Ty, back: bool) -> bool {
    item_of(m, f) matches Some((j, g)) && j < m.insts@.len() && (aflat(m, m.insts@[j as int], ts, ks) matches Some(us) && {
        let x = m.insts@[j as int];
        if x.kind is Virtual { us.len() > 0 && us[0].len() == 16 && aind(c, m, hot, us, Some((d, t))) }
        else if panics(x) && !back { true }
        else {
            match leaf_of(x) {
                Some(l) => szal(m, t) matches Some((n, _)) && (aleaf(c, m, hot, l, ty_arg_in(g), us, n, s.reg) matches Some(k) && wr(c, d, k)),
                None => acall(c, m, dc, hot, s.q, j, us, Some(d)),
            }
        }
    })
}

// ------------------------------------------------------------------ the ends of blocks

pub open spec fn adrop(c: Cert, m: MirCrate, dc: Set<nat>, hot: bool, s: Site, a: Ap) -> bool {
    if rigid(m, a.ty) matches Some(RigidTy::Dynamic(_, _)) { aind(c, m, hot, seq![pw(a.d)], None) } else {
        drop_row(m, a.ty) matches Some(d) ==> d.empty || (inst_idx(m, d.glue) matches Some(j) ==> acall(c, m, dc, hot, s.q, j, seq![apw(a)], None))
    }
}

pub open spec fn aterm(c: Cert, m: MirCrate, dc: Set<nat>, q: Qi, b: Body, s: Site, t: TerminatorKind) -> bool {
    let ls = q.ls@;
    match t {
        TerminatorKind::SwitchInt { discr, .. } => apub(c, m, b, ls, discr),
        TerminatorKind::Assert { cond, .. } => apub(c, m, b, ls, cond),
        TerminatorKind::Return => aret(c, m, dc, q) is Some,
        TerminatorKind::Drop { place, .. } => aplace(c, m, b, ls, place) matches Some(a) && adrop(c, m, dc, q.hot, s, a),
        TerminatorKind::Call { func, args, destination, target, .. } =>
            match (aop(c, m, b, ls, func), aty(c, m, b, ls, func), aops(c, m, b, ls, args@), atys(c, m, b, ls, args@), aplace(c, m, b, ls, destination)) {
                (Some(kf), Some(f), Some(ks), Some(ts), Some(a)) => match rigid(m, f) {
                    Some(RigidTy::FnDef(_, _)) => aitem(c, m, dc, q.hot, s, f, ts, ks, a.d, a.ty, target is Some),
                    Some(RigidTy::FnPtr(_)) => pubw(kf) && aind(c, m, q.hot, ks, Some((a.d, a.ty))),
                    _ => false,
                },
                _ => false,
            },
        _ => true,
    }
}

pub open spec fn ablock(c: Cert, m: MirCrate, dc: Set<nat>, q: Qi, b: Body, s: Site, k: BasicBlock) -> bool {
    (forall|i: int| 0 <= i < k.statements@.len() ==> astmt(c, m, b, q.ls@, (#[trigger] k.statements@[i]).kind)) && aterm(c, m, dc, q, b, s, k.terminator.kind)
}

// ------------------------------------------------------------------ the check

/// An instance: its regions are its locals', a fn whose reads are secret is hot, and every block that a run can reach follows the rules.
pub open spec fn qi_ok(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, q: Qi) -> bool {
    q.j < m.insts@.len() && (m.insts@[q.j as int].body matches Some(b) && {
        &&& ls_ok(c, m, b, q.ls@) && (src.contains(q.j as nat) ==> q.hot) && q.at@.len() == b.blocks@.len()
        &&& forall|k: int| 0 <= k < b.blocks@.len() && rb(w, q.j as nat, k as nat) ==> ablock(c, m, dc, q, b, q.at@[k], #[trigger] b.blocks@[k])
    })
}

/// `insts[j]` may be called through a pointer: there is an instance of it where everything is public.
pub open spec fn wq_ok(c: Cert, m: MirCrate, dc: Set<nat>, j: nat) -> bool {
    &&& j < c.wq@.len() && c.wq@[j as int] < c.qs@.len() && !dc.contains(j) && leaf_of(m.insts@[j as int]) is None
    &&& { let q = c.qs@[c.wq@[j as int] as int]; q.j == j && !q.hot && forall|x: int| 0 <= x < q.ls@.len() ==> #[trigger] q.ls@[x] == 0 }
}

/// The arguments the program is started with: public bytes, and pointers to memory where everything is public.
pub open spec fn given(m: MirCrate, b: Body) -> Seq<Cs> { Seq::new(b.arg_count as nat, |k: int| fill(Cell::W, match szal(m, b.locals@[k + 1].ty) { Some((n, _)) => n, None => 0 })) }

/// **The certificate is good** for the program from `insts[i]` as instance `q0`.
pub open spec fn cert_ok(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, i: nat, q0: nat) -> bool {
    &&& regs_ok(c)
    &&& forall|q: int| 0 <= q < c.qs@.len() ==> qi_ok(c, m, w, src, dc, #[trigger] c.qs@[q])
    &&& forall|a: usize| #[trigger] on(w.fp@, a as nat) ==> (inst_idx(m, a) matches Some(j) ==> wq_ok(c, m, dc, j))
    &&& q0 < c.qs@.len() && c.qs@[q0 as int].j == i && (m.insts@[i as int].body matches Some(b) ==> aenter(c, m, b, c.qs@[q0 as int].ls@, given(m, b)))
}

} // verus!
