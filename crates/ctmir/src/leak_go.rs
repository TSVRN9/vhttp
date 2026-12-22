//! The certificate's half of the theorem: a checked certificate gives the rules on every run.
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
#[allow(unused_imports)]
use crate::leak_cc::*;
#[allow(unused_imports)]
use crate::leak_cs::*;
#[cfg(verus_keep_ghost)]
use crate::leak_call::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{is_mut_ref, offs_of};

#[cfg(verus_keep_ghost)]
use crate::leak_call::*;
#[allow(unused_imports)]
use crate::leak_cl::*;
#[allow(unused_imports)]
use crate::leak_cn::*;
#[allow(unused_imports)]
use crate::leak_wd::*;
#[cfg(verus_keep_ghost)]
use crate::leak_rv::*;

#[cfg(verus_keep_ghost)]
use crate::leak_ck::*;
#[cfg(verus_keep_ghost)]
use crate::leak_step::*;
#[cfg(verus_keep_ghost)]
use crate::leak_leaves::*;
#[cfg(verus_keep_ghost)]
use crate::sem::inst_idx;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_keep::well;
#[allow(unused_imports)]
use crate::leak_we::*;

#[allow(unused_imports)]
use crate::leak_ci::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::sys_leaf;

#[allow(unused_imports)]
use crate::leak_cj::*;
#[cfg(verus_keep_ghost)]
use crate::leak_term::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{closed, fn_ok, on, Wit, fp_ok, leaf_st, nd_ok, sig_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::{cl, minv, pok};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okr::vgs;
#[allow(unused_imports)]
use crate::leak_cu::*;
#[cfg(verus_keep_ghost)]
use crate::leak_ch::*;

#[allow(unused_imports)]
use crate::leak_cg::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{call_st, callee_st, flat_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_oks::cls as cls_w;

#[allow(unused_imports)]
use crate::leak_ce::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{oper_st, opers_st, place_st, rb, term_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::{lg, pg};
#[cfg(verus_keep_ghost)]
use crate::sem::drop_row;

#[allow(unused_imports)]
use crate::leak_rt::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::{block_st, stmt_st};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_oks::{body_at, ci, fok, sk};

#[allow(unused_imports)]
use crate::leak_tm::*;
#[allow(unused_imports)]
use crate::leak_ni::*;
#[cfg(verus_keep_ghost)]
use crate::leak_wd::*;
#[cfg(verus_keep_ghost)]
use crate::leak_io::*;
#[cfg(verus_keep_ghost)]
use crate::leak_cn::*;

#[cfg(verus_keep_ghost)]
use crate::leak_sys::ef;
#[cfg(verus_keep_ghost)]
use crate::leak_rt::lemma_vls_self;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::known;

verus! {

// ------------------------------------------------------------------ secret exchanges

/// While a fn runs whose reads are secret, the running instance is one that may read them.
proof fn lemma_hot(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, mem: Mem, qs: Seq<nat>, stk: Seq<EFr>, i: int, n: int)
    requires
        good(c, m, w, src, dc),
        stko(c, rm, m, dc, mem, qs, stk),
        0 <= i <= n < stk.len(),
        src.contains(stk[i].inst),
    ensures
        qof(c, qs[n]).hot,
    decreases n - i,
{
    assert(fq(c, rm, qs[i], stk[i]));
    if n == i { assert(qi_ok(c, m, w, src, dc, c.qs@[qs[i] as int])); } else {
        lemma_hot(c, rm, m, w, src, dc, mem, qs, stk, i, n - 1);
        assert(lnk(c, rm, m, dc, mem, qs[n - 1], qs[n], stk[n]));
    }
}

/// `se` holds of what is still to come only what `n` more steps from `c` read in secret.
pub open spec fn se_fed(se: Set<nat>, src: Set<nat>, m: MirCrate, e: EEnv, cf: Cfg, n: nat) -> bool { forall|x: nat| x >= cf.io.len() && #[trigger] se.contains(x) ==> fed(src, m, e, cf, n).contains(x) }

proof fn lemma_fed_lo(src: Set<nat>, m: MirCrate, e: EEnv, cf: Cfg, n: nat, x: nat)
    requires
        !e.strict,
        fed(src, m, e, cf, n).contains(x),
    ensures
        x >= cf.io.len(),
    decreases n,
{
    lemma_step1(m, e, cf);
    if let St::Go(c1) = step(m, e, cf) { if x != cf.io.len() { lemma_fed_lo(src, m, e, c1, (n - 1) as nat, x); } }
}

/// What a step reads in secret, and what the steps after it do.
proof fn lemma_fed1(src: Set<nat>, m: MirCrate, e: EEnv, cf: Cfg, n: nat, x: nat)
    requires
        !e.strict,
        n > 0,
        fed(src, m, e, cf, n).contains(x),
    ensures
        step(m, e, cf) matches St::Go(c1) && {
            &&& x >= c1.io.len() ==> fed(src, m, e, c1, (n - 1) as nat).contains(x)
            &&& x == cf.io.len() && c1.io != cf.io ==> asks(src, cf.stk) && c1.io.len() == cf.io.len() + 1 && feeds(c1.io[cf.io.len() as int].0)
        },
{
    lemma_step1(m, e, cf);
    let j = (n - 1) as nat;
    if let St::Go(c1) = step(m, e, cf) { if fed(src, m, e, c1, j).contains(x) { lemma_fed_lo(src, m, e, c1, j, x); } }
}

/// The next step reads in secret only as it may, and the rest of the run too.
proof fn lemma_sfct(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, qs: Seq<nat>, cf: Cfg, n: nat)
    requires
        live_ok(c, rm, m, w, src, dc, e, qs, cf),
        se_fed(se, src, m, e, cf, n),
        n > 0,
    ensures
        sfct(se, cf.io, qq(c, qs).hot, step(m, e, cf)),
        step(m, e, cf) matches St::Go(c1) ==> se_fed(se, src, m, e, c1, (n - 1) as nat),
{
    let y = cf.io.len();
    if se.contains(y) {
        lemma_fed1(src, m, e, cf, n, y);
        if asks(src, cf.stk) {
            let i = choose|i: int| 0 <= i < cf.stk.len() && src.contains((#[trigger] cf.stk[i]).inst);
            lemma_hot(c, rm, m, w, src, dc, cf.mem, qs, cf.stk, i, cf.stk.len() - 1);
        }
    }
    if let St::Go(c1) = step(m, e, cf) {
        lemma_step1(m, e, cf);
        assert forall|x: nat| x >= c1.io.len() && #[trigger] se.contains(x) implies fed(src, m, e, c1, (n - 1) as nat).contains(x) by { lemma_fed1(src, m, e, cf, n, x); }
    }
}

// ------------------------------------------------------------------ runs

/// **Every run of a checked program follows the rules.**
pub proof fn lemma_arun(c: Cert, rm: Rm, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, se: Set<nat>, qs: Seq<nat>, cf: Cfg, n: nat)
    requires
        live_ok(c, rm, m, w, src, dc, e, qs, cf),
        se_fed(se, src, m, e, cf, n),
    ensures
        run_to(dc, se, m, e, cf, labs(c, rm, cf.mem), n),
    decreases n,
{
    if n > 0 {
        let j = (n - 1) as nat;
        let lm = labs(c, rm, cf.mem);
        lemma_sfct(c, rm, m, w, src, dc, e, se, qs, cf, n);
        let l2 = lemma_astep(c, rm, m, w, src, dc, e, se, qs, cf);
        crate::sem_eff_oks::lemma_step(m, w, e, cf);
        crate::sem_eff_keep::thm_step_well(m, e, cf);
        if let St::Go(c1) = step(m, e, cf) {
            let (rn, qn) = choose|rn: Rm, qn: Seq<nat>| #[trigger] cgo(c, rn, qn, m, e, dc, step(m, e, cf), l2);
            lemma_arun(c, rn, m, w, src, dc, e, se, qn, c1, j);
        }
        assert(step_to(dc, se, m, e, cf, lm, l2));
    }
}

// ------------------------------------------------------------------ the start

/// The objects lie apart, aligned, inside the address space.
pub open spec fn apart(g: Mem) -> bool {
    forall|k: int| 0 <= k < g.objs.len() && (#[trigger] g.objs[k]).live ==> room(Mem { objs: g.objs.update(k, Obj { live: false, ..g.objs[k] }), ..g }, g.objs[k].addr, g.objs[k].size, g.objs[k].align)
}

/// A byte that is a number, or part of a pointer to one of the objects from `lo` to `hi`.
pub open spec fn points(lo: nat, hi: nat, b: AB) -> bool { b matches AB::By(_, p) ==> (p matches Some(q) ==> (q matches Prov::Obj { id, .. } && lo <= id < hi)) }

/// **What starts the program**: the objects beside the globals hold numbers, and the arguments, of the sizes `insts[i]` takes, are numbers and
/// pointers to those objects.
pub open spec fn given_ok(m: MirCrate, i: nat, z: Given) -> bool {
    let n = m.allocs@.len();
    &&& forall|k: int| 0 <= k < z.xs.len() ==> (#[trigger] z.xs[k]).bytes.len() == z.xs[k].size && z.xs[k].live && forall|j: int| 0 <= j < z.xs[k].bytes.len() ==> points(0, 0, #[trigger] z.xs[k].bytes[j])
    &&& z.vs.len() == body_at(m, i).arg_count
    &&& forall|k: int| 0 <= k < z.vs.len() ==> (#[trigger] z.vs[k]).bs.len() == given(m, body_at(m, i))[k].len() && forall|j: int| 0 <= j < z.vs[k].bs.len() ==> points(n, n + z.xs.len(), #[trigger] z.vs[k].bs[j])
}

/// **What the loader must do**: put the program's globals and the objects beside them apart, inside the address space.
pub open spec fn loaded(m: MirCrate, e: EEnv, i: nat, z: Given) -> bool { !e.strict && apart(mem0(m, e, z)) && given_ok(m, i, z) }

proof fn lemma_gwell(m: MirCrate, e: EEnv, i: nat, z: Given)
    requires
        loaded(m, e, i, z),
    ensures
        well(mem0(m, e, z)),
{
    let g = mem0(m, e, z);
    assert forall|k: int| 0 <= k < g.objs.len() implies (#[trigger] g.objs[k]).bytes.len() == g.objs[k].size by { if k < m.allocs@.len() { assert(g.objs[k] == glob_obj(m, e, k as nat)); } else { assert(g.objs[k] == z.xs[k - m.allocs@.len()]); } }
}

pub open spec fn rm0(m: MirCrate, z: Given) -> Rm { Seq::new(m.allocs@.len() + z.xs.len(), |k: int| 0nat) }

/// A global's bytes point to globals and fns.
proof fn lemma_gbytes(m: MirCrate, e: EEnv, z: Given, a: Allocation)
    ensures
        alloc_bytes(m, e, a) matches Ok(bs) ==> wbs(rm0(m, z), bs),
{
    if let Ok(bs) = alloc_bytes(m, e, a) {
        assert forall|i: int| 0 <= i < bs.len() implies bok(rm0(m, z), Cell::W, #[trigger] bs[i]) by {
            let j = i as nat;
            assert(abyte(m, e, a, j) is Some);
            if let Some(k) = prov_row(a, j) {
                let (o, id) = a.provenance.ptrs@[k as int];
                crate::look::lemma_find_spec(a.provenance.ptrs@, |r: (usize, AllocId)| r.0 <= j && j < r.0 + 8);
                lemma_grow(m, e, id);
                let p = alloc_pv(m, e, id)->Some_0;
                let q = PV { addr: p.addr + crate::sem::le(a, o as nat, 8)->Some_0, prov: p.prov };
                crate::sem_eff_agree_b::lemma_enc(q.addr, 8, q.prov);
            }
        }
    }
}

/// A pointer to a global names one.
proof fn lemma_grow(m: MirCrate, e: EEnv, id: AllocId)
    ensures
        alloc_pv(m, e, id) matches Some(p) ==> (p.prov matches Some(Prov::Obj { id: k, .. }) ==> k < m.allocs@.len()),
{
    crate::look::lemma_find_spec(m.allocs@, |r: AllocRow| r.id == id);
}

proof fn lemma_gmok(c: Cert, m: MirCrate, e: EEnv, i: nat, z: Given)
    requires
        regs_ok(c),
        loaded(m, e, i, z),
    ensures
        memo(c, rm0(m, z), m, e, mem0(m, e, z)),
{
    let (g, rm) = (mem0(m, e, z), rm0(m, z));
    lemma_gwell(m, e, i, z);
    assert forall|k: int| 0 <= k < rm.len() implies (#[trigger] rm[k]) < c.regs@.len() && ook(c, rm, g, reg_of(c, rm[k]), g.objs[k]) by {
        let o = g.objs[k];
        if k < m.allocs@.len() {
            assert(o == glob_obj(m, e, k as nat));
            if let GlobalAlloc::Memory(a) = m.allocs@[k].alloc { lemma_gbytes(m, e, z, a); }
        } else {
            let h = k - m.allocs@.len();
            assert(o == z.xs[h]);
            assert forall|j: int| 0 <= j < o.bytes.len() implies bok(rm, Cell::W, #[trigger] o.bytes[j]) by { assert(points(0, 0, z.xs[h].bytes[j])); }
        }
        lemma_wbs_vok(c, rm, g, o.bytes);
        assert(cut(c.regs@[0], 0, o.size) =~= fill(Cell::W, o.size));
    }
}

/// The arguments are as `given` has them.
proof fn lemma_given(c: Cert, m: MirCrate, e: EEnv, i: nat, z: Given)
    requires
        loaded(m, e, i, z),
    ensures
        vsok(c, rm0(m, z), mem0(m, e, z), given(m, body_at(m, i)), z.vs),
{
    let (rm, g, ks) = (rm0(m, z), mem0(m, e, z), given(m, body_at(m, i)));
    assert forall|k: int| 0 <= k < ks.len() implies vok(c, rm, g, #[trigger] ks[k], z.vs[k].bs) by {
        let bs = z.vs[k].bs;
        assert forall|j: int| 0 <= j < bs.len() implies bok(rm, Cell::W, #[trigger] bs[j]) by { assert(points(m.allocs@.len(), m.allocs@.len() + z.xs.len(), bs[j])); }
        lemma_wbs_vok(c, rm, g, bs);
    }
}

/// The first frame.
proof fn lemma_begin(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, i: nat, z: Given, q0: nat) -> (ls: Seq<Seq<Cb>>)
    requires
        closed(m, w),
        cert_ok(c, m, w, src, dc, i, q0),
        loaded(m, e, i, z),
        on(w.s@, i),
    ensures
        i < m.insts@.len() ==> (m.insts@[i as int].body matches Some(b) ==> enter_to(m, b, clsss(given(m, b)), ls)),
        start(m, e, i, z) matches Ok(cf) ==> exists|rm: Rm, qs: Seq<nat>| #[trigger] live_ok(c, rm, m, w, src, dc, e, qs, cf) && labs(c, rm, cf.mem) == labs(c, rm0(m, z), mem0(m, e, z)) + ls,
{
    let (g, rm) = (mem0(m, e, z), rm0(m, z));
    let b = body_at(m, i);
    let ls = qof(c, q0).ls@;
    lemma_gmok(c, m, e, i, z);
    assert(fn_ok(m, w, i));
    lemma_qls(c, m, w, src, dc, q0);
    let ks = given(m, b);
    lemma_given(c, m, e, i, z);
    lemma_aenter(c, rm, m, e, g, b, ls, ks, z.vs, i, None, None);
    lemma_glob_mem_ok(m, w, e, i, z);
    if let Ok(cf) = start(m, e, i, z) {
        let f = cf.stk[0];
        let rn = rm + nats(ls);
        assert(enter(m, e, g, i, b, z.vs, None, None) == Ok::<(Mem, EFr), Er>((cf.mem, f)));
        let qs = seq![q0];
        assert(cf.stk =~= seq![f]);
        assert(stko(c, rn, m, dc, cf.mem, qs, cf.stk));
        assert(live_ok(c, rn, m, w, src, dc, e, qs, cf));
    }
    lcl(c, m, b, ls)
}

proof fn lemma_glob_mem_ok(m: MirCrate, w: Wit, e: EEnv, i: nat, z: Given)
    requires
        closed(m, w),
        on(w.s@, i),
        loaded(m, e, i, z),
    ensures
        start(m, e, i, z) matches Ok(cf) ==> ci(m, w, cf.mem, cf.stk) && well(cf.mem),
{
    let (g, n) = (mem0(m, e, z), m.allocs@.len());
    crate::sem_eff_okr::lemma_glob_mem(m, w, e);
    assert forall|k: int| 0 <= k < g.objs.len() && known(m, w, k as nat) implies cl(m, w, (#[trigger] g.objs[k]).bytes) by {
        if k < n { assert(g.objs[k] == crate::sem_eff_ev::glob_mem(m, e).objs[k]); } else {
            assert(g.objs[k] == z.xs[k - n]);
            assert forall|j: int| 0 <= j < g.objs[k].bytes.len() implies crate::sem_eff_okp::bok(m, w, #[trigger] g.objs[k].bytes[j]) by { assert(points(0, 0, z.xs[k - n].bytes[j])); }
        }
    }
    assert forall|k: int| 0 <= k < z.vs.len() implies cl(m, w, (#[trigger] z.vs[k]).bs) by {
        assert forall|j: int| 0 <= j < z.vs[k].bs.len() implies crate::sem_eff_okp::bok(m, w, #[trigger] z.vs[k].bs[j]) by { assert(points(n, n + z.xs.len(), z.vs[k].bs[j])); }
    }
    lemma_gwell(m, e, i, z);
    assert(fn_ok(m, w, i));
    crate::sem_eff_oks::lemma_enter(m, w, e, mem0(m, e, z), i, z.vs, None, None);
    crate::sem_eff_keep::thm_enter_well(m, e, mem0(m, e, z), i, body_at(m, i), z.vs, None, None);
}

/// Memory is the same in two runs as its cells say: here, twice the same run.
proof fn lemma_mok_ml(c: Cert, rm: Rm, mem: Mem)
    requires
        mok(c, rm, mem),
    ensures
        ml(labs(c, rm, mem), mem, mem),
{
    assert forall|k: int| 0 <= k < rm.len() implies lo(#[trigger] labs(c, rm, mem)[k], mem.objs[k].bytes, mem.objs[k].bytes) by {
        assert(rm[k] < c.regs@.len());
        lemma_vok_lo(c, rm, mem, cut(reg_of(c, rm[k]), 0, mem.objs[k].size), mem.objs[k].bytes);
    }
}

// ------------------------------------------------------------------ the theorem

/// **A checked certificate gives the rules of the program's run.**
pub proof fn theorem_cert(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, i: nat, z: Given, q0: nat, n: nat)
    requires
        closed(m, w),
        on(w.s@, i),
        cert_ok(c, m, w, src, dc, i, q0),
        loaded(m, e, i, z),
    ensures
        prog_to(dc, prog_fed(src, m, e, i, z, n), m, e, i, z, n),
{
    let se = prog_fed(src, m, e, i, z, n);
    let g = mem0(m, e, z);
    let lm = labs(c, rm0(m, z), g);
    let ls = lemma_begin(c, m, w, src, dc, e, i, z, q0);
    lemma_gmok(c, m, e, i, z);
    lemma_mok_ml(c, rm0(m, z), g);
    lemma_given(c, m, e, i, z);
    let ks = clsss(given(m, body_at(m, i)));
    lemma_vls_self(c, rm0(m, z), g, given(m, body_at(m, i)), z.vs);
    if let Ok(cf) = start(m, e, i, z) {
        let (rm, qs) = choose|rm: Rm, qs: Seq<nat>| #[trigger] live_ok(c, rm, m, w, src, dc, e, qs, cf) && labs(c, rm, cf.mem) == lm + ls;
        lemma_arun(c, rm, m, w, src, dc, e, se, qs, cf, n);
    }
    assert(prog_by(dc, se, m, e, i, z, n, lm, ks, ls));
}

/// **Secrets do not reach what an attacker sees.** `m` is the program, `w` its closed set of fns, `c` a certificate; all three are
/// checked by running code. `src` are the fns whose reads are secret, `dc` the declassifiers. Two runs whose environments differ only
/// in what the secret reads deliver show the same, up to a release.
pub proof fn theorem_secrets(c: Cert, m: MirCrate, w: Wit, src: Set<nat>, dc: Set<nat>, e: EEnv, f: EEnv, i: nat, z: Given, q0: nat, n: nat)
    requires
        closed(m, w),
        on(w.s@, i),
        cert_ok(c, m, w, src, dc, i, q0),
        loaded(m, e, i, z),
        ef(prog_fed(src, m, e, i, z, n), e, f),
    ensures
        quiet2(prog_fed(src, m, e, i, z, n), prog_sh(dc, m, e, i, z, n), prog_sh(dc, m, f, i, z, n), prog_out(m, e, i, z, n), prog_out(m, f, i, z, n)),
{
    theorem_cert(c, m, w, src, dc, e, i, z, q0, n);
    theorem_quiet(src, dc, m, e, f, i, z, n);
}

} // verus!
