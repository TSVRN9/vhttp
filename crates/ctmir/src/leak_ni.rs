//! **Noninterference of a program** under `sem_eff`: two runs whose environments differ only in the bytes that the secret reads deliver
//! show the same (`sem_leak`), make the same exchanges but for those bytes, and end alike, up to the first release that differs. The
//! premise is a predicate on the first run (`prog_to`): every step meets the rules at some classes of its memory.
#[allow(unused_imports)]
use crate::leak_call::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_leaves::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_rval::*;
#[allow(unused_imports)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_sys::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, find, inst_idx, layout, offs_of, rigid};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[allow(unused_imports)]
use crate::sem_leak::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use crate::leak_term::*;
#[allow(unused_imports)]
use crate::leak_step::*;
#[allow(unused_imports)]
use crate::leak_rv::*;
#[allow(unused_imports)]
use crate::leak_ob::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the claim

/// The run ended undefined.
pub open spec fn bad(o: EOut) -> bool { o matches EOut::Stop(Er::Ub(_), _) }

/// **What two runs that show `s` and `t` and end in `o` and `p` owe each other.**
pub open spec fn quiet2(se: Set<nat>, s: Seq<Sh>, t: Seq<Sh>, o: EOut, p: EOut) -> bool { bad(o) || bad(p) || parted(s, t) || s == t && er(se, o, p) }

/// One of the fns `src` runs.
pub open spec fn asks(src: Set<nat>, stk: Seq<EFr>) -> bool { exists|i: int| 0 <= i < stk.len() && src.contains((#[trigger] stk[i]).inst) }

/// The exchange only fills a buffer: `read` and `getrandom`.
pub open spec fn feeds(q: IoCall) -> bool { q.nr == 0 || q.nr == 318 }

/// **The secret exchanges** of `n` steps from `c`: what is read, from a file or as random bytes, while one of the fns `src` runs.
pub open spec fn fed(src: Set<nat>, m: MirCrate, e: EEnv, c: Cfg, n: nat) -> Set<nat>
    decreases n,
{
    if n == 0 { Set::empty() } else {
        match step(m, e, c) {
            St::Go(c1) => {
                let rest = fed(src, m, e, c1, (n - 1) as nat);
                // a step makes one exchange at most
                if asks(src, c.stk) && c1.io.len() > c.io.len() && feeds(c1.io[c.io.len() as int].0) { rest.insert(c.io.len()) } else { rest }
            },
            St::Halt(_) => Set::empty(),
        }
    }
}

/// **What `insts[i]` is started with**, beside the globals: objects of its own after them, and its arguments. For the server these are the
/// allocator's records, and the address of the records and the constant-time mode (`crates/rt/src/start.s`).
pub struct Given { pub xs: Seq<Obj>, pub vs: Seq<EV> }

/// The memory at the start.
pub open spec fn mem0(m: MirCrate, e: EEnv, z: Given) -> Mem { let g = glob_mem(m, e); Mem { objs: g.objs + z.xs, ..g } }

/// The run of `insts[i]` from there.
pub open spec fn prog_out(m: MirCrate, e: EEnv, i: nat, z: Given, n: nat) -> EOut { eff_run(m, e, i, z.vs, mem0(m, e, z), seq![], n) }

/// Where the program starts, if it can.
pub open spec fn start(m: MirCrate, e: EEnv, i: nat, z: Given) -> Result<Cfg, Er> {
    if i >= m.insts@.len() { Err(Er::Unsup) } else {
        match (m.insts@[i as int].kind, m.insts@[i as int].body) {
            (InstanceKind::Item | InstanceKind::Shim, Some(b)) => match enter(m, e, mem0(m, e, z), i, b, z.vs, None, None) { Ok((m1, f)) => Ok(Cfg { mem: m1, stk: seq![f], io: seq![] }), Err(r) => Err(r) },
            _ => Err(Er::Unsup),
        }
    }
}

pub open spec fn prog_sh(dc: Set<nat>, m: MirCrate, e: EEnv, i: nat, z: Given, n: nat) -> Seq<Sh> { match start(m, e, i, z) { Ok(c) => run_sh(dc, m, e, c, n), Err(_) => seq![] } }

pub open spec fn prog_fed(src: Set<nat>, m: MirCrate, e: EEnv, i: nat, z: Given, n: nat) -> Set<nat> { match start(m, e, i, z) { Ok(c) => fed(src, m, e, c, n), Err(_) => Set::empty() } }

// ------------------------------------------------------------------ its premise

/// `n` steps from `c` meet the rules, from classes `lm`.
pub open spec fn run_to(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, c: Cfg, lm: Lm, n: nat) -> bool
    decreases n,
{
    n > 0 ==> exists|l2: Lm| #[trigger] step_to(dc, se, m, e, c, lm, l2) && (step(m, e, c) matches St::Go(c1) ==> run_to(dc, se, m, e, c1, l2, (n - 1) as nat))
}

/// The first memory has classes `lm`, the arguments `ks`, and the entry's locals `ls`.
pub open spec fn prog_by(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, i: nat, z: Given, n: nat, lm: Lm, ks: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>) -> bool {
    &&& ml(lm, mem0(m, e, z), mem0(m, e, z)) && vls(ks, z.vs, z.vs)
    &&& i < m.insts@.len() ==> (m.insts@[i as int].body matches Some(b) ==> enter_to(m, b, ks, ls))
    &&& start(m, e, i, z) matches Ok(c) ==> run_to(dc, se, m, e, c, lm + ls, n)
}

/// **The rules hold on the program's first `n` steps**, at some classes.
pub open spec fn prog_to(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, i: nat, z: Given, n: nat) -> bool { exists|lm: Lm, ks: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>| #[trigger] prog_by(dc, se, m, e, i, z, n, lm, ks, ls) }

// ------------------------------------------------------------------ the proof

proof fn lemma_parted_push(x: Sh, s: Seq<Sh>, t: Seq<Sh>)
    requires
        parted(s, t),
    ensures
        parted(seq![x] + s, seq![x] + t),
{
    let k = choose|k: int| 0 <= k < s.len() && k < t.len() && s.take(k) == t.take(k) && #[trigger] s[k].stk == t[k].stk && s[k].ob == t[k].ob && s[k].free != t[k].free;
    let (a, b) = (seq![x] + s, seq![x] + t);
    assert(a[k + 1] == s[k] && b[k + 1] == t[k]);
    assert(a.take(k + 1) =~= seq![x] + s.take(k));
    assert(b.take(k + 1) =~= seq![x] + t.take(k));
}

pub proof fn lemma_run(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, c: Cfg, d: Cfg, n: nat)
    requires
        ef(se, e, f),
        cr(se, lm, c, d),
        run_to(dc, se, m, e, c, lm, n),
    ensures
        quiet2(se, run_sh(dc, m, e, c, n), run_sh(dc, m, f, d, n), run(m, e, c, n), run(m, f, d, n)),
    decreases n,
{
    hide(step);
    hide(step_to);
    hide(ml);
    hide(ioq);
    if n > 0 {
        let j = (n - 1) as nat;
        let l2 = choose|l2: Lm| #[trigger] step_to(dc, se, m, e, c, lm, l2) && (step(m, e, c) matches St::Go(c1) ==> run_to(dc, se, m, e, c1, l2, j));
        let (x, y) = (step_sh(dc, m, e, c), step_sh(dc, m, f, d));
        let (s, t) = (run_sh(dc, m, e, c, n), run_sh(dc, m, f, d, n));
        lemma_step_ob(dc, se, m, e, f, lm, l2, c, d);
        assert(x.stk == c.stk && y.stk == d.stk);
        assert(s[0] == x && t[0] == y);
        if !undef(step(m, e, c)) && !undef(step(m, f, d)) {
            if x.free != y.free {
                assert(s.take(0) =~= t.take(0));
                assert(s[0].stk == t[0].stk);
            } else {
                lemma_step(dc, se, m, e, f, lm, l2, c, d);
                assert(x == y);
                if let (St::Go(c1), St::Go(d1)) = (step(m, e, c), step(m, f, d)) {
                    lemma_run(dc, se, m, e, f, l2, c1, d1, j);
                    if parted(run_sh(dc, m, e, c1, j), run_sh(dc, m, f, d1, j)) { lemma_parted_push(x, run_sh(dc, m, e, c1, j), run_sh(dc, m, f, d1, j)); }
                }
            }
        }
    }
}

/// **The theorem.** `src` are the fns whose reads are secret, `dc` the declassifiers. If the program's run in `e` meets the rules,
/// then its run in any environment that differs from `e` only in what the secret reads deliver shows the same, up to a release.
pub proof fn theorem_quiet(src: Set<nat>, dc: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, i: nat, z: Given, n: nat)
    requires
        ef(prog_fed(src, m, e, i, z, n), e, f),
        prog_to(dc, prog_fed(src, m, e, i, z, n), m, e, i, z, n),
    ensures
        quiet2(prog_fed(src, m, e, i, z, n), prog_sh(dc, m, e, i, z, n), prog_sh(dc, m, f, i, z, n), prog_out(m, e, i, z, n), prog_out(m, f, i, z, n)),
{
    hide(start);
    hide(run);
    hide(run_sh);
    hide(run_to);
    hide(fed);
    hide(enter_to);
    hide(ml);
    let se = prog_fed(src, m, e, i, z, n);
    let (lm, ks, ls) = choose|lm: Lm, ks: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>| #[trigger] prog_by(dc, se, m, e, i, z, n, lm, ks, ls);
    lemma_start(dc, se, m, e, f, i, z, n, lm, ks, ls);
    lemma_open_prog(m, e, i, z, n);
    lemma_open_prog(m, f, i, z, n);
    if let (Ok(c), Ok(d)) = (start(m, e, i, z), start(m, f, i, z)) { lemma_run(dc, se, m, e, f, lm + ls, c, d, n); }
}

proof fn lemma_open_prog(m: MirCrate, e: EEnv, i: nat, z: Given, n: nat)
    ensures
        prog_out(m, e, i, z, n) == match start(m, e, i, z) { Ok(c) => run(m, e, c, n), Err(r) => EOut::Stop(r, seq![]) },
{
    hide(enter);
    hide(run);
    hide(glob_mem);
}

proof fn lemma_start(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, i: nat, z: Given, n: nat, lm: Lm, ks: Seq<Seq<Cb>>, ls: Seq<Seq<Cb>>)
    requires
        ef(se, e, f),
        prog_by(dc, se, m, e, i, z, n, lm, ks, ls),
    ensures
        match (start(m, e, i, z), start(m, f, i, z)) { (Ok(c), Ok(d)) => cr(se, lm + ls, c, d), (r, s) => ub(r) || ub(s) || (r is Err && s is Err && r->Err_0 == s->Err_0) },
{
    hide(enter);
    hide(enter_to);
    hide(ml);
    hide(run_to);
    hide(glob_mem);
    let g = mem0(m, e, z);
    lemma_glob(m, e, f);
    if i < m.insts@.len() {
        let x = m.insts@[i as int];
        if (x.kind is Item || x.kind is Shim) && x.body is Some {
            lemma_enter(m, e, f, lm, g, g, i, x.body->Some_0, z.vs, z.vs, None, None, ks, ls);
        }
    }
}

/// The globals do not depend on the environment's answers.
proof fn lemma_glob(m: MirCrate, e: EEnv, f: EEnv)
    requires
        ee(e, f),
    ensures
        glob_mem(m, e) == glob_mem(m, f),
{
    hide(alloc_bytes);
    assert forall|k: int| 0 <= k < m.allocs@.len() implies glob_obj(m, e, k as nat) == #[trigger] glob_obj(m, f, k as nat) by {
        if let GlobalAlloc::Memory(a) = m.allocs@[k].alloc { lemma_alloc_bytes(m, e, f, a); }
    }
    assert(glob_mem(m, e).objs =~= glob_mem(m, f).objs);
}

} // verus!
