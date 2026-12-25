//! **A typed read from a seen object** (docs/x86/bytes.md §1): the value is, byte for byte, what the machine has there, for a value of any type.
//!
//! MIR takes the bytes of a pointer that it reads as numbers from `EEnv::num`; the simulation chooses the machine's bytes for them (`shows`). So there is no case
//! in which an integer read is refused, and none for the type: `ctmir::sem_eff_kept::thm_get` says that a typed copy keeps, forgets or strips bytes and does nothing else.
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
use crate::ef_go::Nums;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{lemma_part, lemma_phase, thm_load};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::state::MState;
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::state::le_bytes;
use crate::tv_log::log_read;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{lemma_lmem_ext, lmem, log_in};
use crate::tv_mem::{Rg, Wr};
#[cfg(verus_keep_ghost)]
use crate::tv_sym::{n_ok, pin};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_wrote::lemma_le_byte;
use ctmir::mir::{MirCrate, Ty};
use ctmir::sem_eff::{EEnv, Mem, Pl, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec_pv, load, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{get, has_prov};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_kept::{read1, thm_get};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_noptr::{noptr, thm_noptr};
use ctmir::sem_eff_noptr::x_noptr;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_szal, Cx};
#[cfg(verus_keep_ghost)]
use crate::ef_bare::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::target;
use vstd::prelude::*;

verus! {

/// The numbers `f` for a read of `n` bytes at `p` are the bytes that the machine has at `x`, where bytes of pointers are.
pub open spec fn shows(f: Nums, mem: Mem, p: PV, s: MState, x: u64, n: nat) -> bool {
    target(mem, p, n) matches Some((id, d)) ==> forall|i: int| 0 <= i < n && has_prov(mem.objs[id as int].bytes[d + i]) ==> #[trigger] f(mem, p)[i] == s.mem[wrap(x + i)]
}

/// Bytes read are represented if those in memory are.
pub proof fn lemma_read_rep(kn: Known, mem: Mem, l: Lie, bs: Seq<AB>, ph: nat, rd: spec_fn(int) -> u8, ns: Seq<u8>, y: Seq<AB>)
    requires
        bytes_rep(kn, mem, l, bs, ph, rd), y.len() == bs.len(), forall|i: int| 0 <= i < bs.len() && has_prov(bs[i]) ==> #[trigger] ns[i] == rd(i),
        forall|i: int| 0 <= i < bs.len() ==> read1(bs[i], ns[i], #[trigger] y[i]),
    ensures bytes_rep(kn, mem, l, y, ph, rd),
{
    hide(ptr_rep);
    assert forall|i: int| 0 <= i < y.len() implies #[trigger] byte_rep(kn, mem, l, y, ph, i, rd) by {
        assert(byte_rep(kn, mem, l, bs, ph, i, rd));
        assert(read1(bs[i], ns[i], y[i]));
        if has_prov(y[i]) && word_at(y, ph, i) is Some {
            let j = word_of(ph, i);
            let (w, z) = (y.subrange(j, j + 8), bs.subrange(j, j + 8));
            assert forall|k: int| 0 <= k < 8 implies w[k] == z[k] by {
                assert(has_prov(w[k]));
                assert(read1(bs[j + k], ns[j + k], y[j + k]));
            }
            assert(w =~= z);
        }
    }
}

/// **A typed read at `p`, for which the machine has the word `x`.**
pub proof fn thm_read(kn: Known, l: Lie, s: MState, m: MirCrate, e: EEnv, mem: Mem, pl: Pl, x: u64)
    requires
        mem_rep(kn, mem, l, s), ptr_rep(kn, mem, l, pl.p, x as nat), get(m, e, mem, pl) is Ok, e.num is Some,
        szal(m, pl.ty) matches Some((n, _)) ==> n > 0 && shows(e.num->Some_0, mem, pl.p, s, x, n),
    ensures bytes_rep(kn, mem, l, get(m, e, mem, pl)->Ok_0.bs, pl.p.addr, mem_rd(s.mem, x as int)),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(bytes_rep);
    let (n, al) = szal(m, pl.ty)->Some_0;
    thm_get(m, e, mem, pl);
    thm_load(kn, mem, l, s, e.strict, pl.p, n, al, x as nat);
    let (id, d) = target(mem, pl.p, n)->Some_0;
    assert(load(e.strict, mem, pl.p, n, al)->Ok_0 =~= mem.objs[id as int].bytes.subrange(d as int, d as int + n));
    lemma_read_rep(kn, mem, l, load(e.strict, mem, pl.p, n, al)->Ok_0, pl.p.addr, mem_rd(s.mem, x as int), (e.num->Some_0)(mem, pl.p), get(m, e, mem, pl)->Ok_0.bs);
}

// ---- the chunks ----

/// `bs`, whose byte 0 has the address `ph`, is what the machine has at the word `x` after the writes `log`. `plain`: no byte is one of a pointer; otherwise `ph` is
/// a multiple of 8, and the words of the value are words of memory.
pub open spec fn src(v: Vw, ns: Seq<Node>, q: Rho, log: Seq<Wr>, x: usize, bs: Seq<AB>, ph: nat, plain: bool) -> bool {
    &&& bytes_rep(v.kn, v.mem, v.l, bs, ph, mem_rd(lmem(ns, q, log), val(ns, q, x) as int))
    &&& if plain { forall|i: int| 0 <= i < bs.len() ==> !has_prov(#[trigger] bs[i]) } else { ph % 8 == 0 }
}

/// The bytes of the number that `k` bytes of memory hold are those bytes.
pub proof fn lemma_le_rd(m: Map<u64, u8>, a: u64, off: nat, k: nat, w: u64, i: int)
    requires 0 <= i < k <= 8, w == le_bytes(m, wrap(a + off), k),
    ensures byte_of(w, i) == mem_rd(m, a as int)(off + i),
{
    hide(wrap);
    hide(byte_of);
    hide(le_bytes);
    lemma_le_byte(m, wrap(a + off), k, i);
    crate::ef_place::lemma_wrap_id(i as u64);
    crate::ef_place::lemma_wraps(a + off, i);
    assert(a + off + i == a + (off + i));
}

/// Bytes without provenance are those of the number.
proof fn lemma_bare_bytes(v: Vw, bs: Seq<AB>, ph: nat, off: nat, k: nat, w: u64, f: spec_fn(int) -> u8)
    requires off + k <= bs.len(), bytes_rep(v.kn, v.mem, v.l, bs, ph, f), forall|i: int| 0 <= i < bs.len() ==> !has_prov(#[trigger] bs[i]), forall|i: int| 0 <= i < k ==> #[trigger] byte_of(w, i) == f(off + i),
    ensures forall|i: int| 0 <= i < k ==> #[trigger] bs.subrange(off as int, (off + k) as int)[i] is Un || bs.subrange(off as int, (off + k) as int)[i] == AB::By(byte_of(w, i), None),
{
    hide(ptr_rep);
    hide(byte_of);
    let u = bs.subrange(off as int, (off + k) as int);
    assert forall|i: int| 0 <= i < k implies #[trigger] u[i] is Un || u[i] == AB::By(byte_of(w, i), None) by {
        assert(byte_rep(v.kn, v.mem, v.l, bs, ph, off + i, f));
        assert(!has_prov(bs[off + i]));
        assert(byte_of(w, i) == f(off + i));
    }
}

/// The `k` bytes from `off` on are the term `t`.
proof fn lemma_chunk(v: Vw, ns: Seq<Node>, q: Rho, log: Seq<Wr>, x: usize, bs: Seq<AB>, ph: nat, plain: bool, off: nat, k: nat, t: usize)
    requires
        src(v, ns, q, log, x, bs, ph, plain), off + k <= bs.len(), k <= 8, !plain ==> k == 8 && off % 8 == 0,
        val(ns, q, t) == le_bytes(lmem(ns, q, log), wrap(val(ns, q, x) + off), k),
    ensures ck_ok(v, ns, q, Ck { n: k as usize, k: if plain { CK::Int(t) } else { CK::Word(t) } }, bs.subrange(off as int, (off + k) as int)),
{
    hide(ptr_rep);
    hide(lmem);
    hide(val);
    hide(byte_of);
    hide(le_bytes);
    let (m, a, w, u) = (lmem(ns, q, log), val(ns, q, x), val(ns, q, t), bs.subrange(off as int, (off + k) as int));
    let (f, g) = (mem_rd(m, a as int), |i: int| byte_of(w, i));
    assert forall|i: int| 0 <= i < k implies #[trigger] g(i) == f(off + i) by { lemma_le_rd(m, a, off, k, w, i); }
    if plain {
        assert forall|i: int| 0 <= i < k implies #[trigger] byte_of(w, i) == f(off + i) by { assert(g(i) == f(off + i)); }
        lemma_bare_bytes(v, bs, ph, off, k, w, f);
    } else {
        lemma_part(v.kn, v.mem, v.l, bs, ph, off as int, k as int, f, g);
        lemma_phase(v.kn, v.mem, v.l, u, (ph + off) as nat, 0, g);
    }
}

/// The largest of 8, 4, 2 and 1 bytes that `left` has.
fn width(left: usize) -> (r: u8)
    requires left > 0,
    ensures n_ok(r), r <= left, left >= 8 ==> r == 8,
{
    if left >= 8 { 8 } else if left >= 4 { 4 } else if left >= 2 { 2 } else { 1 }
}

/// **The bytes `off .. n` of what is at `x`** as chunks, of which one has no value (`CK::Any`) where no permission of the path and no region covers it, or a write may have been to it. Refused: more than `fuel` chunks; and, not `plain`, what is no
/// whole word.
pub fn loaded(a: &mut Arena, fs: &Vec<Fact>, log: &Vec<Wr>, x: usize, off: usize, n: usize, plain: bool, fuel: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), old(a).has(x), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, log@), off <= n,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(cs) ==> cks_in(final(a).ns@, cs@) && forall|v: Vw, q: Rho, lay: Layout, s0: MState, bs: Seq<AB>, ph: nat|
            #![trigger pin(q, lay, s0), src(v, old(a).ns@, q, log@, x, bs, ph, plain)]
            pin(q, lay, s0) && no_x(q.gs) && facts_ok(old(a).ns@, q, fs@) && src(v, old(a).ns@, q, log@, x, bs, ph, plain) && bs.len() == n
                ==> cks_ok(v, final(a).ns@, q, cs@, bs.skip(off as int)),
    decreases fuel,
{
    hide(pin);
    hide(le_bytes);
    hide(lmem);
    hide(ck_ok);
    hide(bytes_rep);
    hide(op_val);
    let ghost a0 = *a;
    if off == n { return Some(Vec::new()); }
    if fuel == 0 || off % 8 != 0 && !plain { return None; }
    let k = width(n - off);
    if !plain && k != 8 { return None; }
    let at = bin_c(a, Op::Add, x, off as u64, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); lemma_facts(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), log@); }
    let o = crate::ef_bare::log_bare(a, fs, log, at, k);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a1, a2); lemma_ext(a0, a2); lemma_facts(a0, a2, fs@); lemma_lmem_ext(a0, a2, rho0(), log@); }
    let mut cs = loaded(a, fs, log, x, off + k as usize, n, plain, fuel - 1)?;
    let ghost l = cs@;
    let c = Ck { n: k as usize, k: match o { Some(t) => if plain { CK::Int(t) } else { CK::Word(t) }, None => CK::Any } };
    cs.insert(0, c);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_ck_ext(a2, *a, c);
        assert(cs@ =~= seq![c] + l && cs@.drop_first() =~= l);
        assert forall|i: int| 0 <= i < cs@.len() implies ck_in(a.ns@, #[trigger] cs@[i]) by { if i > 0 { assert(cs@[i] == l[i - 1]); } }
        assert forall|v: Vw, q: Rho, lay: Layout, s0: MState, bs: Seq<AB>, ph: nat| #![trigger pin(q, lay, s0), src(v, a0.ns@, q, log@, x, bs, ph, plain)]
            pin(q, lay, s0) && no_x(q.gs) && facts_ok(a0.ns@, q, fs@) && src(v, a0.ns@, q, log@, x, bs, ph, plain) && bs.len() == n
                implies cks_ok(v, a.ns@, q, cs@, bs.skip(off as int)) by {
            lemma_lmem_ext(a0, a1, q, log@);
            lemma_lmem_ext(a0, a2, q, log@);
            assert(val(a1.ns@, q, at) == wrap(val(a0.ns@, q, x) + off)) by { reveal(op_val); }
            assert(src(v, a2.ns@, q, log@, x, bs, ph, plain));
            let e = bs.skip(off as int);
            assert(e.take(k as int) =~= bs.subrange(off as int, off + k));
            if let Some(t) = o { lemma_chunk(v, a2.ns@, q, log@, x, bs, ph, plain, off as nat, k as nat, t); } else { assert(ck_ok(v, a2.ns@, q, c, e.take(k as int))) by { reveal(ck_ok); } }
            assert(e.skip(k as int) =~= bs.skip(off + k));
            assert(ck_ok(v, a.ns@, q, c, e.take(k as int)));
        }
    }
    Some(cs)
}

/// Facts keep their meaning in a larger arena.
proof fn lemma_facts(a: Arena, b: Arena, fs: Seq<Fact>)
    requires ext(a, b), facts_in(a.ns@, fs),
    ensures facts_in(b.ns@, fs), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs) ==> facts_ok(b.ns@, q, fs),
{
    crate::tv_cut::lemma_facts_ext(a, b, fs);
}

// ---- a typed read ----

/// The value read is what `loaded` asks for.
proof fn lemma_read_src(m: MirCrate, e: EEnv, v: Vw, ns: Seq<Node>, q: Rho, log: Seq<Wr>, x: usize, s: MState, p: Pl, np: bool, g: nat)
    requires
        mem_rep(v.kn, v.mem, v.l, s), s.mem == lmem(ns, q, log), ptr_rep(v.kn, v.mem, v.l, p.p, val(ns, q, x) as nat), get(m, e, v.mem, p) is Ok,
        szal(m, p.ty) matches Some((n, al)) && n > 0 && (np || (al > 0 && al % 8 == 0)), np ==> noptr(m, p.ty, g),
        e.num matches Some(f) && shows(f, v.mem, p.p, s, val(ns, q, x), szal(m, p.ty)->Some_0.0),
    ensures get(m, e, v.mem, p)->Ok_0.bs.len() == szal(m, p.ty)->Some_0.0, src(v, ns, q, log, x, get(m, e, v.mem, p)->Ok_0.bs, p.p.addr, np),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(bytes_rep);
    hide(lmem);
    hide(get);
    let (n, al) = szal(m, p.ty)->Some_0;
    thm_read(v.kn, v.l, s, m, e, v.mem, p, val(ns, q, x));
    thm_get(m, e, v.mem, p);
    if np { thm_noptr(m, e, v.mem, p, g); } else {
        assert(p.p.addr % al == 0);
        lemma_aligned(p.p.addr, al);
    }
}

/// **`sem_eff_ev::get` at the machine's word `x`**, of type `ty`: the chunks of the value. Refused: a type of size 0; one that may hold a pointer and is not aligned to 8 bytes;
/// more than `fuel` chunks; bytes that no permission of the path covers.
pub fn read_seen(a: &mut Arena, c: &Cx, fs: &Vec<Fact>, log: &Vec<Wr>, x: usize, ty: Ty, fuel: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), old(a).has(x), cx_ok(*c), facts_in(old(a).ns@, fs@), log_in(old(a).ns@, log@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(cs) ==> cks_in(final(a).ns@, cs@) && forall|v: Vw, q: Rho, lay: Layout, s0: MState, s: MState, e: EEnv, p: Pl|
            #![trigger pin(q, lay, s0), mem_rep(v.kn, v.mem, v.l, s), get(*c.m, e, v.mem, p)]
            pin(q, lay, s0) && no_x(q.gs) && facts_ok(old(a).ns@, q, fs@) && mem_rep(v.kn, v.mem, v.l, s) && s.mem == lmem(old(a).ns@, q, log@)
                && p.ty == ty && ptr_rep(v.kn, v.mem, v.l, p.p, val(old(a).ns@, q, x) as nat) && get(*c.m, e, v.mem, p) is Ok
                && (e.num matches Some(f) && shows(f, v.mem, p.p, s, val(old(a).ns@, q, x), szal(*c.m, ty)->Some_0.0))
                ==> cks_ok(v, final(a).ns@, q, cs@, get(*c.m, e, v.mem, p)->Ok_0.bs),
{
    let (n, al) = x_szal(c, ty)?;
    let np = x_noptr(c, ty, c.fuel);
    if n == 0 || !np && al % 8 != 0 { return None; }
    let ghost a0 = *a;
    let cs = loaded(a, fs, log, x, 0, n, np, fuel)?;
    proof {
        assert forall|v: Vw, q: Rho, lay: Layout, s0: MState, s: MState, e: EEnv, p: Pl|
            #![trigger pin(q, lay, s0), mem_rep(v.kn, v.mem, v.l, s), get(*c.m, e, v.mem, p)]
            pin(q, lay, s0) && no_x(q.gs) && facts_ok(a0.ns@, q, fs@) && mem_rep(v.kn, v.mem, v.l, s) && s.mem == lmem(a0.ns@, q, log@)
                && p.ty == ty && ptr_rep(v.kn, v.mem, v.l, p.p, val(a0.ns@, q, x) as nat) && get(*c.m, e, v.mem, p) is Ok
                && (e.num matches Some(f) && shows(f, v.mem, p.p, s, val(a0.ns@, q, x), szal(*c.m, ty)->Some_0.0))
                implies cks_ok(v, a.ns@, q, cs@, get(*c.m, e, v.mem, p)->Ok_0.bs) by {
            lemma_read_src(*c.m, e, v, a0.ns@, q, log@, x, s, p, np, c.fuel as nat);
            let bs = get(*c.m, e, v.mem, p)->Ok_0.bs;
            assert(bs.skip(0) =~= bs);
        }
    }
    Some(cs)
}

pub proof fn lemma_aligned(a: nat, al: nat)
    requires al > 0, a % al == 0, al % 8 == 0,
    ensures a % 8 == 0,
{
    let (k, j) = (a / al, al / 8);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, al as int);
    assert(a == 8 * (j * k)) by (nonlinear_arith) requires a == al * k, al == 8 * j;
}

} // verus!
