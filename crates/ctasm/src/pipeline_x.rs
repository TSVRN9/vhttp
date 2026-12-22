//! The pipeline's exec helpers (CT-ASM B5): a root's instance in the dumps, `inline_never`, the seed `seed_of` names
//! (`seed_core::seed_is`, from ctmir's declared labels and the parameters' kinds), the root's symbol (`root_symbol`, with
//! the clone check, or `no_symbol`), the image facts the entry witness needs, and one report line per manifest root.
#[cfg(verus_keep_ghost)]
use crate::elf::{covers, loaded, mem_byte, seg_hit, seg_idx};
use crate::elf::Image;
use crate::infer::infer;
use crate::isa::Gpr;
use crate::judge::check_cert;
#[cfg(verus_keep_ghost)]
use crate::judge::cert_ok;
#[cfg(verus_keep_ghost)]
use crate::pipeline::{absent_line, inline_never, line_ok, ok_line, root_absent, root_ok};
use crate::seed::{ArgAbi, ArgView, FnAbi, Loc, Seed, ViewLen};
#[cfg(verus_keep_ghost)]
use crate::seed::{abi_of, entry_ok, in_stack, pub_eq, rsp, seed_of};
use crate::seed_abi::abi_for;
use crate::seed_core::PKind;
#[cfg(verus_keep_ghost)]
use crate::seed_core::{go, kinds_of, layout_size, lemma_seed_wf, loc_n, param_kind, seed_core, seed_is, seed_spec, seed_wf, step, two40, wabs, words, ret_words};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::{img_low, lemma_covers_lt, lemma_entry_sat_witness, lemma_urange, urange};
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sound_thm::theorem_cert_ct;
#[cfg(verus_keep_ghost)]
use crate::taint::Cert;
#[cfg(verus_keep_ghost)]
use crate::theorem::{ct_asm, ctx_of, entry_sat, no_symbol, root_symbol, same_root_name};
#[cfg(verus_keep_ghost)]
use crate::sem::run_root;
use ctmir::json::bytes_eq;
use ctmir::look::{x_adt_row, x_inst_body, x_layout, x_rigid};
use ctmir::lower::FnInfo;
use ctmir::lower_fn::{attrs_of, param_names, root_inst, trim};
use ctmir::mir::{Body, MirCrate, Mutability, RigidTy, Ty};
use ctmir::pipeline::attrs_for;
#[cfg(verus_keep_ghost)]
use ctmir::pipeline::{declared, ghost_params, unit_ty};
use ctmir::policy::{decl_exec, Policy};
#[cfg(verus_keep_ghost)]
use ctmir::policy::{has, starts};
#[cfg(verus_keep_ghost)]
use ctmir::rel::{root_of, trim_spec, views};
#[cfg(verus_keep_ghost)]
use ctmir::sem::inst_body;
use ctmir::taint_x::x_fn_path;
#[cfg(verus_keep_ghost)]
use ctmir::text::{clean, lemma_clean_no_nl, no_nl};
use ctmir::text::{copy, dec, put, put_clean};
use vstd::prelude::*;

verus! {

/// Post evaluations `infer` may spend on one root (an operation count, not time).
pub const ASM_FUEL: u64 = 100_000_000;

// ---- the image facts the entry witness needs

pub proof fn lemma_seg_idx_hit(img: Image, b: u64, a: int, h: int, n: nat)
    requires 0 <= h < n <= img.segs@.len(), seg_hit(img, b, h, a),
    ensures seg_idx(img, b, a, n) >= 0,
    decreases n,
{
    if !seg_hit(img, b, (n - 1) as int, a) { lemma_seg_idx_hit(img, b, a, h, (n - 1) as nat); }
}

/// The image lies below 2^45 at base 0, and some image address to return to: `None` if there is none.
pub fn img_ret_x(img: &Image) -> (r: Option<u64>)
    ensures r matches Some(a) ==> img_low(*img, 0) && covers(*img, 0, a as int),
{
    let mut hit: Option<(u64, usize)> = None;
    let mut k: usize = 0;
    while k < img.segs.len()
        invariant
            k <= img.segs@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] img.segs@[j].vaddr as int + img.segs@[j].memsz as int + 0 <= 0x2000_0000_0000,
            hit matches Some((a, h)) ==> h < k && seg_hit(*img, 0, h as int, a as int),
        decreases img.segs.len() - k,
    {
        let s = &img.segs[k];
        if s.vaddr > 0x2000_0000_0000 || s.memsz > 0x2000_0000_0000 - s.vaddr { return None; }
        if hit.is_none() && s.memsz > 0 { hit = Some((s.vaddr, k)); }
        k += 1;
    }
    match hit {
        Some((a, h)) => {
            proof { lemma_seg_idx_hit(*img, 0, a as int, h as int, img.segs@.len()); }
            Some(a)
        },
        None => None,
    }
}

/// `entry_sat` for a well-formed seed on an image below 2^45: the loaded memory at base 0 as the witness's `mem0`.
pub proof fn lemma_entry_sat0(img: Image, sym: u64, seed: Seed, d: nat, ret: u64)
    requires
        img_low(img, 0), covers(img, 0, ret as int), seed_wf(seed.views@, seed.stack_args as nat),
        d < 0x100_0000_0000, seed.views@.len() < 64,
    ensures entry_sat(img, sym, seed, d),
{
    let b: u64 = 0;
    let n = img.segs@.len();
    let dom = urange(0, 0x2000_0000_0000).filter(|a: u64| covers(img, b, a as int));
    let mem0 = Map::<u64, u8>::new(dom,
        |a: u64| match mem_byte(img, b, a as int, img.rels@.len()) { Some(v) => v, None => 0u8 });
    let w0 = dom.filter(|a: u64| img.segs@[seg_idx(img, b, a as int, n)].w
        && !((b as int + img.relro_lo as int) <= (a as int) && (a as int) < (b as int + img.relro_hi as int)));
    assert forall|k: int| 0 <= k < n implies #[trigger] img.segs@[k].vaddr as int + img.segs@[k].memsz as int + b as int <= crate::elf::two64() by {}
    assert forall|a: u64| #[trigger] covers(img, b, a as int) implies dom.contains(a) by {
        lemma_covers_lt(img, b, a as int);
        lemma_urange(0, 0x2000_0000_0000, a);
    }
    assert(loaded(img, b, mem0, w0));
    assert forall|a: u64| #[trigger] mem0.dom().contains(a) implies (a as int) < 0x2000_0000_0000 by {
        lemma_urange(0, 0x2000_0000_0000, a);
    }
    lemma_entry_sat_witness(img, sym, seed, d, b, mem0, w0, ret);
}

/// `entry_ok` reads a seed only through its views.
#[verifier::spinoff_prover]
pub proof fn lemma_entry_cong(img: Image, b: u64, sym: u64, ret: u64, s1: Seed, s2: Seed, d: nat, x: MState)
    requires s1.pub_bytes@ == s2.pub_bytes@, s1.views@ == s2.views@, s1.stack_args == s2.stack_args, entry_ok(img, b, sym, ret, s2, d, x),
    ensures entry_ok(img, b, sym, ret, s1, d, x),
{
    let vs = s1.views@;
    assert forall|a: u64| #[trigger] in_stack(x, s1, d, a)
        implies x.mem.dom().contains(a) && x.wr.contains(a) && !crate::seed::in_image(img, b, a) by {
        assert(in_stack(x, s2, d, a));
    }
    assert forall|k: int, a: u64| 0 <= k < vs.len() && #[trigger] crate::seed::in_view(x, vs[k], a) implies !in_stack(x, s1, d, a) by {
        assert(in_stack(x, s1, d, a) == in_stack(x, s2, d, a));
    }
}

/// `ct_asm` reads a seed only through its views and its terminal-arity rows.
pub proof fn lemma_ct_cong(img: Image, sym: u64, s1: Seed, s2: Seed, d: nat)
    requires s1.pub_bytes@ == s2.pub_bytes@, s1.views@ == s2.views@, s1.stack_args == s2.stack_args,
        crate::theorem::ar_rows(s1) == crate::theorem::ar_rows(s2), ct_asm(img, sym, s1, d),
    ensures ct_asm(img, sym, s2, d),
{
    assert forall|b: u64, ret: u64, x1: MState, x2: MState, n: nat|
        #![trigger run_root(ctx_of(img, s2, b), x1, ret, rsp(x1), n), run_root(ctx_of(img, s2, b), x2, ret, rsp(x2), n)]
        entry_ok(img, b, sym, ret, s2, d, x1) && entry_ok(img, b, sym, ret, s2, d, x2) && pub_eq(img, b, s2, x1, x2) implies {
            let r1 = run_root(ctx_of(img, s2, b), x1, ret, rsp(x1), n);
            let r2 = run_root(ctx_of(img, s2, b), x2, ret, rsp(x2), n);
            !(r1.outcome is Faulted) && !(r2.outcome is Faulted) && crate::theorem::same_obs(r1, r2)
        } by {
        assert(ctx_of(img, s1, b) == ctx_of(img, s2, b));
        lemma_entry_cong(img, b, sym, ret, s1, s2, d, x1);
        lemma_entry_cong(img, b, sym, ret, s1, s2, d, x2);
        assert(entry_ok(img, b, sym, ret, s1, d, x1) && entry_ok(img, b, sym, ret, s1, d, x2));
        assert(pub_eq(img, b, s1, x1, x2));
    }
}

/// `term_rows` pins the rows' views.
proof fn lemma_rows_eq(m: MirCrate, r1: Seq<(Vec<u8>, u64)>, r2: Seq<(Vec<u8>, u64)>)
    requires crate::seed_core::term_rows(m, r1), crate::seed_core::term_rows(m, r2),
    ensures r1.len() == r2.len(), forall|j: int| 0 <= j < r1.len() ==> #[trigger] r1[j].0@ == r2[j].0@ && r1[j].1 == r2[j].1,
{
    assert forall|j: int| 0 <= j < r1.len() implies #[trigger] r1[j].0@ == r2[j].0@ && r1[j].1 == r2[j].1 by {
        assert(r1[j].1 as nat == r2[j].1 as nat);
    }
}

/// What an `ok` line claims, from an accepted certificate for the seed computed from the exec FnAbi.
pub proof fn lemma_root_ok(img: Image, m: MirCrate, pol: Policy, i: nat, abi: FnAbi, s: Seed, sym: u64, cert: Cert, ret: u64)
    requires
        abi_of(m, i) matches Some(g) && g.args@ == abi.args@ && g.ret == abi.ret && g.symbol@ == abi.symbol@,
        seed_is(m, pol, i, abi, s), root_symbol(img, abi.symbol@, sym), cert_ok(img, sym, s, cert), inline_never(m, i),
        img_low(img, 0), covers(img, 0, ret as int), cert.depth < 0x100_0000_0000, s.views@.len() < 64,
    ensures root_ok(img, m, pol, i, cert.depth as nat),
{
    let g = abi_of(m, i)->Some_0;
    let d = cert.depth as nat;
    assert(seed_spec(m, pol, i, g) == seed_spec(m, pol, i, abi));
    assert(seed_is(m, pol, i, g, s));
    let ss = seed_of(m, pol, i, g)->Some_0;
    assert(seed_is(m, pol, i, g, ss));
    lemma_seed_wf(m, pol, i, g);
    theorem_cert_ct(img, sym, s, cert);
    lemma_rows_eq(m, s.term_ar@, ss.term_ar@);
    assert(crate::theorem::ar_rows(s) =~= crate::theorem::ar_rows(ss));
    lemma_ct_cong(img, sym, s, ss, d);
    lemma_entry_sat0(img, sym, ss, d, ret);
    assert(root_symbol(img, g.symbol@, sym));
}

// ---- the root's instance, inline(never), symbol

/// The first dump with an instance of `path` (`ctmir::lower_fn::root_inst`).
pub fn find_root_x(ms: &Vec<MirCrate>, path: &Vec<u8>) -> (r: Option<(usize, usize)>)
    ensures r matches Some((k, i)) ==> k < ms@.len() && root_of(ms@[k as int], path@, i as nat) && i < ms@[k as int].insts@.len(),
{
    let mut k: usize = 0;
    while k < ms.len()
        invariant k <= ms@.len(),
        decreases ms.len() - k,
    {
        if let Ok(i) = root_inst(&ms[k], path.as_slice()) { return Some((k, i)); }
        k += 1;
    }
    None
}

/// `inline_never`, exactly.
pub fn inline_never_x(m: &MirCrate, i: usize) -> (r: bool)
    requires i < m.insts@.len(),
    ensures r == inline_never(*m, i as nat),
{
    let def = m.insts[i].def;
    let mut k: usize = 0;
    while k < m.items.len()
        invariant
            k <= m.items@.len(), def == m.insts@[i as int].def,
            forall|kk: int, a: int| #![trigger m.items@[kk].attrs@[a]]
                0 <= kk < k && m.items@[kk].def == def && 0 <= a < m.items@[kk].attrs@.len()
                ==> trim_spec(m.items@[kk].attrs@[a]@) != b"#[inline(never)]"@,
        decreases m.items.len() - k,
    {
        if m.items[k].def == def {
            let mut a: usize = 0;
            while a < m.items[k].attrs.len()
                invariant
                    k < m.items@.len(), a <= m.items@[k as int].attrs@.len(), def == m.insts@[i as int].def, m.items@[k as int].def == def,
                    forall|aa: int| #![trigger m.items@[k as int].attrs@[aa]]
                        0 <= aa < a ==> trim_spec(m.items@[k as int].attrs@[aa]@) != b"#[inline(never)]"@,
                decreases m.items[k as int].attrs@.len() - a,
            {
                let t = trim(&m.items[k].attrs[a]);
                if bytes_eq(t.as_slice(), b"#[inline(never)]") {
                    proof { assert(trim_spec(m.items@[k as int].attrs@[a as int]@) == b"#[inline(never)]"@); }
                    return true;
                }
                a += 1;
            }
        }
        k += 1;
    }
    false
}

/// `same_root_name`, exactly.
pub fn same_name_x(a: &Vec<u8>, name: &Vec<u8>) -> (r: bool)
    ensures r == same_root_name(a@, name@),
{
    if a.len() == name.len() { return bytes_eq(a.as_slice(), name.as_slice()); }
    if a.len() < name.len() || a[name.len()] != 46u8 { return false; }
    let mut j: usize = 0;
    while j < name.len()
        invariant j <= name@.len() < a@.len(), forall|q: int| 0 <= q < j ==> a@[q] == name@[q],
        decreases name.len() - j,
    {
        if a[j] != name[j] {
            proof { assert(a@.subrange(0, name@.len() as int)[j as int] != name@[j as int]); }
            return false;
        }
        j += 1;
    }
    proof { assert(a@.subrange(0, name@.len() as int) =~= name@); }
    true
}

/// Where a root's symbol stands: no symbol of its name or a clone, exactly one (global, default-visible, no clone),
/// or anything else.
pub enum SymAt { Absent, At(u64), Bad }

pub fn sym_x(img: &Image, name: &Vec<u8>) -> (r: SymAt)
    ensures r is Absent ==> no_symbol(*img, name@), r matches SymAt::At(v) ==> root_symbol(*img, name@, v),
{
    let mut n: usize = 0;
    let mut h: usize = 0;
    let mut k: usize = 0;
    while k < img.syms.len()
        invariant
            k <= img.syms@.len(), n <= k,
            n == 0 ==> forall|j: int| 0 <= j < k ==> !same_root_name(#[trigger] img.syms@[j].name@, name@),
            n == 1 ==> h < k && same_root_name(img.syms@[h as int].name@, name@)
                && forall|j: int| 0 <= j < k && j != h ==> !same_root_name(#[trigger] img.syms@[j].name@, name@),
        decreases img.syms.len() - k,
    {
        if same_name_x(&img.syms[k].name, name) {
            if n == 0 { h = k; }
            n += 1;
        }
        k += 1;
    }
    if n == 0 { return SymAt::Absent; }
    if n == 1 && bytes_eq(img.syms[h].name.as_slice(), name.as_slice()) && img.syms[h].global && img.syms[h].default_vis {
        proof { assert(img.syms@[h as int].name@ == name@); }
        return SymAt::At(img.syms[h].value);
    }
    SymAt::Bad
}

// ---- the seed

/// `ctmir::pipeline::unit_ty`, exactly (ctmir's `x_unit_ty` is private to its taint module).
fn unit_ty_x(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r == unit_ty(*m, t),
{
    match x_rigid(m, t) {
        Some(RigidTy::Tuple(ts)) => ts.len() == 0,
        Some(RigidTy::Str) => true,
        Some(RigidTy::Ref(_, q, _)) => matches!(x_rigid(m, *q), Some(RigidTy::Str)),
        Some(RigidTy::FnDef(_, _)) | Some(RigidTy::Closure(_, _)) | Some(RigidTy::FnPtr(_)) => true,
        Some(RigidTy::Adt(_, _)) => match x_adt_row(m, t) {
            Some(a) => {
                let n = a.name.as_slice();
                bytes_eq(n, b"vstd::prelude::Ghost") || bytes_eq(n, b"vstd::prelude::Tracked")
                    || bytes_eq(n, b"vest_lib::prelude::Ghost") || bytes_eq(n, b"vest_lib::prelude::Tracked")
            },
            None => false,
        },
        _ => false,
    }
}

fn ghost_x(m: &MirCrate, b: &Body) -> (r: Vec<bool>)
    requires b.arg_count < b.locals@.len(),
    ensures r@ == ghost_params(*m, *b),
{
    let mut g: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < b.arg_count
        invariant k <= b.arg_count < b.locals@.len(), g@ == ghost_params(*m, *b).subrange(0, k as int),
        decreases b.arg_count - k,
    {
        g.push(unit_ty_x(m, b.locals[k + 1].ty));
        k += 1;
        proof { assert(g@ =~= ghost_params(*m, *b).subrange(0, k as int)); }
    }
    proof { assert(ghost_params(*m, *b).subrange(0, k as int) =~= ghost_params(*m, *b)); }
    g
}

/// The root's declared labels (`ctmir::pipeline::declared`), or why it has none.
fn declared_x(m: &MirCrate, pol: &Policy, i: usize, b: &Body) -> (r: Result<Vec<bool>, Vec<u8>>)
    requires i < m.insts@.len(), inst_body(*m, i as nat) == Some(*b), b.arg_count < b.locals@.len(),
    ensures r matches Ok(d) ==> declared(*m, *pol, i as nat) == Some(Some(d@)),
{
    let info = FnInfo {
        path: copy(x_fn_path(m, i)), is_root: true, attrs: attrs_of(m, m.insts[i].def), param_names: Vec::new(),
        block_sites: Vec::new(), declassify_sites: Vec::new(), stmt_sites: Vec::new(), inst: i,
    };
    let a = attrs_for(pol, &info)?;
    let names = param_names(b);
    let g = ghost_x(m, b);
    proof { assert(views(names@).len() == names@.len()); }
    match decl_exec(&a, &names, &g)? {
        Some(d) => Ok(d),
        None => Err(copy_lit(b"no ct:: labels")),
    }
}

fn copy_lit(s: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    put(&mut v, s);
    v
}

fn layout_size_x(m: &MirCrate, t: Ty) -> (r: Option<u64>)
    ensures r == layout_size(*m, t),
{
    match x_layout(m, t) {
        Some(s) => {
            let nb = s.size.num_bits as u64;
            proof { assert(nb as int == s.size.num_bits as int) by { assert(usize::MAX <= u64::MAX); } }
            if nb % 8 == 0 && nb / 8 < 0x100_0000_0000 { Some(nb / 8) } else { None }
        },
        None => None,
    }
}

fn param_kind_x(m: &MirCrate, t: Ty) -> (r: Option<PKind>)
    ensures r == param_kind(*m, t),
{
    match x_rigid(m, t) {
        Some(RigidTy::Ref(_, q, mu)) => {
            if let Mutability::Unknown(_) = mu { return None; }
            let mutable = matches!(mu, Mutability::Mut);
            match x_rigid(m, *q) {
                Some(RigidTy::Slice(e)) => match layout_size_x(m, *e) {
                    Some(z) => if z >= 1 { Some(PKind::RefElems { elem_size: z, mutable }) } else { None },
                    None => None,
                },
                Some(RigidTy::Str) => Some(PKind::RefElems { elem_size: 1, mutable }),
                Some(RigidTy::Dynamic(_, _)) => None,
                _ => match layout_size_x(m, *q) { Some(sz) => Some(PKind::RefSized { size: sz, mutable }), None => None },
            }
        },
        _ => Some(PKind::Plain),
    }
}

/// The root's parameter kinds (`kinds_of`), if every parameter has one.
fn kinds_x(m: &MirCrate, i: usize, b: &Body) -> (r: Option<Vec<PKind>>)
    requires inst_body(*m, i as nat) == Some(*b), b.arg_count < b.locals@.len(),
    ensures r matches Some(ks) ==> kinds_of(*m, i as nat) == Some(ks@),
{
    let ghost f = |j: int| param_kind(*m, b.locals@[j + 1].ty)->Some_0;
    let mut ks: Vec<PKind> = Vec::new();
    let mut k: usize = 0;
    while k < b.arg_count
        invariant
            k <= b.arg_count < b.locals@.len(), ks@ == Seq::new(k as nat, f),
            f == (|j: int| param_kind(*m, b.locals@[j + 1].ty)->Some_0),
            forall|j: int| 0 <= j < k ==> #[trigger] param_kind(*m, b.locals@[j + 1].ty) is Some,
        decreases b.arg_count - k,
    {
        match param_kind_x(m, b.locals[k + 1].ty) {
            Some(p) => ks.push(p),
            None => return None,
        }
        k += 1;
        proof { assert(ks@ =~= Seq::new(k as nat, f)); }
    }
    Some(ks)
}

/// `loc_n`.
fn loc_n_x(n: u64) -> (r: Loc)
    requires n < 0x1_0000_0000,
    ensures r == loc_n(n as nat),
{
    if n < 6 {
        Loc::Reg(if n == 0 { Gpr::Rdi } else if n == 1 { Gpr::Rsi } else if n == 2 { Gpr::Rdx } else if n == 3 { Gpr::Rcx } else if n == 4 { Gpr::R8 } else { Gpr::R9 })
    } else {
        Loc::Stack(8 * (n - 5))
    }
}

/// `step`, appended to `p` and `v`; `false` when `step` gives `None` (nothing is claimed then).
fn step_x(a: ArgAbi, kd: PKind, sec: bool, n: u64, p: &mut Vec<(Loc, u8)>, v: &mut Vec<ArgView>) -> (ok: bool)
    requires n + 1 < 0x1_0000_0000,
    ensures ok ==> (step(a, kd, sec, n as nat) matches Some((sp, sv)) && final(p)@ == old(p)@ + sp && final(v)@ == old(v)@ + sv),
{
    let ghost (p0, v0) = (p@, v@);
    let l = loc_n_x(n);
    match a {
        ArgAbi::Ignore => {},
        ArgAbi::Direct { size } => match kd {
            PKind::Plain => {
                if size > 8 { return false; }
                if !sec { p.push((l, size as u8)); }
            },
            PKind::RefSized { size: sz, mutable } => {
                if !(size == 8 && sz < 0x100_0000_0000) { return false; }
                v.push(ArgView { ptr: l, len: ViewLen::Fixed(sz), secret: sec, writable: mutable });
            },
            PKind::RefElems { .. } => { return false; },
        },
        ArgAbi::Pair { a: x, b: y } => match kd {
            PKind::Plain => {
                if !(x <= 8 && y <= 8) { return false; }
                if !sec { p.push((l, x as u8)); p.push((loc_n_x(n + 1), y as u8)); }
            },
            PKind::RefElems { elem_size: z, mutable } => {
                if !(x == 8 && y == 8 && 1 <= z && z < 0x100_0000_0000) { return false; }
                v.push(ArgView { ptr: l, len: ViewLen::At(loc_n_x(n + 1), z), secret: sec, writable: mutable });
            },
            PKind::RefSized { .. } => { return false; },
        },
        ArgAbi::Indirect { size } => match kd {
            PKind::Plain => {
                if !(size < 0x100_0000_0000) { return false; }
                v.push(ArgView { ptr: l, len: ViewLen::Fixed(size), secret: sec, writable: true });
            },
            _ => { return false; },
        },
        ArgAbi::Cast { .. } => { return false; },
    }
    proof {
        let (sp, sv) = step(a, kd, sec, n as nat)->Some_0;
        assert(p@ =~= p0 + sp);
        assert(v@ =~= v0 + sv);
    }
    true
}

/// `go`'s result with `p` and `v` before its scalars and views.
pub open spec fn acc(r: Option<(Seq<(Loc, u8)>, Seq<ArgView>, nat)>, p: Seq<(Loc, u8)>, v: Seq<ArgView>) -> Option<(Seq<(Loc, u8)>, Seq<ArgView>, nat)> {
    match r { Some((p2, v2, e)) => Some((p + p2, v + v2, e)), None => None }
}

pub proof fn lemma_acc_step(args: Seq<ArgAbi>, kinds: Seq<PKind>, d: Seq<bool>, k: nat, n: nat, p: Seq<(Loc, u8)>, v: Seq<ArgView>)
    requires k < args.len(), k < kinds.len(), k < d.len(), step(args[k as int], kinds[k as int], d[k as int], n) is Some,
    ensures ({
        let (sp, sv) = step(args[k as int], kinds[k as int], d[k as int], n)->Some_0;
        acc(go(args, kinds, d, k, n), p, v) == acc(go(args, kinds, d, k + 1, n + words(args[k as int])), p + sp, v + sv)
    }),
{
    let (sp, sv) = step(args[k as int], kinds[k as int], d[k as int], n)->Some_0;
    if let Some((p3, v3, e)) = go(args, kinds, d, k + 1, n + words(args[k as int])) {
        assert(p + (sp + p3) =~= (p + sp) + p3);
        assert(v + (sv + v3) =~= (v + sv) + v3);
    }
}

/// `seed_core`: `Some` only with its value.
fn seed_core_x(args: &Vec<ArgAbi>, ret: ArgAbi, ks: &Vec<PKind>, d: &Vec<bool>) -> (r: Option<Seed>)
    ensures r matches Some(s) ==> seed_core(args@, ret, ks@, d@) == Some((s.pub_bytes@, s.views@, s.stack_args as nat)),
{
    if args.len() != ks.len() || args.len() != d.len() || args.len() >= 0x1_0000 { return None; }
    let mut v: Vec<ArgView> = Vec::new();
    let mut n: u64 = 0;
    if let ArgAbi::Indirect { size } = ret {
        if !(size < 0x100_0000_0000) { return None; }
        v.push(ArgView { ptr: loc_n_x(0), len: ViewLen::Fixed(size), secret: true, writable: true });
        n = 1;
        proof { assert(v@ =~= seq![ArgView { ptr: loc_n(0), len: ViewLen::Fixed(size), secret: true, writable: true }]); }
    }
    let ghost sret = v@;
    let ghost (a, kk, dd) = (args@, ks@, d@);
    let mut p: Vec<(Loc, u8)> = Vec::new();
    proof { assert(p@ =~= seq![]); }
    let mut k: usize = 0;
    while k < args.len()
        invariant
            a == args@, kk == ks@, dd == d@, a.len() == kk.len() == dd.len() < 0x1_0000, k <= a.len(), n <= 1 + 2 * k,
            acc(go(a, kk, dd, k as nat, n as nat), p@, v@) == acc(go(a, kk, dd, 0, ret_words(ret)), seq![], sret),
        decreases args.len() - k,
    {
        let ghost (pb, vb) = (p@, v@);
        if !step_x(args[k], ks[k], d[k], n, &mut p, &mut v) { return None; }
        proof { lemma_acc_step(a, kk, dd, k as nat, n as nat, pb, vb); }
        n = n + match args[k] { ArgAbi::Ignore => 0, ArgAbi::Pair { .. } => 2, _ => 1 };
        k += 1;
    }
    proof {
        assert(go(a, kk, dd, k as nat, n as nat) == Some((Seq::<(Loc, u8)>::empty(), Seq::<ArgView>::empty(), n as nat)));
        let (p0, v0, e) = go(a, kk, dd, 0, ret_words(ret))->Some_0;
        assert(p@ + Seq::<(Loc, u8)>::empty() =~= p@);
        assert(v@ + Seq::<ArgView>::empty() =~= v@);
        assert(seq![] + p0 =~= p0);
        assert(p0 == p@);
        assert(sret + v0 == v@);
    }
    Some(Seed { pub_bytes: p, views: v, stack_args: if n > 6 { n - 6 } else { 0 }, term_ar: Vec::new() })
}

/// `inst_n(m, i)`, computed.
fn inst_n_x(m: &MirCrate, i: usize) -> (r: u64)
    ensures r as nat == crate::seed_core::inst_n(*m, i as nat),
{
    match abi_for(m, i) {
        None => 6,
        Some(f) => {
            let mut w: u64 = if matches!(f.ret, ArgAbi::Indirect { .. }) { 1 } else { 0 };
            let ghost mut t: nat = ret_words(f.ret);
            let mut k = 0;
            while k < f.args.len()
                invariant
                    k <= f.args@.len(), w as nat == (if t > 6 { 6 } else { t }),
                    wabs(f.args@, ret_words(f.ret), 0, f.args@.len()) == wabs(f.args@, t, k as nat, f.args@.len()),
                decreases f.args@.len() - k,
            {
                let x: u64 = match f.args[k] { ArgAbi::Pair { .. } => 2, ArgAbi::Direct { .. } | ArgAbi::Indirect { .. } => 1, _ => 0 };
                proof { assert(x as nat == words(f.args@[k as int])); t = (t + x) as nat; }
                w = if w + x > 6 { 6 } else { w + x };
                k += 1;
            }
            w
        },
    }
}

/// `m`'s terminal-arity rows (`term_rows`).
fn rows_x(m: &MirCrate) -> (r: Vec<(Vec<u8>, u64)>)
    ensures crate::seed_core::term_rows(*m, r@),
{
    let mut r: Vec<(Vec<u8>, u64)> = Vec::new();
    let mut j = 0;
    while j < m.insts.len()
        invariant
            j <= m.insts@.len(), r@.len() == j,
            forall|q: int| 0 <= q < j ==> (#[trigger] r@[q]).1 as nat == crate::seed_core::inst_n(*m, q as nat)
                && r@[q].0@ == match m.insts@[q].mangled { Some(x) => x@, None => Seq::<u8>::empty() },
        decreases m.insts@.len() - j,
    {
        let name = match &m.insts[j].mangled { Some(x) => ctmir::lower::copy_bytes(x), None => Vec::new() };
        let n = inst_n_x(m, j);
        r.push((name, n));
        j += 1;
    }
    r
}

/// The seed of root `insts[i]` over `abi` (`seed_is`), or why there is none.
pub fn seed_x(m: &MirCrate, pol: &Policy, i: usize, abi: &FnAbi) -> (r: Result<Seed, Vec<u8>>)
    requires i < m.insts@.len(),
    ensures r matches Ok(s) ==> seed_is(*m, *pol, i as nat, *abi, s),
{
    let b = match x_inst_body(m, i) { Some(b) => b, None => return Err(copy_lit(b"seed: no body")) };
    if b.arg_count >= b.locals.len() { return Err(copy_lit(b"seed: no parameter locals")); }
    let d = declared_x(m, pol, i, b)?;
    let ks = match kinds_x(m, i, b) { Some(ks) => ks, None => return Err(copy_lit(b"seed: a parameter type outside design 7")) };
    match seed_core_x(&abi.args, abi.ret, &ks, &d) {
        Some(s) => Ok(Seed { pub_bytes: s.pub_bytes, views: s.views, stack_args: s.stack_args, term_ar: rows_x(m) }),
        None => Err(copy_lit(b"seed: a pass mode outside design 7")),
    }
}

// ---- the lines

/// A `reject` line: one line, and not an `asm-root` one (it claims nothing).
pub open spec fn rej_ok(l: Seq<u8>) -> bool {
    l.len() > 0 && l.last() == 10u8 && no_nl(l.drop_last()) && !starts(l, b"asm-root "@)
}

/// `reject <path> <why>`, with every `\n` a space.
pub fn reject(path: &[u8], why: &[u8]) -> (l: Vec<u8>)
    ensures rej_ok(l@),
{
    let p: &[u8] = b"asm-root ";
    let mut l = Vec::new();
    l.push(114u8);
    if p.len() == 0 || p[0] == 114u8 {
        // not reached: `p` starts with `a`
        l.push(10u8);
        proof { assert(b"asm-root "@.len() == 9); assert(l@.drop_last() =~= seq![114u8]); }
        return l;
    }
    let mut rest = Vec::new();
    put(&mut rest, b"eject ");
    put(&mut rest, path);
    put(&mut rest, b" ");
    put(&mut rest, why);
    put_clean(&mut l, rest.as_slice());
    let ghost body = l@;
    l.push(10u8);
    proof {
        lemma_clean_no_nl(rest@);
        assert(l@.drop_last() =~= body);
        assert(body =~= seq![114u8] + clean(rest@));
        assert forall|q: int| 0 <= q < body.len() implies body[q] != 10u8 by {
            if q > 0 { assert(body[q] == clean(rest@)[q - 1]); }
        }
        assert(l@[0] == 114u8);
        if starts(l@, b"asm-root "@) { assert(l@.subrange(0, p@.len() as int)[0] == p@[0]); }
    }
    l
}

fn no_nl_x(s: &Vec<u8>) -> (r: bool)
    ensures r == no_nl(s@),
{
    let mut j: usize = 0;
    while j < s.len()
        invariant j <= s@.len(), forall|q: int| 0 <= q < j ==> s@[q] != 10u8,
        decreases s.len() - j,
    {
        if s[j] == 10u8 { return false; }
        j += 1;
    }
    true
}

/// `l` (without its `\n`) as one line.
fn end_line(b: Vec<u8>) -> (l: Option<Vec<u8>>)
    ensures l matches Some(l) ==> l@ == b@.push(10u8) && l@.len() > 0 && l@.last() == 10u8 && no_nl(l@.drop_last()),
{
    if !no_nl_x(&b) { return None; }
    let mut l = b;
    let ghost body = l@;
    l.push(10u8);
    proof { assert(l@.drop_last() =~= body); }
    Some(l)
}

fn absent_x(path: &Vec<u8>) -> (l: Option<Vec<u8>>)
    ensures l matches Some(l) ==> l@ == absent_line(path@) && l@.len() > 0 && l@.last() == 10u8 && no_nl(l@.drop_last()),
{
    let mut b = Vec::new();
    put(&mut b, b"asm-root ");
    put(&mut b, path.as_slice());
    put(&mut b, b" absent");
    let r = end_line(b);
    proof { if r is Some { assert(r->Some_0@ =~= absent_line(path@)); } }
    r
}

fn ok_x(path: &Vec<u8>, d: u64) -> (l: Option<Vec<u8>>)
    ensures l matches Some(l) ==> l@ == ok_line(path@, d as nat) && l@.len() > 0 && l@.last() == 10u8 && no_nl(l@.drop_last()),
{
    let mut b = Vec::new();
    put(&mut b, b"asm-root ");
    put(&mut b, path.as_slice());
    put(&mut b, b" ok stack=");
    let ds = dec(d);
    put(&mut b, ds.as_slice());
    let r = end_line(b);
    proof { if r is Some { assert(r->Some_0@ =~= ok_line(path@, d as nat)); } }
    r
}

/// An `asm-root` line whose claim holds is `line_ok`.
pub proof fn lemma_line_root(img: Image, ms: Seq<MirCrate>, pol: Policy, l: Seq<u8>, path: Seq<u8>, k: int, i: nat, d: nat)
    requires
        0 <= k < ms.len(), root_of(ms[k], path, i), has(pol.roots@, path), l.len() > 0, l.last() == 10u8, no_nl(l.drop_last()),
        (l == ok_line(path, d) && root_ok(img, ms[k], pol, i, d)) || (l == absent_line(path) && root_absent(img, ms[k], i)),
    ensures line_ok(img, ms, pol, l),
{
    // a ground `ok_line` term for the trigger (an absent line has none)
    assert(ok_line(path, d) == ok_line(path, d));
    assert(exists|path2: Seq<u8>, k2: int, i2: nat, d2: nat| #![trigger root_of(ms[k2], path2, i2), ok_line(path2, d2)]
        0 <= k2 < ms.len() && root_of(ms[k2], path2, i2) && has(pol.roots@, path2) && (
            (l == ok_line(path2, d2) && root_ok(img, ms[k2], pol, i2, d2))
            || (l == absent_line(path2) && root_absent(img, ms[k2], i2))));
}

/// `infer`'s reason without its `ctasm: ` prefix.
fn why_of(e: &Vec<u8>) -> Vec<u8> {
    let p: &[u8] = b"ctasm: ";
    let mut s: usize = 0;
    while s < p.len() && s < e.len() && e[s] == p[s]
        decreases p.len() - s,
    {
        s += 1;
    }
    let mut j: usize = if s == p.len() { s } else { 0 };
    let mut v = Vec::new();
    while j < e.len()
        decreases e.len() - j,
    {
        v.push(e[j]);
        j += 1;
    }
    v
}

/// The certificate step: `ok stack=<d>` when `infer`'s certificate passes `check_cert`.
fn ok_root(img: &Image, ms: &Vec<MirCrate>, pol: &Policy, path: &Vec<u8>, k: usize, i: usize, abi: &FnAbi, seed: &Seed, sym: u64, ret: u64)
    -> (l: Vec<u8>)
    requires
        img_low(*img, 0), covers(*img, 0, ret as int), has(pol.roots@, path@), k < ms@.len(), root_of(ms@[k as int], path@, i as nat),
        abi_of(ms@[k as int], i as nat) matches Some(g) && g.args@ == abi.args@ && g.ret == abi.ret && g.symbol@ == abi.symbol@,
        seed_is(ms@[k as int], *pol, i as nat, *abi, *seed), root_symbol(*img, abi.symbol@, sym),
        inline_never(ms@[k as int], i as nat),
    ensures line_ok(*img, ms@, *pol, l@),
{
    if seed.views.len() >= 64 { return reject(path.as_slice(), b"more than 63 views"); }
    let cert = match infer(img, sym, seed, ASM_FUEL) { Ok(c) => c, Err(e) => return reject(path.as_slice(), why_of(&e).as_slice()) };
    if !check_cert(img, sym, seed, &cert) { return reject(path.as_slice(), b"certificate rejected"); }
    if cert.depth >= 0x100_0000_0000 { return reject(path.as_slice(), b"stack depth above 2^40"); }
    match ok_x(path, cert.depth) {
        Some(l) => {
            proof {
                lemma_root_ok(*img, ms@[k as int], *pol, i as nat, *abi, *seed, sym, cert, ret);
                lemma_line_root(*img, ms@, *pol, l@, path@, k as int, i as nat, cert.depth as nat);
            }
            l
        },
        None => reject(path.as_slice(), b"path has a newline"),
    }
}

/// Manifest root `path`'s line: `ok`, `absent` or `reject`.
pub fn root_line(img: &Image, ms: &Vec<MirCrate>, pol: &Policy, path: &Vec<u8>, ret: u64) -> (l: Vec<u8>)
    requires img_low(*img, 0), covers(*img, 0, ret as int), has(pol.roots@, path@),
    ensures line_ok(*img, ms@, *pol, l@),
{
    let (k, i) = match find_root_x(ms, path) { Some(x) => x, None => return reject(path.as_slice(), b"not in any dump") };
    let m = &ms[k];
    if !inline_never_x(m, i) { return reject(path.as_slice(), b"not #[inline(never)]"); }
    let abi = match abi_for(m, i) { Some(a) => a, None => return reject(path.as_slice(), b"no FnAbi in design 7's pass modes") };
    let seed = match seed_x(m, pol, i, &abi) { Ok(s) => s, Err(e) => return reject(path.as_slice(), e.as_slice()) };
    match sym_x(img, &abi.symbol) {
        SymAt::Absent => match absent_x(path) {
            Some(l) => {
                proof { lemma_line_root(*img, ms@, *pol, l@, path@, k as int, i as nat, 0); }
                l
            },
            None => reject(path.as_slice(), b"path has a newline"),
        },
        SymAt::Bad => reject(path.as_slice(), b"symbol not one global default-visible STT_FUNC without clones"),
        SymAt::At(sym) => ok_root(img, ms, pol, path, k, i, &abi, &seed, sym, ret),
    }
}

// ---- sorted, distinct (as ctmir's report)

/// `a < b`, bytewise.
fn lt_bytes(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    let mut i: usize = 0;
    while i < a.len() && i < b.len()
        decreases a.len() - i,
    {
        if a[i] != b[i] { return a[i] < b[i]; }
        i += 1;
    }
    a.len() < b.len()
}

/// Inserts `x` into the sorted `v` unless it is there.
fn insert_sorted(v: &mut Vec<Vec<u8>>, x: Vec<u8>)
    ensures forall|y: Seq<u8>| views(final(v)@).contains(y) <==> (views(old(v)@).contains(y) || y == x@),
{
    let mut k: usize = 0;
    while k < v.len() && lt_bytes(&v[k], &x)
        invariant k <= v@.len(), v@ == old(v)@,
        decreases v.len() - k,
    {
        k += 1;
    }
    if k < v.len() && bytes_eq(v[k].as_slice(), x.as_slice()) {
        proof {
            assert(views(v@)[k as int] == x@);
            assert forall|y: Seq<u8>| views(v@).contains(y) <==> (views(v@).contains(y) || y == x@) by {
                if y == x@ { assert(views(v@)[k as int] == y); }
            }
        }
        return;
    }
    let ghost o = v@;
    v.insert(k, x);
    proof {
        assert(v@ == o.insert(k as int, x));
        assert forall|q: int| 0 <= q < k implies #[trigger] v@[q] == o[q] by {}
        assert forall|q: int| k < q < v@.len() implies #[trigger] v@[q] == o[q - 1] by {}
        assert(v@[k as int] == x);
        assert forall|y: Seq<u8>| views(v@).contains(y) <==> (views(o).contains(y) || y == x@) by {
            if views(v@).contains(y) {
                let q = choose|q: int| 0 <= q < views(v@).len() && views(v@)[q] == y;
                if q < k { assert(views(o)[q] == y); } else if q > k { assert(views(o)[q - 1] == v@[q]@); }
            }
            if views(o).contains(y) {
                let q = choose|q: int| 0 <= q < views(o).len() && views(o)[q] == y;
                if q < k { assert(views(v@)[q] == y); } else { assert(v@[q + 1] == o[q]); assert(views(v@)[q + 1] == y); }
            }
            if y == x@ { assert(views(v@)[k as int] == y); }
        }
        assert(o == old(v)@);
        assert forall|y: Seq<u8>| views(v@).contains(y) <==> (views(old(v)@).contains(y) || y == x@) by {
            assert(views(o) == views(old(v)@));
            assert(views(v@).contains(y) <==> (views(o).contains(y) || y == x@));
        }
    }
}

/// The lines of `acc`, sorted bytewise and distinct, concatenated.
pub fn sort_join(acc: &Vec<Vec<u8>>) -> (r: (Vec<u8>, Ghost<Seq<Seq<u8>>>))
    ensures r.0@ == r.1@.flatten(), forall|q: int| 0 <= q < r.1@.len() ==> views(acc@).contains(#[trigger] r.1@[q]),
{
    let mut sorted: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < acc.len()
        invariant k <= acc@.len(), forall|y: Seq<u8>| views(sorted@).contains(y) ==> views(acc@).contains(y),
        decreases acc.len() - k,
    {
        proof { assert(views(acc@)[k as int] == acc@[k as int]@); }
        insert_sorted(&mut sorted, copy(&acc[k]));
        k += 1;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < sorted.len()
        invariant k <= sorted@.len(), out@ == views(sorted@).subrange(0, k as int).flatten_alt(),
        decreases sorted.len() - k,
    {
        put(&mut out, sorted[k].as_slice());
        k += 1;
        proof { assert(views(sorted@).subrange(0, k as int).drop_last() =~= views(sorted@).subrange(0, k - 1)); }
    }
    let ghost lines = views(sorted@);
    proof {
        assert(lines.subrange(0, sorted@.len() as int) =~= lines);
        lines.lemma_flatten_and_flatten_alt_are_equivalent();
        assert forall|q: int| 0 <= q < lines.len() implies views(acc@).contains(#[trigger] lines[q]) by {
            assert(views(sorted@).contains(lines[q]));
        }
    }
    (out, Ghost(lines))
}

} // verus!
