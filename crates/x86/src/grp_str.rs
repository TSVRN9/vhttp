//! Instruction group `str` (docs/x86/design.md §3-4): REP MOVS and REP STOS (F3 A4/A5/AA/AB), one step over `rcx`
//! elements, element by element so that overlap reads earlier writes, upwards when DF is clear and downwards from `rsi`
//! and `rdi` when it is set (SDM Vol. 2, MOVS, STOS, REP); CLD and STD (FC, FD). AST: `RepMovs`, `RepStos`, `Cld`, `Std`.
//! Bodies from phase ctasm's sem_str, decode_str (18ce0032), which has the forward direction only.
use crate::isa::*;
use crate::prim::*;
use crate::prim_ops::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xops::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

// ---- decoder ----

/// F3 with A4 (REP MOVSB), A5 (REP MOVSW/D/Q), AA (REP STOSB), AB (REP STOSW/D/Q), the size of A5 and AB by REX.W and 66 (SDM Vol. 2
/// MOVS, STOS, REP); FC CLD, FD STD. Without REP, or with F2, 2E, 64 or F0, no row.
pub open spec fn dec_str(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() || p.repne || p.cs || p.fs || p.lock {
        None
    } else {
        let o = bs[n as int];
        if p.rep {
            if o == 0xa4 || o == 0xa5 { Some((Instr::RepMovs { w: wsel(p, o) }, n + 1)) }
            else if o == 0xaa || o == 0xab { Some((Instr::RepStos { w: wsel(p, o) }, n + 1)) }
            else { None }
        } else if p.opsize || p.rex is Some { None }
        else if o == 0xfc { Some((Instr::Cld, n + 1)) }
        else if o == 0xfd { Some((Instr::Std, n + 1)) }
        else { None }
    }
}

pub fn dec_str_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_str(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    if p.repne || p.cs || p.fs || p.lock {
        return None;
    }
    let o = s[n];
    if p.rep {
        if o == 0xa4 || o == 0xa5 { Some((Instr::RepMovs { w: wsel_x(p, o) }, n + 1)) }
        else if o == 0xaa || o == 0xab { Some((Instr::RepStos { w: wsel_x(p, o) }, n + 1)) }
        else { None }
    } else if p.opsize || p.rex.is_some() { None }
    else if o == 0xfc { Some((Instr::Cld, n + 1)) }
    else if o == 0xfd { Some((Instr::Std, n + 1)) }
    else { None }
}

// ---- effect ----

/// The address `eb` bytes after `a`, or before it when DF is set (SDM Vol. 2 MOVS, STOS, Operation).
pub open spec fn next_el(a: u64, eb: nat, df: bool) -> u64 { wrap(if df { a - eb } else { a + eb }) }

/// `k` elements of `eb` bytes copied from `si` to `di`, each read after the previous write.
pub open spec fn copy_els(m: Map<u64, u8>, si: u64, di: u64, k: nat, eb: nat, df: bool) -> Map<u64, u8>
    decreases k,
{
    if k == 0 { m } else {
        copy_els(put_bytes(m, di, eb, le_bytes(m, si, eb)), next_el(si, eb, df), next_el(di, eb, df), (k - 1) as nat, eb, df)
    }
}

/// `k` elements of `eb` bytes of `v` stored from `di` on.
pub open spec fn fill_els(m: Map<u64, u8>, di: u64, k: nat, eb: nat, v: nat, df: bool) -> Map<u64, u8>
    decreases k,
{
    if k == 0 { m } else { fill_els(put_bytes(m, di, eb, v), next_el(di, eb, df), (k - 1) as nat, eb, v, df) }
}

/// The lowest address of `n` bytes of `eb`-byte elements that start at `a`: with DF set, `a` is the highest element.
pub open spec fn low_el(a: u64, n: nat, eb: nat, df: bool) -> u64 { if df { wrap(a - (n - eb)) } else { a } }

/// The register after `n` bytes.
pub open spec fn past(a: u64, n: nat, df: bool) -> u64 { wrap(if df { a - n } else { a + n }) }

/// REP MOVS and REP STOS (SDM Vol. 2 REP): one step over `rcx` elements; a count of 0 touches nothing. Any byte that cannot be
/// accessed faults the whole step. The leaks are the two ranges, each from its lowest address.
pub open spec fn exec_str(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::RepMovs { w } => {
            let eb = width_bytes(w);
            let k = s.gpr[1] as nat;
            let n = k * eb;
            let (si, di) = (s.gpr[6], s.gpr[7]);
            let (ls, ld) = (low_el(si, n, eb, s.df), low_el(di, n, eb, s.df));
            if w == Width::W16 {
                None
            } else if k == 0 {
                Some((s, seq![]))
            } else if mapped(s, ls, n) && writable(s, ld, n) {
                Some((MState { gpr: s.gpr.update(6, past(si, n, s.df)).update(7, past(di, n, s.df)).update(1, 0),
                    mem: copy_els(s.mem, si, di, k, eb, s.df), ..s }, seq![Leak::Rd(ls, n), Leak::Wr(ld, n)]))
            } else {
                None
            }
        },
        Instr::RepStos { w } => {
            let eb = width_bytes(w);
            let k = s.gpr[1] as nat;
            let n = k * eb;
            let di = s.gpr[7];
            let ld = low_el(di, n, eb, s.df);
            if w == Width::W16 {
                None
            } else if k == 0 {
                Some((s, seq![]))
            } else if writable(s, ld, n) {
                Some((MState { gpr: s.gpr.update(7, past(di, n, s.df)).update(1, 0),
                    mem: fill_els(s.mem, di, k, eb, s.gpr[0] as nat % wmod(w), s.df), ..s }, seq![Leak::Wr(ld, n)]))
            } else {
                None
            }
        },
        // SDM Vol. 2 CLD, STD: DF alone changes.
        Instr::Cld => Some((MState { df: false, ..s }, seq![])),
        Instr::Std => Some((MState { df: true, ..s }, seq![])),
        _ => None,
    }
}

/// `a - d` or `a + d` modulo 2^64.
fn move_by(a: u64, d: u128, df: bool) -> (r: u64)
    requires d <= 0x8_0000_0000_0000_0000,
    ensures r == wrap(if df { a - d } else { a + d }),
{
    let m = 0x1_0000_0000_0000_0000u128;
    if df {
        proof { vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(8, a - d, m as int); }
        ((a as u128 + 8 * m - d) % m) as u64
    } else {
        ((a as u128 + d) % m) as u64
    }
}

fn mapped_x(s: &XState, a: u64, n: u128) -> (r: bool)
    requires s.wf(),
    ensures r == mapped(s@, a, n as nat),
{
    proof { lemma_window(s.base as int, s.base + s.mem@.len(), a, n as nat); }
    broadcast use vstd::set_lib::range_set_properties;
    assert(s@.mem.dom() == Set::range(s.base, (s.base + s.mem@.len()) as u64));
    let r = n == 0 || a >= s.base && n <= s.mem.len() as u128 && (a - s.base) as u128 <= s.mem.len() as u128 - n;
    assert(r == in_window(s.base as int, s.base + s.mem@.len(), a, n as nat));
    r
}

fn writable_x(s: &XState, a: u64, n: u128) -> (r: bool)
    requires s.wf(),
    ensures r == writable(s@, a, n as nat),
{
    proof { lemma_window(s.base + s.wlo, s.base + s.whi, a, n as nat); }
    broadcast use vstd::set_lib::range_set_properties;
    assert(s@.wr == Set::range((s.base + s.wlo) as u64, (s.base + s.whi) as u64));
    let lo = s.base + s.wlo as u64;
    let len = (s.whi - s.wlo) as u128;
    let r = n == 0 || a >= lo && n <= len && (a - lo) as u128 <= len - n;
    assert(r == in_window(s.base + s.wlo, s.base + s.whi, a, n as nat));
    r
}

proof fn lemma_wrap_add(x: int, y: int)
    ensures wrap(wrap(x) + y) == wrap(x + y),
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(y, x, 0x1_0000_0000_0000_0000);
}

/// Of the `n` bytes still to do, the element at `a` is accessible, and so are the `n - eb` bytes from the next element on. `f` is
/// `mapped` or `writable` as a predicate of the address.
proof fn lemma_els(f: spec_fn(u64) -> bool, a: u64, n: nat, eb: nat, df: bool)
    requires eb <= n, forall|k: int| 0 <= k < n ==> f(#[trigger] wrap(low_el(a, n, eb, df) + k)),
    ensures
        forall|k: int| 0 <= k < eb ==> f(#[trigger] wrap(a + k)),
        forall|k: int| 0 <= k < n - eb ==> f(#[trigger] wrap(low_el(next_el(a, eb, df), (n - eb) as nat, eb, df) + k)),
{
    let lo = low_el(a, n, eb, df);
    let lo2 = low_el(next_el(a, eb, df), (n - eb) as nat, eb, df);
    assert forall|k: int| 0 <= k < eb implies f(#[trigger] wrap(a + k)) by {
        if df {
            lemma_wrap_add(a - (n - eb), n - eb + k);
            assert(f(wrap(lo + (n - eb + k))));
        }
    }
    assert forall|k: int| 0 <= k < n - eb implies f(#[trigger] wrap(lo2 + k)) by {
        if df {
            lemma_wrap_add(a - eb, -(n - eb - eb));
            assert(lo2 == lo);
        } else {
            lemma_wrap_add(a + eb, k);
            assert(f(wrap(lo + (eb + k))));
        }
    }
}

proof fn lemma_put_dom(m: Map<u64, u8>, a: u64, n: nat, v: nat)
    ensures forall|b: u64| m.dom().contains(b) ==> #[trigger] put_bytes(m, a, n, v).dom().contains(b),
    decreases n,
{
    if n > 0 {
        let m2 = m.insert(a, (v % 0x100) as u8);
        lemma_put_dom(m2, wrap(a + 1), (n - 1) as nat, v / 0x100);
        assert forall|b: u64| m.dom().contains(b) implies #[trigger] put_bytes(m, a, n, v).dom().contains(b) by {
            assert(m2.dom().contains(b));
            assert(put_bytes(m2, wrap(a + 1), (n - 1) as nat, v / 0x100).dom().contains(b));
        }
    }
}

fn copy_els_x(s: &mut XState, si: u64, di: u64, k: u64, eb: usize)
    requires
        old(s).wf(), 1 <= eb <= 8,
        k > 0 ==> mapped(old(s)@, low_el(si, (k * eb) as nat, eb as nat, old(s).df), (k * eb) as nat),
        k > 0 ==> writable(old(s)@, low_el(di, (k * eb) as nat, eb as nat, old(s).df), (k * eb) as nat),
    ensures
        final(s).wf(),
        final(s)@ == (MState { mem: copy_els(old(s)@.mem, si, di, k as nat, eb as nat, old(s).df), ..old(s)@ }),
{
    let ghost s0 = s@;
    let df = s.df;
    let mut a = si;
    let mut b = di;
    let mut j = k;
    while j > 0
        invariant
            s.wf(), 1 <= eb <= 8, s.df == df, s0.df == df,
            s@ == (MState { mem: s@.mem, ..s0 }),
            j > 0 ==> mapped(s@, low_el(a, (j * eb) as nat, eb as nat, df), (j * eb) as nat),
            j > 0 ==> writable(s@, low_el(b, (j * eb) as nat, eb as nat, df), (j * eb) as nat),
            copy_els(s0.mem, si, di, k as nat, eb as nat, df) == copy_els(s@.mem, a, b, j as nat, eb as nat, df),
        decreases j,
    {
        let ghost s1 = s@;
        proof {
            assert((j - 1) * eb == j * eb - eb && j * eb >= eb) by (nonlinear_arith) requires j >= 1, eb >= 1;
            lemma_els(|x: u64| s1.mem.dom().contains(x), a, (j * eb) as nat, eb as nat, df);
            lemma_els(|x: u64| s1.wr.contains(x), b, (j * eb) as nat, eb as nat, df);
            assert(mapped(s1, a, eb as nat));
            assert(writable(s1, b, eb as nat));
        }
        match Ops::read_mem_x(s, a, eb) {
            Some(v) => {
                let ok = Ops::write_mem_x(s, b, eb, v);
                proof { lemma_put_dom(s1.mem, b, eb as nat, v as nat); }
            },
            None => { assert(false); },
        }
        a = move_by(a, eb as u128, df);
        b = move_by(b, eb as u128, df);
        j = j - 1;
    }
}

fn fill_els_x(s: &mut XState, di: u64, k: u64, eb: usize, v: u64)
    requires
        old(s).wf(), 1 <= eb <= 8,
        k > 0 ==> writable(old(s)@, low_el(di, (k * eb) as nat, eb as nat, old(s).df), (k * eb) as nat),
    ensures
        final(s).wf(),
        final(s)@ == (MState { mem: fill_els(old(s)@.mem, di, k as nat, eb as nat, v as nat, old(s).df), ..old(s)@ }),
{
    let ghost s0 = s@;
    let df = s.df;
    let mut b = di;
    let mut j = k;
    while j > 0
        invariant
            s.wf(), 1 <= eb <= 8, s.df == df, s0.df == df,
            s@ == (MState { mem: s@.mem, ..s0 }),
            j > 0 ==> writable(s@, low_el(b, (j * eb) as nat, eb as nat, df), (j * eb) as nat),
            fill_els(s0.mem, di, k as nat, eb as nat, v as nat, df) == fill_els(s@.mem, b, j as nat, eb as nat, v as nat, df),
        decreases j,
    {
        let ghost s1 = s@;
        proof {
            assert((j - 1) * eb == j * eb - eb && j * eb >= eb) by (nonlinear_arith) requires j >= 1, eb >= 1;
            lemma_els(|x: u64| s1.wr.contains(x), b, (j * eb) as nat, eb as nat, df);
            assert(writable(s1, b, eb as nat));
        }
        let ok = Ops::write_mem_x(s, b, eb, v as u128);
        b = move_by(b, eb as u128, df);
        j = j - 1;
    }
}

/// `exec_str` run on a concrete state: what the differential test compares with the CPU.
pub fn exec_str_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_str(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    let ghost s0 = s@;
    let df = s.df;
    match i {
        Instr::RepMovs { w } | Instr::RepStos { w } => {
            let movs = matches!(i, Instr::RepMovs { .. });
            if matches!(w, Width::W16) {
                return false;
            }
            let eb = Ops::width_bytes_x(*w);
            let k = s.gpr[1];
            if k == 0 {
                return true;
            }
            assert(k * eb <= 0x8_0000_0000_0000_0000 && k * eb >= eb) by (nonlinear_arith)
                requires 1 <= k <= 0xffff_ffff_ffff_ffff, 1 <= eb <= 8;
            let n = k as u128 * eb as u128;
            let (si, di) = (s.gpr[6], s.gpr[7]);
            let ls = if df { move_by(si, n - eb as u128, true) } else { si };
            let ld = if df { move_by(di, n - eb as u128, true) } else { di };
            if !writable_x(s, ld, n) || movs && !mapped_x(s, ls, n) {
                return false;
            }
            if movs {
                copy_els_x(s, si, di, k, eb);
                s.gpr.set(6, move_by(si, n, df));
            } else {
                let v = trunc_x(*w, s.gpr[0]);
                fill_els_x(s, di, k, eb, v);
            }
            s.gpr.set(7, move_by(di, n, df));
            s.gpr.set(1, 0);
            proof {
                if movs { assert(s@.gpr =~= s0.gpr.update(6, past(si, n as nat, df)).update(7, past(di, n as nat, df)).update(1, 0)); }
                else { assert(s@.gpr =~= s0.gpr.update(7, past(di, n as nat, df)).update(1, 0)); }
            }
            true
        },
        Instr::Cld => { s.df = false; true },
        Instr::Std => { s.df = true; true },
        _ => false,
    }
}

// ---- witnesses ----

/// `rep movsb`, `rep stosq`, `std` by SDM Vol. 2; `movsb` without REP is refused. Three bytes down from 12 end at 9, and touch 10..12.
/// A forward copy by one byte over itself repeats the first byte; the backward copy moves both.
proof fn witness_str() {
    assert(dec_str(seq![0xf3u8, 0xa4u8], Pfx { rep: true, ..no_pfx() }, 1) == Some((Instr::RepMovs { w: Width::W1 }, 2nat))) by (compute);
    assert(dec_str(seq![0xf3u8, 0x48u8, 0xabu8], Pfx { rep: true, rex: Some(0x48u8), ..no_pfx() }, 2) == Some((Instr::RepStos { w: Width::W8 },
        3nat))) by (compute);
    assert(dec_str(seq![0xfdu8], no_pfx(), 0) == Some((Instr::Std, 1nat))) by (compute);
    assert(dec_str(seq![0xa4u8], no_pfx(), 0) is None) by (compute);
    assert(low_el(12, 3, 1, true) == 10 && past(12, 3, true) == 9);
    let m = Map::<u64, u8>::empty().insert(0, 7).insert(1, 8).insert(2, 9);
    reveal_with_fuel(copy_els, 3);
    reveal_with_fuel(put_bytes, 2);
    reveal_with_fuel(le_bytes, 2);
    assert(copy_els(m, 0, 1, 2, 1, false)[2] == 7);
    assert(copy_els(m, 1, 2, 2, 1, true)[2] == 8 && copy_els(m, 1, 2, 2, 1, true)[1] == 7);
}

} // verus!
