//! Where the values a call leaves behind are, for `tv` (docs/x86/design.md §8): a result that is not one integer in rax, and what an
//! exclusive region holds at the return. A shape (`Sh`) says which bytes make which part of a MIR value; `tv_entry` derives it from the
//! layout and proves that it is the ABI's representation, the explorer checks that the machine's bytes are the MIR value's terms.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::reg_rd;
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_mem::Rg;
use ctcore::sem::{Frame, Val};
use vstd::prelude::*;

verus! {

/// A MIR value in bytes, by offset. `Zst`: no bytes, any value. `Int`: `n` bytes (1, 2, 4 or 8), at most `max`. `Arr`: `len` ints of `w` bytes.
/// `Dyn`: as many ints as the region's length word says. `Tup`, `Adt`: the parts, `Adt`'s first field the variant. `Alt`: `a` if the
/// `n` bytes at `off` are `v`, else `b` (an enum, one tag value at a time; `None` is no value). `Ref`: a shared reference to ints, its address at `off`,
/// its length fixed or in the word after.
pub enum Sh {
    Zst,
    Int { off: u64, n: u8, max: u64 },
    Arr { off: u64, w: u8, len: u64 },
    Dyn { w: u8 },
    Tup(Vec<Sh>),
    Adt(usize, Vec<Sh>),
    Alt { off: u64, n: u8, v: u64, a: Box<Sh>, b: Box<Sh> },
    Ref { off: u64, w: u8, len: Option<u64> },
    None,
}

/// `n` ints of `w` bytes at `a` in `mem`.
pub open spec fn ints_at(mem: Map<u64, u8>, a: u64, n: nat, w: u8) -> Seq<Val> { Seq::new(n, |i: int| Val::Int(le_bytes(mem, wrap(a + i * w), w as nat) as u128)) }

/// `v` is what the bytes `rd` hold by `sh`; references lead into `mem`, `len` is the region's length word.
pub open spec fn sh_holds(sh: Sh, rd: spec_fn(int) -> u8, len: u64, mem: Map<u64, u8>, v: Val) -> bool
    decreases sh,
{
    match sh {
        Sh::Zst => true,
        Sh::Int { off, n, max } => v == Val::Int(rd_le(rd, off as int, n as nat) as u128) && rd_le(rd, off as int, n as nat) <= max,
        Sh::Arr { off, w, len: k } => v == Val::Arr(Seq::new(k as nat, |i: int| Val::Int(rd_le(rd, off + i * w, w as nat) as u128))),
        Sh::Dyn { w } => v == Val::Arr(Seq::new(len as nat, |i: int| Val::Int(rd_le(rd, i * w, w as nat) as u128))),
        Sh::Tup(ss) => v matches Val::Tup(vs) && vs.len() == ss@.len() && forall|i: int| 0 <= i < ss@.len() ==> sh_holds(#[trigger] ss@[i], rd, len, mem, vs[i]),
        Sh::Adt(k, ss) => v matches Val::Adt(j, vs) && j == k && vs.len() == ss@.len()
            && forall|i: int| 0 <= i < ss@.len() ==> sh_holds(#[trigger] ss@[i], rd, len, mem, vs[i]),
        Sh::Alt { off, n, v: t, a, b } => if rd_le(rd, off as int, n as nat) == t { sh_holds(*a, rd, len, mem, v) } else { sh_holds(*b, rd, len, mem, v) },
        Sh::Ref { off, w, len: k } => v == Val::Shr(Box::new(Val::Arr(ints_at(mem, rd_le(rd, off as int, 8) as u64,
            match k { Some(k) => k as nat, None => rd_le(rd, off + 8, 8) }, w)))),
        Sh::None => false,
    }
}

/// Where the result's bytes are: rax, then rdx from offset `off1` on; or the area whose address is `lay.ptrs[arg][0]`, returned in rax.
#[derive(Clone, Copy)]
pub enum RM { Regs { off1: u8 }, Area { arg: usize } }

/// The slot of parameter `arg`, at `lay.ptrs[arg][0]`, holds `sh` at the return.
pub struct Mu { pub arg: usize, pub sh: Sh }

/// What a return leaves behind besides `tv_mx::RK`'s word: the result by its shape, if it is not one word, and the slots of the `&mut` parameters.
pub struct Ends { pub res: Option<(RM, Sh)>, pub muts: Vec<Mu> }

pub open spec fn res_rd(rm: RM, lay: Layout, s2: MState) -> spec_fn(int) -> u8 {
    match rm {
        RM::Regs { off1 } => reg_rd(off1 as nat, s2.gpr[0], off1 as nat, s2.gpr[2]),
        RM::Area { arg } => mem_rd(s2.mem, lay.ptrs[arg as int][0] as int),
    }
}

pub open spec fn mu_ok(u: Mu, lay: Layout, fr: Frame, s2: MState) -> bool {
    sh_holds(u.sh, mem_rd(s2.mem, lay.ptrs[u.arg as int][0] as int), lay.ptrs[u.arg as int][1], s2.mem, fr.slots[u.arg as int])
}

/// The return state `s2` holds what `en` says of the frame `fr`, and wrote nothing but its stack and the exclusive regions of `gs`.
pub open spec fn ends_ok(en: Ends, gs: Seq<Rg>, fr: Frame, lay: Layout, s0: MState, s2: MState) -> bool {
    &&& same_off(gs, lay, s0, s2.mem)
    &&& en.res matches Some((rm, sh)) ==> fr.locals.len() > 0 && sh_holds(sh, res_rd(rm, lay, s2), 0, s2.mem, fr.locals[0])
        && (rm matches RM::Area { arg } ==> s2.gpr[0] == lay.ptrs[arg as int][0])
    &&& forall|k: int| 0 <= k < en.muts@.len() ==> mu_ok(#[trigger] en.muts@[k], lay, fr, s2)
}

} // verus!
