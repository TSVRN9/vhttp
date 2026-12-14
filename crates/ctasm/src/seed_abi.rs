//! A root's ABI as §7 reads it (docs/design/ct-asm.md §7): rustc's own FnAbi of the instance and its mangled symbol,
//! as ct-dump delivers them (`Inst.fn_abi`, `Inst.mangled`, proposal P1), mapped to §7's pass modes. `seed::abi_of` is
//! the FnAbi `abi_is` relates to the instance (unique up to views, `lemma_abi_of`); `abi_for` computes it.
#[cfg(verus_keep_ghost)]
use crate::seed::abi_of;
use crate::seed::{ArgAbi, FnAbi};
use ctmir::json::{bytes_eq, Json};
use ctmir::mir::{ArgAbiRow, Inst, IntegerLength, MirCrate, PassMode, Primitive, Scalar, ValueAbi};
use vstd::prelude::*;

verus! {

pub open spec fn str_is(j: Json, s: Seq<u8>) -> bool { j matches Json::Str(v) && v@ == s }

/// The bytes a general-purpose register takes from primitive `p`: an integer of at most 8 bytes or an
/// address-space-0 pointer. `None` for a float (an XMM register), an `i128` (two registers) or any other.
pub open spec fn prim_gpr(p: Primitive) -> Option<u64> {
    match p {
        Primitive::Int { length, .. } => match length {
            IntegerLength::I8 => Some(1u64),
            IntegerLength::I16 => Some(2u64),
            IntegerLength::I32 => Some(4u64),
            IntegerLength::I64 => Some(8u64),
            _ => None,
        },
        Primitive::Pointer(a) => if a == 0 { Some(8u64) } else { None },
        _ => None,
    }
}

pub open spec fn gpr_size(s: Scalar) -> Option<u64> {
    match s {
        Scalar::Initialized { value, .. } => prim_gpr(value),
        Scalar::Union { value } => prim_gpr(value),
        Scalar::Unknown(_) => None,
    }
}

/// §7's pass mode of an argument or return row: `Ignore`; `Direct` of one general-purpose scalar; `Pair` of two;
/// `Indirect` by pointer (not `on_stack`, no unsized metadata) to the layout's whole bytes. `None` for `Cast`, a float
/// or vector class, a two-register scalar, or any other shape, so the root is rejected.
pub open spec fn arg_abi(r: ArgAbiRow) -> Option<ArgAbi> {
    match r.mode {
        PassMode::Ignore => Some(ArgAbi::Ignore),
        PassMode::Direct(_) => match r.abi {
            ValueAbi::Scalar(s) => match gpr_size(s) { Some(n) => Some(ArgAbi::Direct { size: n }), None => None },
            _ => None,
        },
        PassMode::Pair(_, _) => match r.abi {
            ValueAbi::ScalarPair(x, y) => match (gpr_size(x), gpr_size(y)) {
                (Some(a), Some(b)) => Some(ArgAbi::Pair { a, b }),
                _ => None,
            },
            _ => None,
        },
        PassMode::Indirect { meta_attrs, on_stack, .. } =>
            if !on_stack && str_is(meta_attrs, b"None"@) && r.size.num_bits % 8 == 0 {
                Some(ArgAbi::Indirect { size: (r.size.num_bits / 8) as u64 })
            } else { None },
        _ => None,
    }
}

/// The head of rustc_public's `CastTarget` Debug text (ct-dump's `cast` string, the MIR channel) for a cast with no
/// prefix registers and one uniform register class, `Integer`: every byte goes in general-purpose registers. A float or
/// vector class, or any prefix, does not match.
pub open spec fn cast_int_head() -> Seq<u8> {
    b"CastTarget { prefix: [], rest_offset: None, rest: Uniform { unit: Reg { kind: Integer, size: Size("@
}

pub open spec fn cast_int(j: Json) -> bool {
    j matches Json::Str(v) && cast_int_head().len() <= v@.len() && v@.subrange(0, cast_int_head().len() as int) == cast_int_head()
}

/// §7's mode of the return row (COORD-CT15): `arg_abi`'s, and also `Cast` of an integer-class `CastTarget` (no
/// `pad_i32`) of at most 16 bytes, which rustc returns in rax and rdx. Any other `Cast` (a float or vector class, a
/// prefix, wider) is `None`.
pub open spec fn ret_abi(r: ArgAbiRow) -> Option<ArgAbi> {
    match r.mode {
        PassMode::Cast { pad_i32, cast } =>
            if !pad_i32 && cast_int(cast) && r.size.num_bits % 8 == 0 && 0 < r.size.num_bits && r.size.num_bits <= 128 {
                Some(ArgAbi::Cast { size: (r.size.num_bits / 8) as u64 })
            } else { None },
        _ => arg_abi(r),
    }
}

/// `f` is rustc's FnAbi of `inst` and its symbol: a dumped FnAbi with the `Rust` or `C` convention (the x86-64 psABI
/// register sequence), not variadic, each argument and the return in §7's pass modes, and the dumped mangled name.
pub open spec fn abi_is(inst: Inst, f: FnAbi) -> bool {
    inst.fn_abi matches Some(a) && inst.mangled matches Some(sym)
    && !a.c_variadic && (str_is(a.conv, b"Rust"@) || str_is(a.conv, b"C"@))
    && f.args@.len() == a.args@.len()
    && (forall|k: int| #![trigger f.args@[k]] 0 <= k < f.args@.len() ==> arg_abi(a.args@[k]) == Some(f.args@[k]))
    && ret_abi(a.ret) == Some(f.ret)
    && f.symbol@ == sym@
}

/// `abi_is` determines the FnAbi up to views, so `abi_of` is the one `f` given.
pub proof fn lemma_abi_of(m: MirCrate, i: nat, f: FnAbi)
    requires i < m.insts@.len(), abi_is(m.insts@[i as int], f),
    ensures abi_of(m, i) matches Some(g) && g.args@ == f.args@ && g.ret == f.ret && g.symbol@ == f.symbol@,
{
    let g = abi_of(m, i)->Some_0;
    assert(abi_is(m.insts@[i as int], g));
    assert forall|k: int| 0 <= k < f.args@.len() implies g.args@[k] == f.args@[k] by {
        assert(arg_abi(m.insts@[i as int].fn_abi->Some_0.args@[k]) == Some(g.args@[k]));
    }
    assert(g.args@ =~= f.args@);
}

fn x_str_is(j: &Json, s: &[u8]) -> (r: bool)
    ensures r == str_is(*j, s@),
{
    match j { Json::Str(v) => bytes_eq(v.as_slice(), s), _ => false }
}

fn x_prim_gpr(p: &Primitive) -> (r: Option<u64>)
    ensures r == prim_gpr(*p),
{
    match p {
        Primitive::Int { length, .. } => match length {
            IntegerLength::I8 => Some(1),
            IntegerLength::I16 => Some(2),
            IntegerLength::I32 => Some(4),
            IntegerLength::I64 => Some(8),
            _ => None,
        },
        Primitive::Pointer(a) => if *a == 0 { Some(8) } else { None },
        _ => None,
    }
}

fn x_gpr_size(s: &Scalar) -> (r: Option<u64>)
    ensures r == gpr_size(*s),
{
    match s {
        Scalar::Initialized { value, .. } => x_prim_gpr(value),
        Scalar::Union { value } => x_prim_gpr(value),
        Scalar::Unknown(_) => None,
    }
}

fn x_cast_int(j: &Json) -> (r: bool)
    ensures r == cast_int(*j),
{
    let h: &[u8] = b"CastTarget { prefix: [], rest_offset: None, rest: Uniform { unit: Reg { kind: Integer, size: Size(";
    proof { assert(h@ == cast_int_head()); }
    match j {
        Json::Str(v) => {
            if v.len() < h.len() { return false; }
            let p = vstd::slice::slice_subrange(v.as_slice(), 0, h.len());
            proof { assert(p@ == v@.subrange(0, h@.len() as int)); }
            bytes_eq(p, h)
        },
        _ => false,
    }
}

fn x_ret_abi(r: &ArgAbiRow) -> (o: Option<ArgAbi>)
    ensures o == ret_abi(*r),
{
    match &r.mode {
        PassMode::Cast { pad_i32, cast } =>
            if !*pad_i32 && x_cast_int(cast) && r.size.num_bits % 8 == 0 && 0 < r.size.num_bits && r.size.num_bits <= 128 {
                Some(ArgAbi::Cast { size: (r.size.num_bits / 8) as u64 })
            } else { None },
        _ => x_arg_abi(r),
    }
}

fn x_arg_abi(r: &ArgAbiRow) -> (o: Option<ArgAbi>)
    ensures o == arg_abi(*r),
{
    match &r.mode {
        PassMode::Ignore => Some(ArgAbi::Ignore),
        PassMode::Direct(_) => match &r.abi {
            ValueAbi::Scalar(s) => match x_gpr_size(s) { Some(n) => Some(ArgAbi::Direct { size: n }), None => None },
            _ => None,
        },
        PassMode::Pair(_, _) => match &r.abi {
            ValueAbi::ScalarPair(x, y) => match (x_gpr_size(x), x_gpr_size(y)) {
                (Some(a), Some(b)) => Some(ArgAbi::Pair { a, b }),
                _ => None,
            },
            _ => None,
        },
        PassMode::Indirect { meta_attrs, on_stack, .. } =>
            if !*on_stack && x_str_is(meta_attrs, b"None") && r.size.num_bits % 8 == 0 {
                Some(ArgAbi::Indirect { size: (r.size.num_bits / 8) as u64 })
            } else { None },
        _ => None,
    }
}

/// `abi_of(m, i)`, computed: `Some` with its views exactly when it is `Some`.
pub fn abi_for(m: &MirCrate, i: usize) -> (r: Option<FnAbi>)
    ensures
        match r {
            Some(f) => abi_of(*m, i as nat) matches Some(g) && g.args@ == f.args@ && g.ret == f.ret && g.symbol@ == f.symbol@,
            None => abi_of(*m, i as nat) is None,
        },
{
    if i >= m.insts.len() { return None; }
    let inst = &m.insts[i];
    let ghost gi = m.insts@[i as int];
    let (a, sym) = match (&inst.fn_abi, &inst.mangled) {
        (Some(a), Some(sym)) => (a, sym),
        _ => {
            assert forall|f: FnAbi| !abi_is(gi, f) by {}
            return None;
        },
    };
    if a.c_variadic || !(x_str_is(&a.conv, b"Rust") || x_str_is(&a.conv, b"C")) {
        assert forall|f: FnAbi| !abi_is(gi, f) by {}
        return None;
    }
    let ret = match x_ret_abi(&a.ret) {
        Some(r) => r,
        None => {
            assert forall|f: FnAbi| !abi_is(gi, f) by {}
            return None;
        },
    };
    let mut args: Vec<ArgAbi> = Vec::new();
    let mut k: usize = 0;
    while k < a.args.len()
        invariant
            i < m.insts@.len(), gi == m.insts@[i as int], gi.fn_abi == Some(*a), gi.mangled == Some(*sym),
            !a.c_variadic, str_is(a.conv, b"Rust"@) || str_is(a.conv, b"C"@), ret_abi(a.ret) == Some(ret),
            k <= a.args@.len(), args@.len() == k,
            forall|j: int| 0 <= j < k ==> arg_abi(a.args@[j]) == Some(#[trigger] args@[j]),
        decreases a.args@.len() - k,
    {
        match x_arg_abi(&a.args[k]) {
            Some(x) => args.push(x),
            None => {
                assert forall|f: FnAbi| !abi_is(gi, f) by {
                    if abi_is(gi, f) { assert(arg_abi(a.args@[k as int]) == Some(f.args@[k as int])); }
                }
                return None;
            },
        }
        k += 1;
    }
    let f = FnAbi { args, ret, symbol: vstd::slice::slice_to_vec(sym.as_slice()) };
    proof {
        assert(abi_is(gi, f));
        lemma_abi_of(*m, i as nat, f);
    }
    Some(f)
}

} // verus!
