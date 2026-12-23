//! Exec mirrors of `judge_sse`'s lane-mask operations (CT-ASM PX-sse_str): `sse_mask`, `ps_mask` and their pieces, each
//! equal to its spec. A mask is built lane by lane from a closure (`build16`).
use crate::isa::*;
use crate::post_xv::*;
#[cfg(verus_keep_ghost)]
use crate::judge_sse::*;
#[cfg(verus_keep_ghost)]
use crate::sem_sse::sel;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `mk16(g)` from a lane function: `f(j)` is `g(j)` for every lane.
pub fn build16<F: Fn(u16) -> bool>(f: F, Ghost(g): Ghost<spec_fn(int) -> bool>) -> (m: u16)
    requires
        forall|j: u16| j < 16 ==> f.requires((j,)),
        forall|j: u16, r: bool| j < 16 && f.ensures((j,), r) ==> r == g(j as int),
    ensures m == mk16(g),
{
    let b0 = f(0); let b1 = f(1); let b2 = f(2); let b3 = f(3); let b4 = f(4); let b5 = f(5); let b6 = f(6); let b7 = f(7);
    let b8 = f(8); let b9 = f(9); let b10 = f(10); let b11 = f(11); let b12 = f(12); let b13 = f(13); let b14 = f(14);
    let b15 = f(15);
    mk16_x(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15)
}

/// Some lane of `[base, base + b)` is set.
fn elem_any(m: u16, base: u16, b: u16) -> (r: bool)
    requires base + b <= 16,
    ensures r == exists|k: int| base <= k < base + b && #[trigger] bit16(m, k),
{
    let mut k = base;
    while k < base + b
        invariant base <= k <= base + b, base + b <= 16, forall|q: int| base <= q < k ==> !#[trigger] bit16(m, q),
        decreases base + b - k,
    {
        if bit16_x(m, k) {
            return true;
        }
        k += 1;
    }
    false
}

/// `elem16`, `b` in `{1, 2, 4, 8}`.
pub fn elem16_x(m: u16, b: u16) -> (r: u16)
    requires b == 1 || b == 2 || b == 4 || b == 8,
    ensures r == elem16(m, b as int),
{
    build16(move |j: u16| -> (r: bool)
        requires j < 16
        ensures r == exists|k: int| (j as int / b as int) * b as int <= k < (j as int / b as int) * b as int + b as int && #[trigger] bit16(m, k)
        {
            let base = (j / b) * b;
            proof { assert(base + b <= 16) by { if b == 1 {} else if b == 2 {} else if b == 4 {} else {} } }
            elem_any(m, base, b)
        },
        Ghost(|j: int| exists|k: int| (j / b as int) * b as int <= k < (j / b as int) * b as int + b as int && #[trigger] bit16(m, k)))
}

/// The element index of lane `j` in `unpack16`.
fn unp_idx(hi: bool, eb: u16, j: u16) -> (idx: u16)
    requires j < 16, eb == 1 || eb == 2 || eb == 4 || eb == 8,
    ensures idx < 16, idx as int == (j as int / eb as int / 2 + (if hi { 8int / eb as int } else { 0int })) * eb as int + j as int % eb as int,
{
    let jj = j / eb;
    let hb = if hi { 8 / eb } else { 0 };
    let k = jj / 2 + hb;
    if eb == 1 { k + j % 1 } else if eb == 2 { k * 2 + j % 2 } else if eb == 4 { k * 4 + j % 4 } else { k * 8 + j % 8 }
}

pub fn unpack16_x(hi: bool, eb: u16, d: u16, s: u16) -> (r: u16)
    requires eb == 1 || eb == 2 || eb == 4 || eb == 8,
    ensures r == unpack16(hi, eb as int, d, s),
{
    build16(move |j: u16| -> (r: bool)
        requires j < 16
        ensures r == (if (j as int / eb as int) % 2 == 0
            { bit16(d, (j as int / eb as int / 2 + (if hi { 8int / eb as int } else { 0int })) * eb as int + j as int % eb as int) }
            else { bit16(s, (j as int / eb as int / 2 + (if hi { 8int / eb as int } else { 0int })) * eb as int + j as int % eb as int) })
        {
            let idx = unp_idx(hi, eb, j);
            if (j / eb) % 2 == 0 { bit16_x(d, idx) } else { bit16_x(s, idx) }
        },
        Ghost(|lj: int| {
            let j = lj / eb as int;
            let k = j / 2 + if hi { 8int / eb as int } else { 0int };
            if j % 2 == 0 { bit16(d, k * eb as int + lj % eb as int) } else { bit16(s, k * eb as int + lj % eb as int) }
        }))
}

pub fn packuswb_x(d: u16, s: u16) -> (r: u16)
    ensures r == mk16(|j: int| if j < 8 { bit16(d, 2 * j) || bit16(d, 2 * j + 1) }
        else { bit16(s, 2 * (j - 8)) || bit16(s, 2 * (j - 8) + 1) }),
{
    build16(move |j: u16| -> (r: bool)
        requires j < 16
        ensures r == (if (j as int) < 8 { bit16(d, 2 * j as int) || bit16(d, 2 * j as int + 1) }
            else { bit16(s, 2 * (j as int - 8)) || bit16(s, 2 * (j as int - 8) + 1) })
        {
            if j < 8 { bit16_x(d, 2 * j) || bit16_x(d, 2 * j + 1) }
            else { bit16_x(s, 2 * (j - 8)) || bit16_x(s, 2 * (j - 8) + 1) }
        },
        Ghost(|j: int| if j < 8 { bit16(d, 2 * j) || bit16(d, 2 * j + 1) }
            else { bit16(s, 2 * (j - 8)) || bit16(s, 2 * (j - 8) + 1) }))
}

proof fn lemma_sel(imm: u8, k: u8)
    requires k < 4,
    ensures sel(imm, k as nat) == ((imm >> (2 * k)) & 3u8) as nat,
{
    vstd::arithmetic::power2::lemma2_to64();
    if k == 0 {
        assert(2 * k == 0u8);
        assert(pow2(2 * (k as nat)) == 1);
        assert(sel(imm, k as nat) == (imm as nat / 1) % 4);
        assert(((imm / 1u8) % 4u8) as nat == (imm as nat / 1) % 4);
        assert((imm >> 0u8) & 3u8 == imm % 4u8) by (bit_vector);
    } else if k == 1 {
        assert(2 * k == 2u8);
        assert(pow2(2 * (k as nat)) == 4);
        assert(sel(imm, k as nat) == (imm as nat / 4) % 4);
        assert(((imm / 4u8) % 4u8) as nat == (imm as nat / 4) % 4);
        assert((imm >> 2u8) & 3u8 == (imm / 4u8) % 4u8) by (bit_vector);
    } else if k == 2 {
        assert(2 * k == 4u8);
        assert(pow2(2 * (k as nat)) == 16);
        assert(sel(imm, k as nat) == (imm as nat / 16) % 4);
        assert(((imm / 16u8) % 4u8) as nat == (imm as nat / 16) % 4);
        assert((imm >> 4u8) & 3u8 == (imm / 16u8) % 4u8) by (bit_vector);
    } else {
        assert(2 * k == 6u8);
        assert(pow2(2 * (k as nat)) == 64);
        assert(sel(imm, k as nat) == (imm as nat / 64) % 4);
        assert(((imm / 64u8) % 4u8) as nat == (imm as nat / 64) % 4);
        assert((imm >> 6u8) & 3u8 == (imm / 64u8) % 4u8) by (bit_vector);
    }
}

/// `sem_sse::sel`.
pub fn sel_x(imm: u8, k: u8) -> (r: u8)
    requires k < 4,
    ensures r as nat == sel(imm, k as nat), r < 4,
{
    proof { lemma_sel(imm, k); assert((imm >> (2 * k)) & 3u8 < 4u8) by (bit_vector); }
    (imm >> (2 * k)) & 3
}

pub fn pshufd_x(s: u16, imm: u8) -> (r: u16)
    ensures r == mk16(|j: int| bit16(s, 4 * sel(imm, (j / 4) as nat) as int + j % 4)),
{
    build16(move |j: u16| -> (r: bool)
        requires j < 16
        ensures r == bit16(s, 4 * sel(imm, (j as int / 4) as nat) as int + j as int % 4)
        { bit16_x(s, 4 * (sel_x(imm, (j / 4) as u8) as u16) + j % 4) },
        Ghost(|j: int| bit16(s, 4 * sel(imm, (j / 4) as nat) as int + j % 4)))
}

pub fn pshuflw_x(s: u16, imm: u8) -> (r: u16)
    ensures r == mk16(|j: int| if j < 8 { bit16(s, 2 * sel(imm, (j / 2) as nat) as int + j % 2) } else { bit16(s, j) }),
{
    build16(move |j: u16| -> (r: bool)
        requires j < 16
        ensures r == (if (j as int) < 8 { bit16(s, 2 * sel(imm, (j as int / 2) as nat) as int + j as int % 2) } else { bit16(s, j as int) })
        { if j < 8 { bit16_x(s, 2 * (sel_x(imm, (j / 2) as u8) as u16) + j % 2) } else { bit16_x(s, j) } },
        Ghost(|j: int| if j < 8 { bit16(s, 2 * sel(imm, (j / 2) as nat) as int + j % 2) } else { bit16(s, j) }))
}

pub fn pshufhw_x(s: u16, imm: u8) -> (r: u16)
    ensures r == mk16(|j: int| if j >= 8 { bit16(s, 8 + 2 * sel(imm, ((j - 8) / 2) as nat) as int + j % 2) } else { bit16(s, j) }),
{
    build16(move |j: u16| -> (r: bool)
        requires j < 16
        ensures r == (if (j as int) >= 8 { bit16(s, 8 + 2 * sel(imm, ((j as int - 8) / 2) as nat) as int + j as int % 2) } else { bit16(s, j as int) })
        { if j >= 8 { bit16_x(s, 8 + 2 * (sel_x(imm, ((j - 8) / 2) as u8) as u16) + j % 2) } else { bit16_x(s, j) } },
        Ghost(|j: int| if j >= 8 { bit16(s, 8 + 2 * sel(imm, ((j - 8) / 2) as nat) as int + j % 2) } else { bit16(s, j) }))
}

/// `sse_mask`.
pub fn sse_mask_x(op: Sse, d: u16, s: u16, imm: u8, same: bool) -> (r: Option<u16>)
    ensures r == sse_mask(op, d, s, imm, same),
{
    match op {
        Sse::Pxor | Sse::Xorps | Sse::Xorpd | Sse::Pcmpeqb => Some(if same { 0 } else { d | s }),
        // a dword lane: one secret byte decides all four result bytes
        Sse::Pcmpeqd => Some(if same { 0 } else { elem16_x(d | s, 4) }),
        Sse::Pand | Sse::Pandn | Sse::Por | Sse::Pcmpgtb | Sse::Paddb => Some(d | s),
        Sse::Paddq => Some(elem16_x(d | s, 8)),
        Sse::Punpcklbw => Some(unpack16_x(false, 1, d, s)),
        Sse::Punpcklwd => Some(unpack16_x(false, 2, d, s)),
        Sse::Punpckldq => Some(unpack16_x(false, 4, d, s)),
        Sse::Punpcklqdq => Some(unpack16_x(false, 8, d, s)),
        Sse::Punpckhbw => Some(unpack16_x(true, 1, d, s)),
        Sse::Punpckhdq => Some(unpack16_x(true, 4, d, s)),
        Sse::Packuswb => Some(packuswb_x(d, s)),
        Sse::Pshufd => Some(pshufd_x(s, imm)),
        Sse::Pshuflw => Some(pshuflw_x(s, imm)),
        Sse::Pshufhw => Some(pshufhw_x(s, imm)),
        _ => None,
    }
}

/// `ps_mask`.
pub fn ps_mask_x(k: PsKind, d: u16, c: u8) -> (r: Option<u16>)
    ensures r == ps_mask(k, d, c as int),
{
    match k {
        PsKind::Sll(b) | PsKind::Srl(b) => if b == 2 || b == 4 || b == 8 { Some(elem16_x(d, b as u16)) } else { None },
        PsKind::Sra(b) => if b == 2 || b == 4 { Some(elem16_x(d, b as u16)) } else { None },
        PsKind::Slldq => Some(build16(move |j: u16| -> (r: bool)
            requires j < 16
            ensures r == (c as int <= j as int && bit16(d, j as int - c as int))
            { (c as u16) <= j && bit16_x(d, j - c as u16) },
            Ghost(|j: int| c as int <= j && bit16(d, j - c as int)))),
        PsKind::Srldq => Some(build16(move |j: u16| -> (r: bool)
            requires j < 16
            ensures r == (j as int + (c as int) < 16 && bit16(d, j as int + c as int))
            { j + (c as u16) < 16 && bit16_x(d, j + c as u16) },
            Ghost(|j: int| j + (c as int) < 16 && bit16(d, j + c as int)))),
    }
}

} // verus!
