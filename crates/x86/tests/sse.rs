//! `decode` and `exec_sse_x` against this CPU: hand-written encodings, and every row of `isa::Sse` on random register
//! values against the `core::arch::x86_64` intrinsic of its mnemonic (SSE2 is in the x86-64 baseline). `unsafe` here is
//! for the intrinsics only.
#![cfg(target_arch = "x86_64")]

use core::arch::x86_64::*;
use x86::decode::decode;
use x86::grp_sse::exec_sse_x;
use x86::isa::*;
use x86::state::{Flags, Doitm};
use x86::xstate::XState;

const BASE: u64 = 0x1000;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// Bytes are drawn often from the edge values, and equal lanes of two operands happen.
    fn wide(&mut self) -> u128 {
        let mut v = 0u128;
        for k in 0..16 {
            let b = match self.next() % 8 {
                0 => 0,
                1 => 0xff,
                2 => 0x80,
                3 => 0x7f,
                _ => self.next() as u8,
            };
            v |= (b as u128) << (8 * k);
        }
        v
    }
}

fn state(r: &mut Rng) -> XState {
    let mut xmm = [0u128; 16];
    let mut gpr = [0u64; 16];
    for k in 0..16 {
        xmm[k] = r.wide();
        gpr[k] = r.next();
    }
    let flags = Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None };
    let mem = (0..64).map(|_| r.next() as u8).collect();
    XState { rip: BASE, gpr, xmm, flags, df: false, doitm: Doitm::Nop, base: BASE, mem, wlo: 0, whi: 64 }
}

/// Decodes all of `code` and runs it on `s`; `false` is a fault.
fn run(code: &[u8], s: &mut XState) -> bool {
    let (i, l) = decode(code, BASE).unwrap_or_else(|| panic!("no decode: {code:02x?}"));
    assert_eq!(l, code.len(), "{code:02x?}");
    exec_sse_x(0, &i, s)
}

fn m(v: u128) -> __m128i {
    unsafe { core::mem::transmute(v) }
}

fn u(v: __m128i) -> u128 {
    unsafe { core::mem::transmute(v) }
}

fn ps(v: u128) -> __m128 {
    unsafe { _mm_castsi128_ps(m(v)) }
}

fn pd(v: u128) -> __m128d {
    unsafe { _mm_castsi128_pd(m(v)) }
}

fn ups(v: __m128) -> u128 {
    unsafe { u(_mm_castps_si128(v)) }
}

fn upd(v: __m128d) -> u128 {
    unsafe { u(_mm_castpd_si128(v)) }
}

/// `prefix 0F op /r` on xmm0 (destination) and xmm1 (source) against `f`.
fn two(r: &mut Rng, prefix: &[u8], op: u8, f: &dyn Fn(u128, u128) -> u128) {
    let code = [prefix, &[0x0f, op, 0xc1]].concat();
    for _ in 0..2000 {
        let mut s = state(r);
        if r.next() % 4 == 0 {
            s.xmm[1] = s.xmm[0];
        }
        let (d, src) = (s.xmm[0], s.xmm[1]);
        assert!(run(&code, &mut s));
        assert_eq!(s.xmm[0], f(d, src), "{code:02x?} d={d:032x} s={src:032x}");
        assert_eq!(s.xmm[1], src);
    }
}

#[test]
fn two_operand_rows() {
    let r = &mut Rng(0x9e37_79b9_7f4a_7c15);
    macro_rules! int {
        ($op:expr, $f:ident) => {
            two(r, &[0x66], $op, &|d, s| unsafe { u($f(m(d), m(s))) })
        };
    }
    int!(0xef, _mm_xor_si128);
    int!(0xdb, _mm_and_si128);
    int!(0xdf, _mm_andnot_si128);
    int!(0xeb, _mm_or_si128);
    int!(0x60, _mm_unpacklo_epi8);
    int!(0x61, _mm_unpacklo_epi16);
    int!(0x62, _mm_unpacklo_epi32);
    int!(0x6c, _mm_unpacklo_epi64);
    int!(0x68, _mm_unpackhi_epi8);
    int!(0x69, _mm_unpackhi_epi16);
    int!(0x6a, _mm_unpackhi_epi32);
    int!(0x6d, _mm_unpackhi_epi64);
    int!(0x74, _mm_cmpeq_epi8);
    int!(0x76, _mm_cmpeq_epi32);
    int!(0x64, _mm_cmpgt_epi8);
    int!(0x66, _mm_cmpgt_epi32);
    int!(0x67, _mm_packus_epi16);
    int!(0xfc, _mm_add_epi8);
    int!(0xfe, _mm_add_epi32);
    int!(0xd4, _mm_add_epi64);
    int!(0xfa, _mm_sub_epi32);
    int!(0xf4, _mm_mul_epu32);
    int!(0xda, _mm_min_epu8);
    int!(0xde, _mm_max_epu8);
    two(r, &[], 0x57, &|d, s| unsafe { ups(_mm_xor_ps(ps(d), ps(s))) });
    two(r, &[0x66], 0x57, &|d, s| unsafe { upd(_mm_xor_pd(pd(d), pd(s))) });
    two(r, &[], 0x16, &|d, s| unsafe { ups(_mm_movelh_ps(ps(d), ps(s))) });
    two(r, &[0xf3], 0x10, &|d, s| unsafe { ups(_mm_move_ss(ps(d), ps(s))) });
    two(r, &[0xf2], 0x10, &|d, s| unsafe { upd(_mm_move_sd(pd(d), pd(s))) });
    two(r, &[0xf3], 0x7e, &|_, s| unsafe { u(_mm_move_epi64(m(s))) });
    for (prefix, op) in [(&[][..], 0x28u8), (&[], 0x10), (&[0x66], 0x10), (&[0x66], 0x6f), (&[0xf3], 0x6f)] {
        two(r, prefix, op, &|_, s| s);
    }
}

#[test]
fn shuffles() {
    let r = &mut Rng(0x1234_5678_9abc_def1);
    macro_rules! shuf {
        ($($imm:literal)*) => {$(
            for (prefix, f) in [
                (0x66u8, (|s| unsafe { u(_mm_shuffle_epi32::<$imm>(m(s))) }) as fn(u128) -> u128),
                (0xf2, |s| unsafe { u(_mm_shufflelo_epi16::<$imm>(m(s))) }),
                (0xf3, |s| unsafe { u(_mm_shufflehi_epi16::<$imm>(m(s))) }),
            ] {
                for _ in 0..200 {
                    let mut s = state(r);
                    let src = s.xmm[1];
                    assert!(run(&[prefix, 0x0f, 0x70, 0xc1, $imm], &mut s));
                    assert_eq!(s.xmm[0], f(src), "pshuf {prefix:02x} {:02x} {src:032x}", $imm);
                }
            }
        )*};
    }
    shuf!(0x00 0x1b 0x4e 0x93 0xb1 0xe4 0xff 0x5a);
}

#[test]
fn shifts_by_immediate() {
    let r = &mut Rng(0xdead_beef_cafe_f00d);
    macro_rules! sh {
        ($op:literal, $digit:literal, $f:ident, $($imm:literal)*) => {$(
            for _ in 0..100 {
                let mut s = state(r);
                let d = s.xmm[1];
                assert!(run(&[0x66, 0x0f, $op, 0xc1 | ($digit << 3), $imm], &mut s));
                assert_eq!(s.xmm[1], unsafe { u($f::<$imm>(m(d))) }, "{:02x}/{} {} {d:032x}", $op, $digit, $imm);
            }
        )*};
    }
    macro_rules! all {
        ($op:literal, $digit:literal, $f:ident) => {
            sh!($op, $digit, $f, 0 1 2 7 8 9 15 16 17 31 32 33 63 64 65 127 128 255);
        };
    }
    all!(0x71, 2, _mm_srli_epi16);
    all!(0x71, 4, _mm_srai_epi16);
    all!(0x71, 6, _mm_slli_epi16);
    all!(0x72, 2, _mm_srli_epi32);
    all!(0x72, 4, _mm_srai_epi32);
    all!(0x72, 6, _mm_slli_epi32);
    all!(0x73, 2, _mm_srli_epi64);
    all!(0x73, 6, _mm_slli_epi64);
    all!(0x73, 3, _mm_srli_si128);
    all!(0x73, 7, _mm_slli_si128);
}

#[test]
fn gpr_rows() {
    let r = &mut Rng(0x0bad_cafe_1234_4321);
    for _ in 0..500 {
        let mut s = state(r);
        let (x, g) = (s.xmm[1], s.gpr[1]);
        // movd eax, xmm1; movq rax, xmm1
        let mut t = state(r);
        t.xmm[1] = x;
        assert!(run(&[0x66, 0x0f, 0x7e, 0xc8], &mut t));
        assert_eq!(t.gpr[0], unsafe { _mm_cvtsi128_si32(m(x)) } as u32 as u64);
        assert!(run(&[0x66, 0x48, 0x0f, 0x7e, 0xc8], &mut t));
        assert_eq!(t.gpr[0], unsafe { _mm_cvtsi128_si64(m(x)) } as u64);
        // movd xmm0, ecx; movq xmm0, rcx
        assert!(run(&[0x66, 0x0f, 0x6e, 0xc1], &mut s));
        assert_eq!(s.xmm[0], unsafe { u(_mm_cvtsi32_si128(g as i32)) });
        assert!(run(&[0x66, 0x48, 0x0f, 0x6e, 0xc1], &mut s));
        assert_eq!(s.xmm[0], unsafe { u(_mm_cvtsi64_si128(g as i64)) });
        // pmovmskb eax, xmm1; movmskps eax, xmm1
        assert!(run(&[0x66, 0x0f, 0xd7, 0xc1], &mut s));
        assert_eq!(s.gpr[0], unsafe { _mm_movemask_epi8(m(x)) } as u32 as u64);
        assert!(run(&[0x0f, 0x50, 0xc1], &mut s));
        assert_eq!(s.gpr[0], unsafe { _mm_movemask_ps(ps(x)) } as u32 as u64);
        macro_rules! word {
            ($($k:literal)*) => {$(
                // pextrw eax, xmm1, k
                assert!(run(&[0x66, 0x0f, 0xc5, 0xc1, $k], &mut s));
                assert_eq!(s.gpr[0], unsafe { _mm_extract_epi16::<{ $k & 7 }>(m(x)) } as u32 as u64);
                // pinsrw xmm1, ecx, k
                let mut t = state(r);
                t.xmm[1] = x;
                t.gpr[1] = g;
                assert!(run(&[0x66, 0x0f, 0xc4, 0xc9, $k], &mut t));
                assert_eq!(t.xmm[1], unsafe { u(_mm_insert_epi16::<{ $k & 7 }>(m(x), g as i32)) });
            )*};
        }
        word!(0 1 2 3 4 5 6 7 11);
    }
}

fn le(b: &[u8]) -> u128 {
    b.iter().rev().fold(0, |a, &x| (a << 8) | x as u128)
}

/// Loads and stores through `[rax]`, at an aligned and an unaligned offset.
#[test]
fn memory_forms() {
    let r = &mut Rng(0x5555_aaaa_3333_cccd);
    let low = |n: usize| if n == 16 { u128::MAX } else { (1u128 << (8 * n)) - 1 };
    for off in [16usize, 19] {
        let aligned = off % 16 == 0;
        // (prefix, opcode, bytes read, needs alignment, result from the destination and the loaded value)
        let loads: [(&[u8], u8, usize, bool, fn(u128, u128) -> u128); 9] = [
            (&[], 0x28, 16, true, |_, v| v),
            (&[0x66], 0x6f, 16, true, |_, v| v),
            (&[0xf3], 0x6f, 16, false, |_, v| v),
            (&[0x66], 0x6e, 4, false, |_, v| v),
            (&[0xf3], 0x7e, 8, false, |_, v| v),
            (&[0xf3], 0x10, 4, false, |_, v| v),
            (&[0xf2], 0x10, 8, false, |_, v| v),
            (&[], 0x12, 8, false, |d, v| (d >> 64 << 64) | v),
            (&[0x66], 0xfe, 16, true, |d, v| unsafe { u(_mm_add_epi32(m(d), m(v))) }),
        ];
        for (prefix, op, n, al, f) in loads {
            let mut s = state(r);
            s.gpr[0] = BASE + off as u64;
            let (d, v) = (s.xmm[0], le(&s.mem[off..off + n]));
            let ok = run(&[prefix, &[0x0f, op, 0x00]].concat(), &mut s);
            assert_eq!(ok, aligned || !al, "{op:02x}");
            if ok {
                assert_eq!(s.xmm[0], f(d, v), "{op:02x}");
            }
        }
        let stores: [(&[u8], u8, usize, bool); 9] = [
            (&[], 0x29, 16, true),
            (&[0x66], 0x7f, 16, true),
            (&[], 0x11, 16, false),
            (&[0xf3], 0x7f, 16, false),
            (&[0x66], 0x7e, 4, false),
            (&[0x66], 0xd6, 8, false),
            (&[0xf3], 0x11, 4, false),
            (&[0xf2], 0x11, 8, false),
            (&[], 0x13, 8, false),
        ];
        for (prefix, op, n, al) in stores {
            let mut s = state(r);
            s.gpr[0] = BASE + off as u64;
            let before = s.mem.clone();
            let v = s.xmm[0];
            let ok = run(&[prefix, &[0x0f, op, 0x00]].concat(), &mut s);
            assert_eq!(ok, aligned || !al, "{op:02x}");
            if ok {
                assert_eq!(le(&s.mem[off..off + n]), v & low(n), "{op:02x}");
                assert_eq!(&s.mem[..off], &before[..off]);
                assert_eq!(&s.mem[off + n..], &before[off + n..]);
            }
        }
        // pinsrw xmm0, word [rax], 5
        let mut s = state(r);
        s.gpr[0] = BASE + off as u64;
        let (d, v) = (s.xmm[0], le(&s.mem[off..off + 2]));
        assert!(run(&[0x66, 0x0f, 0xc4, 0x00, 0x05], &mut s));
        assert_eq!(s.xmm[0], unsafe { u(_mm_insert_epi16::<5>(m(d), v as i32)) });
    }
}

#[test]
fn decodes_and_refusals() {
    // movaps [rsp+0x20], xmm9
    let (i, l) = decode(&[0x44, 0x0f, 0x29, 0x4c, 0x24, 0x20], BASE).unwrap();
    let at = Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: 0x20, rip: false };
    assert!(i == Instr::Sse { op: Sse::Movaps, ps: PsKind::Sll(0), dst: Opnd::Mem(at), src: Opnd::Xmm(9), imm: 0 });
    assert_eq!(l, 6);
    // psrld xmm12, 7
    let (i, _) = decode(&[0x66, 0x41, 0x0f, 0x72, 0xd4, 0x07], BASE).unwrap();
    assert!(i == Instr::Sse { op: Sse::PsImm, ps: PsKind::Srl(4), dst: Opnd::Xmm(12), src: Opnd::Xmm(12), imm: 7 });
    // MMX pxor, MOVHLPS, MOVHPS, PMOVMSKB from memory, FS, LOCK, two mandatory prefixes, a truncated immediate
    for code in [
        &[0x0f, 0xef, 0xc0][..],
        &[0x0f, 0x12, 0xc1],
        &[0x0f, 0x16, 0x00],
        &[0x66, 0x0f, 0xd7, 0x00],
        &[0x64, 0x0f, 0x28, 0x00],
        &[0xf0, 0x0f, 0x28, 0x00],
        &[0x66, 0xf3, 0x0f, 0x6f, 0xc0],
        &[0x66, 0x0f, 0x70, 0xc0],
    ] {
        assert!(decode(code, BASE).is_none(), "{code:02x?}");
    }
    // register operands the decoder never yields
    let mut s = state(&mut Rng(1));
    let i = Instr::Sse { op: Sse::Pxor, ps: PsKind::Sll(0), dst: Opnd::Xmm(200), src: Opnd::Xmm(0), imm: 0 };
    assert!(!exec_sse_x(0, &i, &mut s));
}
