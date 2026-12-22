//! Programs with undefined behaviour: `ctmir::sem_eff` must stop each with the kind in `BAD`, and with no value. They are
//! never run natively.
use crate::good::id;
use std::alloc::{alloc, dealloc, realloc, Layout};
use std::boxed::Box;
use std::vec::Vec;
use core::mem::{transmute, MaybeUninit};
use core::ptr::addr_of;

/// The programs, the kind of undefined behaviour, and in which mode it is that: in each, only under `strict`, or only under `whole`.
pub const BAD: &[(&str, &str, &str)] = &[
    ("b_use_after_free", "Pointer", "ub"),
    ("b_dangling_stack", "Pointer", "ub"),
    ("b_out_of_bounds", "Pointer", "ub"),
    ("b_offset_out", "Arith", "ub"),
    ("b_null", "Pointer", "ub"),
    ("b_int_ptr", "Pointer", "ub"),
    ("b_neighbour", "Pointer", "ub"),
    ("b_misaligned", "Align", "ub"),
    ("b_uninit", "Invalid", "ub"),
    ("b_padding", "Invalid", "ub"),
    ("b_bool", "Invalid", "ub"),
    ("b_char", "Invalid", "ub"),
    ("b_enum", "Invalid", "ub"),
    ("b_null_ref", "Invalid", "ub"),
    ("b_nonzero", "Invalid", "ub"),
    ("b_add", "Arith", "ub"),
    ("b_shl", "Arith", "ub"),
    ("b_mul_signed", "Arith", "ub"),
    ("b_double_free", "Alloc", "ub"),
    ("b_free_size", "Alloc", "ub"),
    ("b_free_stack", "Alloc", "ub"),
    ("b_free_inner", "Alloc", "ub"),
    ("b_realloc_stale", "Pointer", "ub"),
    ("b_alloc_zero", "Alloc", "ub"),
    ("b_write_const", "ReadOnly", "ub"),
    ("b_unreachable", "Unreachable", "ub"),
    ("b_assume", "Unreachable", "ub"),
    ("b_index", "Unreachable", "ub"),
    ("b_copy_overlap", "Alias", "ub"),
    ("b_int_of_ptr_bytes", "Invalid", "ub"),
    ("b_ptr_dist", "Arith", "ub"),
    ("b_write_shared", "Alias", "strict"),
    ("b_shared_changed", "Alias", "strict"),
    ("b_two_muts", "Alias", "strict"),
    ("b_variant_projection", "Inactive", "strict"),
    ("b_variant_meta", "Inactive", "strict"),
    ("b_follow_dangling", "Pointer", "strict"),
    ("b_follow_short", "Pointer", "strict"),
    ("b_dead_mut_arg", "Inactive", "strict"),
    ("b_short_mut_arg", "Pointer", "strict"),
    ("b_int_of_ptr", "Invalid", "whole"),
    ("b_half_ptrs", "Invalid", "whole"),
];

pub fn b_use_after_free() -> u64 {
    let b = Box::new(id(5u64));
    let p: *const u64 = &*b;
    drop(b);
    unsafe { *p }
}

#[inline(never)]
fn local() -> *const u64 { let x = id(3u64); addr_of!(x) }

pub fn b_dangling_stack() -> u64 { unsafe { *local() } }

pub fn b_out_of_bounds() -> u64 {
    let v = std::vec![1u64, 2, 3];
    unsafe { *v.as_ptr().add(id(3)) }
}

pub fn b_offset_out() -> u64 {
    let v = [1u64, 2, 3];
    unsafe { v.as_ptr().add(id(5)) as u64 }
}

pub fn b_null() -> u64 { unsafe { *id(core::ptr::null::<u64>()) } }

pub fn b_int_ptr() -> u64 {
    let x = id(9u64);
    let a = addr_of!(x).addr();
    unsafe { *core::ptr::without_provenance::<u64>(a) }
}

/// In bounds of another object than the pointer's.
pub fn b_neighbour() -> u64 {
    let (x, y) = (Box::new(id(1u64)), Box::new(id(2u64)));
    let (p, q) = (&*x as *const u64, &*y as *const u64);
    unsafe { *p.wrapping_byte_add(q.addr().wrapping_sub(p.addr())) }
}

pub fn b_misaligned() -> u64 {
    let v = [1u64, 2];
    unsafe { *(v.as_ptr() as *const u8).add(id(4)).cast::<u64>() }
}

pub fn b_uninit() -> u64 {
    let u = MaybeUninit::<u64>::uninit();
    unsafe { id(u).assume_init() }
}

#[derive(Clone, Copy)]
#[repr(C)]
struct Gap { a: u8, b: u32 }

pub fn b_padding() -> u64 {
    let g = id(Gap { a: 1, b: 2 });
    let p = addr_of!(g) as *const u8;
    unsafe { *p.add(id(1)) as u64 + g.a as u64 + g.b as u64 }
}

pub fn b_bool() -> u64 { let b: bool = unsafe { transmute(id(2u8)) }; b as u64 }

pub fn b_char() -> u64 { let c: char = unsafe { transmute(id(0xd800u32)) }; c as u64 }

#[repr(u8)]
#[derive(Clone, Copy)]
enum E3 { A = 1, B = 2, C = 4 }

pub fn b_enum() -> u64 {
    let _ = (E3::A, E3::B, E3::C);
    let e: E3 = unsafe { transmute(id(3u8)) };
    match id(e) { E3::A => 1, E3::B => 2, E3::C => 3 }
}

pub fn b_null_ref() -> u64 { let r: &u64 = unsafe { transmute(id(0usize)) }; addr_of!(*r) as u64 }

pub fn b_nonzero() -> u64 { let n: core::num::NonZeroU32 = unsafe { transmute(id(0u32)) }; id(n).get() as u64 }

pub fn b_add() -> u64 { unsafe { id(250u8).unchecked_add(id(6)) as u64 } }

pub fn b_shl() -> u64 { unsafe { id(1u32).unchecked_shl(id(32)) as u64 } }

pub fn b_mul_signed() -> u64 { unsafe { id(i64::MIN).unchecked_mul(id(-1)) as u64 } }

fn lay(n: usize) -> Layout { unsafe { Layout::from_size_align_unchecked(id(n), 8) } }

pub fn b_double_free() -> u64 {
    unsafe {
        let p = alloc(lay(8));
        dealloc(p, lay(8));
        dealloc(p, lay(8));
    }
    1
}

pub fn b_free_size() -> u64 { unsafe { dealloc(alloc(lay(16)), lay(8)) }; 1 }

pub fn b_free_stack() -> u64 {
    let mut x = id(7u64);
    unsafe { dealloc((&raw mut x).cast(), lay(8)) };
    x
}

pub fn b_free_inner() -> u64 { unsafe { dealloc(alloc(lay(16)).add(8), lay(8)) }; 1 }

pub fn b_realloc_stale() -> u64 {
    unsafe {
        let p = alloc(lay(8)) as *mut u64;
        p.write(4);
        let _ = realloc(p.cast(), lay(8), 16);
        p.read()
    }
}

pub fn b_alloc_zero() -> u64 { unsafe { alloc(lay(0)) as u64 } }

pub fn b_write_const() -> u64 {
    let r: &'static [u8] = id(b"const");
    let p = r.as_ptr() as *mut u8;
    unsafe { *p = 1 };
    1
}

pub fn b_unreachable() -> u64 { if id(true) { unsafe { core::hint::unreachable_unchecked() } } else { 1 } }

pub fn b_assume() -> u64 { unsafe { core::hint::assert_unchecked(id(false)) }; 1 }

pub fn b_index() -> u64 {
    let v = [1u64, 2, 3];
    unsafe { *id(&v[..]).get_unchecked(id(3)) }
}

pub fn b_copy_overlap() -> u64 {
    let mut a = [1u32, 2, 3, 4];
    let p = a.as_mut_ptr();
    unsafe { core::ptr::copy_nonoverlapping(p, p.add(1), id(2)) };
    a[1] as u64
}

/// The bytes of a pointer are no plain integer to `raw_eq`.
pub fn b_int_of_ptr_bytes() -> u64 {
    let x = id(1u64);
    let a = id([addr_of!(x), addr_of!(x)]);
    let r: &[usize; 2] = unsafe { &*addr_of!(a).cast() };
    (id(r) == id(&[1usize, 2])) as u64
}

pub fn b_ptr_dist() -> u64 {
    let v = [1u32, 2, 3];
    let p = v.as_ptr();
    unsafe { p.offset_from_unsigned(p.add(id(1))) as u64 }
}

pub fn b_write_shared() -> u64 {
    let mut x = id(1u64);
    let p = id(&x) as *const u64 as *mut u64;
    unsafe { *p = 2 };
    x += 1;
    x
}

pub fn b_shared_changed() -> u64 {
    let mut x = id(1u64);
    let p = &raw mut x;
    let r: &u64 = id(unsafe { &*p });
    unsafe { *id(p) = 2 };
    *r
}

#[inline(never)]
fn two(a: &mut u32, b: &mut u32) -> u64 { *a = 1; *b = 2; *a as u64 }

pub fn b_two_muts() -> u64 {
    let mut x = id(0u32);
    let p = &raw mut x;
    unsafe { two(&mut *p, &mut *p) }
}

#[derive(Clone, Copy)]
struct Two { a: u32, b: u32 }

enum Slot { Full(Two), List(&'static [u32]), Empty(u64) }

#[inline(never)]
fn second(p: *const Two) -> *const u32 { unsafe { addr_of!((*p).b) } }

#[inline(never)]
fn first(p: *const Two) -> *const u32 { unsafe { addr_of!((*p).a) } }

/// A place made through a variant that is no longer there, without any access.
pub fn b_variant_projection() -> u64 {
    let mut s = id(Slot::Full(Two { a: 1, b: 2 }));
    let p = match &mut s { Slot::Full(t) => &raw mut *t as *const Two, _ => return 0 };
    s = Slot::Empty(9);
    let q = second(p);
    if let Slot::Empty(n) = s { n + q.is_null() as u64 } else { 0 }
}

/// The length of a slice pointer made through a variant that is no longer there.
pub fn b_variant_meta() -> u64 {
    let mut s = id(MaybeArr::Full([1, 2, 3]));
    let p: *const [u32] = match &mut s { MaybeArr::Full(t) => &raw mut t[..], _ => return 0 };
    s = MaybeArr::Empty(9);
    let n = len(p);
    if let MaybeArr::Empty(k) = s { k + n as u64 } else { 0 }
}

enum MaybeArr { Full([u32; 3]), Empty(u64) }

#[inline(never)]
fn len(p: *const [u32]) -> usize { p.len() }

/// Following a freed pointer without an access.
pub fn b_follow_dangling() -> u64 {
    let b = Box::new(id(Two { a: 1, b: 2 }));
    let p: *const Two = &*b;
    drop(b);
    first(p).is_null() as u64
}

/// Following a pointer to fewer bytes than its type has.
pub fn b_follow_short() -> u64 {
    let v: Vec<u32> = std::vec![1];
    second(v.as_ptr().cast()).is_null() as u64 + v.len() as u64
}

#[inline(never)]
fn unused<T>(_: &mut T) -> u64 { 7 }

/// A `&mut` argument whose memory is freed before the call, and not used in it.
pub fn b_dead_mut_arg() -> u64 {
    let p = Box::into_raw(Box::new(id(5u64)));
    let r: &mut u64 = id(unsafe { &mut *p });
    unsafe { dealloc(p.cast(), lay(8)) };
    unused(r)
}

/// A `&mut` argument to fewer bytes than its type has, and not used in the call.
pub fn b_short_mut_arg() -> u64 {
    let mut x = id(5u32);
    let r: &mut [u32; 2] = unsafe { transmute(&raw mut x) };
    unused(r)
}

/// Defined in Rust, as the address; not under `EEnv::whole`.
pub fn b_int_of_ptr() -> u64 {
    let x = id(7u64);
    let p = id(&x as *const u64);
    let a = unsafe { *(addr_of!(p) as *const usize) };
    (a == p.addr()) as u64
}

/// The two halves of two pointers, read as one.
pub fn b_half_ptrs() -> u64 {
    let (x, y) = (id([1u64, 2]), id(3u64));
    let ps = id([x.as_ptr(), &y as *const u64]);
    let q = unsafe { core::ptr::read_unaligned((addr_of!(ps) as *const u8).add(id(4)) as *const *const u64) };
    (q.addr() != 0) as u64
}
