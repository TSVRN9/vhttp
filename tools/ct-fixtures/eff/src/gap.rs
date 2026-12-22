//! Programs with a defined result that `ctmir::sem_eff` does not cover: it stops each, and gives none a wrong value.
//! A program that starts to pass belongs in `good`.
use crate::good::{id, mix, Animal, Cat};
use std::rc::Rc;

/// The programs, and what the semantics gives instead of the value.
pub const GAP: &[(&str, &str)] = &[
    ("g_array_by_value", "unsup"),
    ("g_rotate", "unsup"),
    ("g_bitreverse", "unsup"),
    ("g_cttz", "unsup"),
    ("g_offset_from", "unsup"),
    ("g_cmp_bytes", "unsup"),
    ("g_slice_eq", "unsup"),
    ("g_sort_long", "unsup"),
    ("g_rc_dyn", "unsup"),
    ("g_box_fnonce", "unsup"),
    ("g_str_find", "unsup"),
    ("g_packed", "Align"),
];

/// `<[T; N]>::into_iter` unsizes a pointer to a struct whose last field is the array.
pub fn g_array_by_value() -> u64 {
    let mut h = 1;
    for x in id([3u64, 4, 5]) { h = mix(h, x); }
    h
}

pub fn g_rotate() -> u64 { id(5u64).rotate_left(id(61)) }

pub fn g_bitreverse() -> u64 { id(5u64).reverse_bits() }

pub fn g_cttz() -> u64 { id(8u64).trailing_zeros() as u64 }

pub fn g_offset_from() -> u64 {
    let v = [1u32, 2, 3];
    let p = v.as_ptr();
    unsafe { p.offset_from(p.add(id(1))) as u64 }
}

pub fn g_cmp_bytes() -> u64 { (id(&[1u8, 2][..]) < id(&[1u8, 3][..])) as u64 }

pub fn g_slice_eq() -> u64 { (id(&[1u32, 2][..]) == id(&[1u32, 3][..])) as u64 }

/// More than 20 elements: `sort` takes a logarithm of the length.
pub fn g_sort_long() -> u64 {
    let mut x = id(12345u32);
    let mut v: Vec<u32> = (0..80).map(|_| { x = x.wrapping_mul(1103515245).wrapping_add(12345); x >> 20 }).collect();
    v.sort();
    v.iter().fold(11, |h, x| mix(h, *x as u64))
}

/// `Rc<T>` to `Rc<dyn Trait>` unsizes a pointer to a struct whose last field is the `T`.
pub fn g_rc_dyn() -> u64 {
    let s: Rc<dyn Animal> = Rc::new(Cat(8));
    s.legs()
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
struct Pk { a: u8, b: u32, c: u16 }

/// Reads of the fields of a packed struct, which need no alignment.
pub fn g_packed() -> u64 {
    let k = id(Pk { a: 1, b: 0xdead_beef, c: 5 });
    let b = k.b;
    b as u64 + k.a as u64 + k.c as u64
}

/// The call takes an unsized closure by value.
pub fn g_box_fnonce() -> u64 {
    let o: Box<dyn FnOnce() -> usize> = { let v = std::vec![1u8, 2]; Box::new(move || v.len()) };
    o() as u64
}

/// A pattern of one `char` or a `&str` compares bytes.
pub fn g_str_find() -> u64 { id("alphabeta").find(id("eta")).unwrap_or(0) as u64 }
