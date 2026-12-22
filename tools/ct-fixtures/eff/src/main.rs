//! The differential test of `ctmir::sem_eff`: the programs of `good`, `real` and `contracts`, whose digests this binary prints, and those of
//! `bad` and `gap`, which it lists. `scripts/eff-check.sh` dumps the crate and runs every program through the semantics' verified twin.
#![allow(dead_code, unused_assignments, unused_unsafe, invalid_reference_casting, unnecessary_transmutes, integer_to_ptr_transmutes)]
pub mod bad;
pub mod contracts;
pub mod gap;
pub mod good;
pub mod real;

macro_rules! run { ($m:ident: $($f:ident)*) => { $( println!("ok {} {}", stringify!($f), $m::$f()); )* } }

fn main() {
    run!(good: t_unsigned t_signed t_unchecked t_bool_char t_enums t_niche t_structs t_union t_slices t_iters t_vec t_drops t_box t_rc t_strings t_sort
        t_btree t_deque t_mem t_layout_alloc t_closures t_recursion t_dyn t_fnptr t_statics t_format t_compare);
    run!(real: r_sha256 r_hmac r_hkdf r_siphash r_gcm r_huffman r_qpack r_client_hello r_ext_list);
    run!(contracts: c_ints c_vec_edit c_vec_make c_vec_refs c_option c_swap);
    for (f, k) in gap::GAP { println!("gap {f} {k}"); }
    for (f, k, strict) in bad::BAD { println!("{} {f} {k}", if *strict { "strict" } else { "ub" }); }
}
