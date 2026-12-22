//! The differential test of `ctmir::sem_eff`: the programs of `good`, whose digests this binary prints, and those of
//! `bad` and `gap`, which it lists. `scripts/eff-check.sh` dumps the crate and runs every program through the semantics' verified twin.
#![allow(dead_code, unused_assignments, unused_unsafe, invalid_reference_casting, unnecessary_transmutes, integer_to_ptr_transmutes)]
pub mod bad;
pub mod gap;
pub mod good;

macro_rules! run { ($($f:ident)*) => { $( println!("ok {} {}", stringify!($f), good::$f()); )* } }

fn main() {
    run!(t_unsigned t_signed t_unchecked t_bool_char t_enums t_niche t_structs t_union t_slices t_iters t_vec t_drops t_box t_rc t_strings t_sort
        t_btree t_deque t_mem t_layout_alloc t_closures t_recursion t_dyn t_fnptr t_statics t_format);
    for (f, k) in gap::GAP { println!("gap {f} {k}"); }
    for (f, k, strict) in bad::BAD { println!("{} {f} {k}", if *strict { "strict" } else { "ub" }); }
}
