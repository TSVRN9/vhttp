# Area cl-vest: what the shipped server links

End state: the verified crates link core, a slice of alloc and vstd's exec wrappers, and nothing else; every fn they take from
there is on one list, with what is assumed of it, and a gate holds the list to the shipped MIR.

## Where the list comes from
The MIR dumps of the shipped build (`scripts/ct-check.sh`'s `out/shipped`). `tools/std_items.py` walks from `os::main`; an edge
from one of our crates to a fn of another crate is an item of `tools/std-items.txt`. `crates/os` is the unverified adapter: its
std items (sockets, files, clock, exit) are the OS boundary and stay.

Linked besides our crates: `vstd` and `verus_builtin` (exec wrappers `slice_subrange`, `set`, `set_and_swap`, `unreached`, and
the erased ghost constructors), and `libc`, under `crates/os` alone (its system calls). Gone: `vest_lib` (tr-28).

## Decisions
- `byteq::vecs` holds our bodies for std helpers whose vstd spec is only assumed; its ensures are vstd's or stronger.
- `Vec::extend_from_slice` has one caller, `byteq::vecs::extend`. A push loop in its place was tried: 985 ns against 58 ns for
  1200 octets. Likewise `slice_to_vec` and `byteq::vecs::to_vec`: ctmir's step bounds hold of bodies that pass no `&mut`, so
  any other body lost the bounds of five frame parsers.
- `vec![x; n]` (`from_elem`) stays. A push loop in its place was tried: it filled a 32 KiB stream buffer in 48 us against 1 us
  (`alloc_zeroed` leaves fresh pages untouched), and `CapVec`'s one exact allocation then rests on `with_capacity`'s promise.
- Also kept: `Vec::{new, with_capacity, push, pop, len, as_slice, truncate}` (`truncate` is O(1) in `CapVec::into_vec`; a pop loop
  would be unticked work), indexing, `Box`, `mem::swap` (no safe body exists), `slice_subrange`, wrapping arithmetic.
- `crates/os` is back on the `libc` crate: it is now one system call a method (`shell::sys::Sys`), 14 of them, so the crate's
  declarations are worth more than our own.
- `vest_lib` set `global size_of usize == 8` for every proof that saw it. No crate declares a width now: `shell`'s `holds`
  compares its `u64` slot number before the cast, `IdRing::push` compares the room before the wrap.
- `vec![x]` stays in loader's `load_end`: `with_capacity` and `push` there made the drop of the configuration look secret.
- `Option`'s `is_some`, `is_none`, `take` and `unwrap` are core's, a line each; not worth a wrapper.

## Order
1. h3, wire, quic off vest_lib: done.
2. The cold helpers: append, insert, remove, copy_from_slice, saturating_add, `Vec::into_iter`, array
   and `Option` `==`, `Vec::clone`: done.
3. The single-use `Option`, `Result` and `Deref` items: done.
4. The list and its gate: done.
5. ctmir's std model rows no shipped body uses (carryover cth-std-rows; the area "the verified MIR analyser" owns those files).
6. h3 after vest_lib: done. What it still takes from outside is on the list, all of it kept above: `Vec`'s and `Option`'s
   primitives, indexing, `Box`, `mem::swap`, `slice_subrange`, `vec![x; n]`. No carryover row names more.
