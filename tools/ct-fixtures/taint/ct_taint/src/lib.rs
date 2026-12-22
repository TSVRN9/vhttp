//! The secret-reach check's fixtures, built only by `scripts/ct-check.sh` under ct-driver. Each
//! `taint-*.txt` beside this crate declares a source here; `taint-ok.txt` lists every fn its
//! source reaches and must pass, and each other file must fail with the line it names.
use std::sync::atomic::{AtomicU64, Ordering};

/// What `leak_static` writes a secret into.
pub static SINK: AtomicU64 = AtomicU64::new(0);

/// The source (`taint-ok.txt`): `f` is secret but for its header byte `f[0]`, which `n` holds.
/// Its flows are clean (it indexes `f` by constants only), so it needs no entry.
#[inline(never)]
pub fn load(f: &[u8; 8]) -> u64 {
    let n = f[0] as u64;
    let k = decode(f);
    gate(&k, n)
}

/// Reached from `load`: it indexes a table by a secret, so it needs its exclusion in `taint-ok.txt`
/// (dropped in the negative control).
#[inline(never)]
fn decode(f: &[u8; 8]) -> [u64; 2] {
    let t = [1u64, 2, 3, 4];
    [t[(f[1] & 3) as usize] | (f[2] as u64) << 8, f[3] as u64 ^ f[4] as u64]
}

/// Followed (no entry): it branches on `is_empty`'s result (a length, public) and on the verdict of
/// the root `valid` (`taint-ok.txt`'s `verdict` entry); a demo's source adds a branch on `pick`'s variant.
#[inline(never)]
fn gate(k: &[u64; 2], n: u64) -> u64 {
    if is_empty(k) {
        return n;
    }
    if valid(k) { check(k, n) } else { n }
}

/// A branch on the variant an excluded fn computes from a secret (a demo's source, with `pick`
/// excluded): the variant is secret, so this fn is not clean.
#[inline(never)]
pub fn on_pick(f: &[u8; 8]) -> u64 {
    match pick(f) {
        Some(x) => x,
        None => 0,
    }
}

/// A secret's variant: `None` when a secret byte is zero (excluded in the demo).
#[inline(never)]
fn pick(f: &[u8; 8]) -> Option<u64> {
    if f[1] == 0 { None } else { Some(f[2] as u64) }
}

/// Followed: its result is a length (public), so a caller's branch on it is clean.
#[inline(never)]
fn is_empty(k: &[u64]) -> bool {
    k.len() == 0
}

/// A root (`manifest.txt`) returning an accept bit: `k` secret.
#[inline(never)]
pub fn valid(k: &[u64; 2]) -> bool {
    (k[0] ^ k[1]) != 0
}

/// The root (`manifest.txt`): `k` secret, `n` public.
#[inline(never)]
pub fn check(k: &[u64; 2], n: u64) -> u64 {
    k[0] ^ k[1] ^ n
}

/// A division of a secret (a demo's source): not clean.
#[inline(never)]
pub fn div_by(x: u64) -> u64 {
    x / 7
}

/// A shift by a secret amount (a demo's source): not clean.
#[inline(never)]
pub fn shift_by(x: u64) -> u64 {
    1u64 << (x & 63)
}

/// A call through a fn pointer (`taint-fnptr.txt`): the reach cannot follow it.
#[inline(never)]
pub fn via_ptr(x: u64, g: fn(u64) -> u64) -> u64 {
    g(x)
}

/// A secret written into a static (`taint-static.txt`): the reach does not track statics.
#[inline(never)]
pub fn leak_static(x: u64) {
    SINK.store(x, Ordering::Relaxed)
}

/// An `assume` (`assert_unchecked`) before a branch on a secret (a demo's source): the `assume` carries nothing and
/// hides nothing, so the branch still makes this fn unclean.
#[inline(never)]
pub fn assume_then_branch(x: u64) -> u64 {
    unsafe { std::hint::assert_unchecked(x < 1 << 40) };
    if x > 5 { 1 } else { 0 }
}

/// A secret copied into a fresh buffer (`to_vec`'s `copy_nonoverlapping`), then a branch on a byte of the copy (a demo's
/// source): the copy carries the secret, so this fn is unclean.
#[inline(never)]
pub fn copy_branch(f: &[u8; 8]) -> u64 {
    let v = f.to_vec();
    if v[1] > 5 { 1 } else { 0 }
}

/// A `copy_nonoverlapping` of a secret count of bytes (a demo's source): the count decides the copy's work, so the fn
/// holding the copy is unclean.
#[inline(never)]
pub fn copy_by(x: u64, src: &[u8; 8], dst: &mut [u8; 8]) {
    unsafe { std::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), (x & 7) as usize) }
}

/// A std fn that branches on a secret (a demo's source): `Ord::max` is followed like any fn with a body, and is unclean.
#[inline(never)]
pub fn std_max(x: u64) -> u64 {
    x.max(9)
}

/// A secret written into a `Vec`'s length (a demo's source, with a `length` entry for `Vec`'s `len`): `set_len` writes
/// it into the field the entry declares public, so the write fails.
#[inline(never)]
pub fn secret_len(x: u64) -> usize {
    let mut v: Vec<u8> = Vec::with_capacity(64);
    unsafe { v.set_len((x & 63) as usize) };
    v.len()
}

/// What `cell` hands out.
static mut CELL: u64 = 0;

/// A pointer into a static (no secret reaches it, so the reach does not analyse it).
#[inline(never)]
fn cell() -> &'static mut u64 {
    unsafe { &mut *std::ptr::addr_of_mut!(CELL) }
}

/// A secret written through the pointer `cell` returns (a demo's source): it lands in a static the reach does not track.
#[inline(never)]
pub fn leak_cell(x: u64) {
    *cell() = x;
}

extern "C" {
    /// A fn with no body (never linked: the crate is built only as an rlib).
    fn ext_buf() -> *mut u8;
}

/// A secret written through the pointer a fn with no body returns (a demo's source): it may point anywhere.
#[inline(never)]
pub fn leak_ext(x: u8) {
    unsafe { *ext_buf() = x }
}

/// No source reaches it (`taint-stale.txt` excludes it).
#[inline(never)]
pub fn unreached(x: u64) -> u64 {
    x.rotate_left(3)
}

/// Wraps a secret in an `Option`: the tag is `Some`, public; only the payload is secret.
#[inline(never)]
fn wrap(x: u64) -> Option<u64> {
    Some(x)
}

/// A branch on the tag of an enum whose payload alone is secret (a demo's source): clean, so followed.
#[inline(never)]
pub fn tag_ok(x: u64) -> u64 {
    match wrap(x) {
        Some(v) => v ^ 1,
        None => 0,
    }
}

/// A branch on the secret payload of the same enum (a demo's source): not clean.
#[inline(never)]
pub fn payload_branch(x: u64) -> u64 {
    match wrap(x) {
        Some(v) if v > 5 => 1,
        _ => 0,
    }
}

/// A secret punned into an enum by a transmute, then a branch on its tag (a demo's source): the tag is secret. (The arm
/// calls `put` so the optimizer keeps the branch rather than computing the tag into the result.)
#[inline(never)]
pub fn pun_tag(x: u64) -> u64 {
    let o: Option<std::num::NonZeroU64> = unsafe { std::mem::transmute(x) };
    let mut y = 0u64;
    if o.is_some() {
        put(&mut y, 1);
    }
    y
}

/// Writes `x` through `p`.
#[inline(never)]
fn put(p: &mut u64, x: u64) {
    *p = x
}

/// A secret written through a borrow into this fn's own local, then a branch on it (a demo's source): not clean.
#[inline(never)]
pub fn via_borrow(x: u64) -> u64 {
    let mut y = 0u64;
    put(&mut y, x);
    if y > 5 { 1 } else { 0 }
}

/// A secret's bytes copied by a typed copy of different pointee type into an enum's storage, then a branch on its tag (a
/// demo's source): the copy puns the secret into the tag.
#[inline(never)]
pub fn cno_tag(x: u64) -> u64 {
    let mut o: Option<std::num::NonZeroU64> = None;
    unsafe { std::ptr::copy_nonoverlapping(&x as *const u64 as *const Option<std::num::NonZeroU64>, &mut o, 1) };
    let mut y = 0u64;
    if o.is_some() {
        put(&mut y, 1);
    }
    y
}

/// A branch on the address of a buffer holding a secret (a demo's source): the address is public, so the fn is clean.
#[inline(never)]
pub fn addr_ok(x: u64) -> u64 {
    let b = [x, 1];
    let p = &b as *const [u64; 2];
    if p.addr() & 7 == 0 { b[1] } else { 0 }
}

/// A value with drop glue and no heap (so no allocator shim enters the demos).
pub struct D(u64);

impl Drop for D {
    #[inline(never)]
    fn drop(&mut self) {
        put(&mut self.0, 0)
    }
}

/// A drop of an enum whose payload alone is secret (a demo's source): its drop glue branches on a public tag, so it is
/// clean.
#[inline(never)]
pub fn drop_ok(x: u64, b: bool) {
    let _o = if b { Some(D(x)) } else { None };
}

/// Sets `o`'s variant from a secret (excluded in the demo).
#[inline(never)]
fn set_opt(x: u64, o: &mut Option<D>) {
    if x > 5 {
        *o = Some(D(x))
    }
}

/// A drop of an enum whose variant an excluded callee computed from a secret (a demo's source, with `set_opt`
/// excluded): the tag is secret, so the drop glue's branch on it is not clean.
#[inline(never)]
pub fn drop_tag(x: u64) {
    let mut o = None;
    set_opt(x, &mut o);
}

/// Two views of 8 bytes.
pub union U {
    a: u64,
    b: Option<std::num::NonZeroU64>,
}

/// A secret written into a union and read back as an enum, then a branch on its tag (a demo's source): the union puns
/// the secret into the tag.
#[inline(never)]
pub fn union_tag(x: u64) -> u64 {
    let u = U { a: x };
    let o = unsafe { u.b };
    let mut y = 0u64;
    if o.is_some() {
        put(&mut y, 1);
    }
    y
}

/// A secret written into a fresh block (a demo's source): the block's pointer comes from `__rust_alloc`, which the heap
/// model vouches for (no `fresh` entry), and the block is never freed.
#[inline(never)]
pub fn heap_ok(x: u64) -> u64 {
    let r: &mut u64 = Box::leak(Box::new(0));
    *r = x;
    *r ^ 1
}

/// An allocation whose size is a secret (a demo's source): the allocator's work depends on it, so the call breaks the
/// heap model's terms.
#[inline(never)]
pub fn alloc_secret(x: usize) -> *mut u8 {
    unsafe { std::alloc::alloc(std::alloc::Layout::from_size_align_unchecked(x, 1)) }
}

/// A secret byte written by `write_bytes` over a `Vec` (a demo's source, with a `length` entry for `Vec`'s `len`): it
/// lands in the length.
#[inline(never)]
pub fn wb_len(x: u8) {
    let mut v: Vec<u8> = Vec::new();
    unsafe { std::ptr::write_bytes(&mut v as *mut Vec<u8>, x, 1) };
    std::mem::forget(v);
}

/// Hands back a pointer into its argument (the reach follows it).
#[inline(never)]
fn slot(o: &mut Option<std::num::NonZeroU64>) -> &mut Option<std::num::NonZeroU64> {
    o
}

/// A secret punned into an enum and written through the pointer a followed callee returned into this fn's local, then a
/// branch on that local's tag (a demo's source): the write lands in the local, whose tag is secret.
#[inline(never)]
pub fn back_tag(x: u64) -> u64 {
    let mut o: Option<std::num::NonZeroU64> = None;
    let p = slot(&mut o);
    *p = unsafe { std::mem::transmute::<u64, Option<std::num::NonZeroU64>>(x) };
    let mut y = 0u64;
    if o.is_some() {
        put(&mut y, 1);
    }
    y
}

/// Two views of one byte.
pub union UB {
    a: u8,
    b: bool,
}

/// A secret byte written into a union's byte field and read back as its bool, then a branch on it (a demo's source): the
/// write is a pun, so the union's bool byte is secret (docs/rca/2026-12-08-taint-pun-write.md).
#[inline(never)]
pub fn union_bool(x: u8, mut u: UB) -> u64 {
    u.a = x;
    let o = unsafe { u.b };
    let mut y = 0u64;
    if o {
        put(&mut y, 1);
    }
    y
}

/// A root (`manifest.txt`) returning an accept bit beside a secret payload: `k` secret.
#[inline(never)]
pub fn split(k: &[u64; 2]) -> (bool, [u64; 2]) {
    ((k[0] ^ k[1]) != 0, [k[0] ^ 1, k[1]])
}

/// A branch on a root's accept bit beside its secret payload (a demo's source): clean when `split` is a `verdict`, whose
/// result's bool field is then public while the array beside it stays secret.
#[inline(never)]
pub fn acc_gate(x: u64) -> u64 {
    let (ok, v) = split(&[x, 1]);
    if ok { v[0] } else { 0 }
}

/// A root (`manifest.txt`) whose result's variant is fixed: `k` secret.
#[inline(never)]
pub fn seal(k: &[u64; 2]) -> Option<u64> {
    Some(k[0] ^ k[1])
}

/// A branch on the variant of a root's result, the root's arguments holding no secret tag (a demo's source): ct-check's
/// theorem keeps a secret's shape, so the tag is public and this fn is clean.
#[inline(never)]
pub fn root_tag(x: u64) -> u64 {
    match seal(&[x, 1]) {
        Some(v) => v,
        None => 0,
    }
}

/// A root (`manifest.txt`) passing its argument's variant on: `o` secret (its shape public to ct-check).
#[inline(never)]
pub fn rewrap(o: &Option<u64>) -> Option<u64> {
    match o {
        Some(v) => Some(v ^ 1),
        None => None,
    }
}

/// A branch on the variant of a root's result whose argument's variant is secret (a demo's source, with `pick`
/// excluded): the root passes the tag on, so this fn is not clean.
#[inline(never)]
pub fn root_tag_in(f: &[u8; 8]) -> u64 {
    let o = pick(f);
    match rewrap(&o) {
        Some(v) => v,
        None => 0,
    }
}

/// A pair whose fields part a public byte from a secret one (the deep tables' field separation, CT-PROVE9).
pub struct Pair {
    pub open: u64,
    pub sec: u64,
}

/// Reads the public field behind a reference: followed per call site, so its result carries only that field's facts.
#[inline(never)]
fn open_of(p: &Pair) -> u64 {
    p.open
}

/// A branch on a public field read behind a reference beside a secret field (a demo's source): the shallow test takes
/// the referent's taint for the read and fails; the deep test (`dflow_ok`) parts the fields and passes.
#[inline(never)]
pub fn deep_field(x: u64) -> u64 {
    let p = Pair { open: 3, sec: x };
    if open_of(&p) == 0 { p.sec } else { 0 }
}

/// Hands back a pointer into its argument's memory through a local of its own (`q`): the exit link names `q`'s place,
/// not the parameter's (docs/rca/2026-12-09-taint-deep-exit-links.md, CTP9-R11).
#[inline(never)]
fn open_mut(p: &mut Pair) -> &mut u64 {
    let q = &mut *p;
    &mut q.open
}

/// A secret written through the pointer `open_mut` returns, then a branch on the field it lands in (a demo's source):
/// not clean, by either test.
#[inline(never)]
pub fn exit_link(x: u64) -> u64 {
    let mut p = Pair { open: 0, sec: 1 };
    *open_mut(&mut p) = x;
    if p.open == 0 { 1 } else { 2 }
}

/// Hands its argument back (a demo excludes it, so its result carries every kind at its root path, `[]`).
#[inline(never)]
pub fn ext_ref(x: &u64) -> &u64 {
    x
}

/// Copies the memory `p` points at into a local: in an instance whose context holds `p`'s facts only at `[]` (cut above
/// the pointer), the copy must still take them (docs/rca/2026-12-09-taint-deep-exit-links.md, CTP9-R12).
#[inline(never)]
fn copy_from(p: &u64) -> u64 {
    let mut y = 0u64;
    unsafe { core::ptr::copy_nonoverlapping(p as *const u64, &mut y as *mut u64, 1) };
    y
}

/// A branch on a copy of memory an excluded fn's result points at (a demo's source, with `ext_ref` excluded): not clean,
/// by either test.
#[inline(never)]
pub fn cut_copy(x: u64) -> u64 {
    let r = ext_ref(&x);
    if copy_from(r) == 0 { 1 } else { 2 }
}

/// Branches on its argument; reached only through `pass_on`.
#[inline(never)]
fn branchy(x: u64) -> u64 {
    if x == 0 { 1 } else { 2 }
}

/// Hands its argument to `branchy` (a demo excludes it).
#[inline(never)]
pub fn pass_on(x: u64) -> u64 {
    branchy(x) ^ 1
}

/// A secret handed through an excluded fn to one that branches on it (a demo's source, with `pass_on` excluded): `branchy`
/// is not clean; the excluded fn's instance takes the secret it is handed
/// (docs/rca/2026-12-09-taint-deep-excluded-context.md).
#[inline(never)]
pub fn via_excl(x: u64) -> u64 {
    pass_on(x)
}

/// A pointer to a secret, and one further value beside it (the address levels' fixtures, sc-ct-taint-addr).
pub struct Held {
    pub at: *const u64,
    pub n: u64,
}

/// Whether the pointer `h` holds is null: an address read one dereference away.
#[inline(never)]
fn held_null(h: &Held) -> bool {
    h.at.is_null()
}

/// A branch on a public address read behind a reference, the memory it points to secret (a demo's source): clean, since
/// no secret decides that address.
#[inline(never)]
pub fn behind_ok(x: u64) -> u64 {
    let h = Held { at: &x, n: 1 };
    if held_null(&h) { 0 } else { h.n }
}

/// Picks one of two places by a secret (a demo excludes it, so its result's address is secret).
#[inline(never)]
pub fn pick_at(x: &[u64; 2]) -> &u64 {
    if x[0] == 0 { &x[0] } else { &x[1] }
}

/// The same read of an address an excluded fn computed from the secret (a demo's source): not clean.
#[inline(never)]
pub fn behind_bad(x: [u64; 2]) -> u64 {
    let h = Held { at: pick_at(&x), n: 1 };
    if held_null(&h) { 0 } else { h.n }
}

/// Stores `v` where `d` points.
#[inline(never)]
fn store_at(d: &mut *const u64, v: *const u64) {
    *d = v;
}

/// A secret address written through a borrow into a local's own storage, then a branch on it (a demo's source): the write
/// lands in the local, so not clean.
#[inline(never)]
pub fn addr_back(x: [u64; 2]) -> u64 {
    let mut p: *const u64 = &x[0];
    store_at(&mut p, pick_at(&x));
    if p.is_null() { 1 } else { 2 }
}

/// Hands a pointer back; its own flows are clean in every call.
#[inline(never)]
fn same_at(p: *const u64) -> *const u64 {
    p
}

/// A branch on the result of a clean call of `same_at`, which another call hands a secret address (a demo's source): each
/// result is read in its own call's context, so this one is clean.
#[inline(never)]
pub fn ctx_ok(x: [u64; 2]) -> u64 {
    let y = [x[0], x[1]]; // its bytes secret, no address among them (a source has every bit)
    let q = same_at(&y[0]);
    let r = same_at(pick_at(&x));
    if q.is_null() { 1 } else { unsafe { *r } }
}

/// A branch on the result of the call that is handed the secret address (a demo's source): not clean.
#[inline(never)]
pub fn ctx_bad(x: [u64; 2]) -> u64 {
    let y = [x[0], x[1]];
    let q = same_at(&y[0]);
    let r = same_at(pick_at(&x));
    if r.is_null() { 1 } else { unsafe { *q } }
}

/// A secret pushed into a buffer that then grows (a demo's source): `realloc` is handed a block that holds the secret, and
/// its result's address and variant stay public (`sem_heap::lemma_heap_out`), so std's grow chain is clean.
#[inline(never)]
pub fn grow_ok(x: u8) -> Vec<u8> {
    let mut v = Vec::new();
    v.push(x);
    v.push(x ^ 1);
    v
}

/// The bytes behind a grown buffer stay secret: a branch on one after the `realloc` (a demo's source) is not clean.
#[inline(never)]
pub fn grow_bad(x: u8) -> u8 {
    let mut v = Vec::new();
    v.push(x);
    v.push(x ^ 1);
    let p = v.as_ptr();
    if unsafe { *p } == 0 { 1 } else { 2 }
}

/// A block reallocated through a pointer an excluded fn computed from the secret (a demo's source, never run): the
/// allocator's work depends on that address, so the call breaks the heap model's terms.
#[inline(never)]
pub fn realloc_secret(x: [u64; 2]) -> *mut u8 {
    let p = pick_at(&x) as *const u64 as *mut u8;
    unsafe { std::alloc::realloc(p, std::alloc::Layout::from_size_align_unchecked(8, 8), 16) }
}
