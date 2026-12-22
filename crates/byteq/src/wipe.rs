//! Verified wipes for secret buffers (RFC 8446 §6's "forget", carryover tr-43): each overwrites every element with zero.
//! They live here, upstream of crypto, tls and quictls, and are `#[inline(never)]`, because rustc 1.98.1's LLVM deletes
//! a call to a same-crate wipe as a dead store when the buffer is about to be dropped, even one marked `inline(never)`
//! (it infers that the callee only writes its argument); a caller in another crate sees a declaration without that
//! fact and keeps the call. The ensures is about the buffer's value. That no copy is left elsewhere (registers, spills,
//! moved-from slots) and that a later compiler keeps the call are not stated anywhere (TRUSTED.md, secret lifetime).
//! A fixed-size wipe is one array assignment and no loop, so it costs nothing in the per-iteration work measure; a
//! `Vec`'s is a loop and returns its work. The sizes a verified `Drop` calls are proved neither to unwind nor
//! to open an invariant: their zeros are written out, as vstd does not say so of `[0u8; N]`. It does not of `Vec`'s methods
//! either, so no `Drop` can wipe a `Vec`: its owner calls `wipe_prefix`. No fn here is generic: a generic one would be compiled into its caller's crate.
use vstd::prelude::*;

verus! {

/// `n` zero octets.
pub open spec fn zeroed(n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| 0u8)
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe12(a: &mut [u8; 12])
    ensures
        final(a)@ == zeroed(12),
    opens_invariants none
    no_unwind
{
    *a = [0u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert(a@ =~= zeroed(12));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe16(a: &mut [u8; 16])
    ensures
        final(a)@ == zeroed(16),
    opens_invariants none
    no_unwind
{
    *a = [0u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert(a@ =~= zeroed(16));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe32(a: &mut [u8; 32])
    ensures
        final(a)@ == zeroed(32),
    opens_invariants none
    no_unwind
{
    *a = [0u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert(a@ =~= zeroed(32));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe33(a: &mut [u8; 33])
    ensures
        final(a)@ == zeroed(33),
{
    *a = [0u8; 33];
    assert(a@ =~= zeroed(33));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe64(a: &mut [u8; 64])
    ensures
        final(a)@ == zeroed(64),
{
    *a = [0u8; 64];
    assert(a@ =~= zeroed(64));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe96(a: &mut [u8; 96])
    ensures
        final(a)@ == zeroed(96),
    opens_invariants none
    no_unwind
{
    *a = [
        0u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    assert(a@ =~= zeroed(96));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe97(a: &mut [u8; 97])
    ensures
        final(a)@ == zeroed(97),
{
    *a = [0u8; 97];
    assert(a@ =~= zeroed(97));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe128(a: &mut [u8; 128])
    ensures
        final(a)@ == zeroed(128),
{
    *a = [0u8; 128];
    assert(a@ =~= zeroed(128));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe129(a: &mut [u8; 129])
    ensures
        final(a)@ == zeroed(129),
    opens_invariants none
    no_unwind
{
    *a = [
        0u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0,
    ];
    assert(a@ =~= zeroed(129));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe176(a: &mut [u8; 176])
    ensures
        final(a)@ == zeroed(176),
{
    *a = [0u8; 176];
    assert(a@ =~= zeroed(176));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe512(a: &mut [u8; 512])
    ensures
        final(a)@ == zeroed(512),
{
    *a = [0u8; 512];
    assert(a@ =~= zeroed(512));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe256(a: &mut [u8; 256])
    ensures
        final(a)@ == zeroed(256),
{
    *a = [0u8; 256];
    assert(a@ =~= zeroed(256));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe579(a: &mut [u8; 579])
    ensures
        final(a)@ == zeroed(579),
{
    *a = [0u8; 579];
    assert(a@ =~= zeroed(579));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe4096(a: &mut [u8; 4096])
    ensures
        final(a)@ == zeroed(4096),
{
    *a = [0u8; 4096];
    assert(a@ =~= zeroed(4096));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe_u32x8(a: &mut [u32; 8])
    ensures
        final(a)@ == Seq::new(8, |i: int| 0u32),
{
    *a = [0u32; 8];
    assert(a@ =~= Seq::new(8, |i: int| 0u32));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe_u32x64(a: &mut [u32; 64])
    ensures
        final(a)@ == Seq::new(64, |i: int| 0u32),
{
    *a = [0u32; 64];
    assert(a@ =~= Seq::new(64, |i: int| 0u32));
}

#[inline(never)]
#[ct::secret(a)]
pub fn wipe_u64x4(a: &mut [u64; 4])
    ensures
        final(a)@ == Seq::new(4, |i: int| 0u64),
{
    *a = [0u64; 4];
    assert(a@ =~= Seq::new(4, |i: int| 0u64));
}

/// The first `n` octets of `v`, zeroed; one unit of work each.
#[inline(never)]
#[ct::secret(v)] #[ct::public(n)]
pub fn wipe_prefix(v: &mut Vec<u8>, n: usize) -> (w: Ghost<nat>)
    requires
        n <= old(v)@.len(),
    ensures
        final(v)@ == zeroed(n as nat) + old(v)@.skip(n as int),
        n == old(v)@.len() ==> final(v)@ == zeroed(n as nat),
        w@ == n,
{
    let mut i: usize = 0;
    let ghost mut work: nat = 0;
    while i < n
        invariant
            i <= n <= old(v)@.len(),
            work == i,
            v@.len() == old(v)@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] v@[j] == 0u8,
            forall|j: int| i <= j < v@.len() ==> #[trigger] v@[j] == old(v)@[j],
        decreases n - i,
    {
        v.set(i, 0);
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(v@ =~= zeroed(n as nat) + old(v)@.skip(n as int));
    assert(n == old(v)@.len() ==> v@ =~= zeroed(n as nat));
    Ghost(work)
}

/// `n` zero 16-bit words.
pub open spec fn zeroed16(n: nat) -> Seq<u16> {
    Seq::new(n, |i: int| 0u16)
}

/// `v`'s 16-bit words zeroed; one unit of work each.
#[inline(never)]
#[ct::secret(v)]
pub fn wipe_u16s(v: &mut Vec<u16>) -> (w: Ghost<nat>)
    ensures
        final(v)@ == zeroed16(old(v)@.len()),
        w@ == old(v)@.len(),
{
    let n = v.len();
    let mut i: usize = 0;
    let ghost mut work: nat = 0;
    while i < n
        invariant
            i <= n,
            n == v@.len(),
            work == i,
            v@.len() == old(v)@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] v@[j] == 0u16,
        decreases n - i,
    {
        v.set(i, 0);
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(v@ =~= zeroed16(n as nat));
    Ghost(work)
}

/// Moves a 32-octet secret out of its heap buffer: copied to an array, the buffer zeroed as it is read, so the wipe
/// adds no iteration to the copy.
#[inline(never)]
#[ct::secret(v)]
pub fn take32(v: &mut Vec<u8>) -> (r: ([u8; 32], Ghost<nat>))
    requires
        old(v)@.len() == 32,
    ensures
        r.0@ == old(v)@,
        final(v)@ == zeroed(32),
        r.1@ == 32,
{
    let mut r = [0u8; 32];
    let mut i: usize = 0;
    let ghost mut work: nat = 0;
    while i < 32
        invariant
            i <= 32,
            work == i,
            v@.len() == 32,
            old(v)@.len() == 32,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == old(v)@[j],
            forall|j: int| 0 <= j < i ==> #[trigger] v@[j] == 0u8,
            forall|j: int| i <= j < 32 ==> #[trigger] v@[j] == old(v)@[j],
        decreases 32 - i,
    {
        r[i] = v.as_slice()[i];
        v.set(i, 0);
        i += 1;
        proof {
            work = work + 1;
        }
    }
    assert(r@ =~= old(v)@);
    assert(v@ =~= zeroed(32));
    (r, Ghost(work))
}

} // verus!
