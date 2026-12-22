//! Shared octet-string specs (RFC 8017 §4).
use vstd::prelude::*;

verus! {

/// Every variable-length input is at most 2^60 bytes, so derived hash inputs stay below
/// FIPS 180-4's 2^64-bit limit.
pub const MAX_INPUT_LEN: u64 = 0x1000_0000_0000_0000;

/// RFC 8017 §4.2 OS2IP: big-endian octet string to nonnegative integer.
pub open spec fn os2ip(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        (os2ip(s.drop_last()) * 256 + s.last() as nat) as nat
    }
}

/// RFC 8017 §4.1 I2OSP: integer to big-endian octet string of length `len`.
/// Callers ensure `x < 256^len`; otherwise the low `len` octets are kept.
pub open spec fn i2osp(x: nat, len: nat) -> Seq<u8>
    decreases len,
{
    if len == 0 {
        Seq::empty()
    } else {
        i2osp(x / 256, (len - 1) as nat).push((x % 256) as u8)
    }
}

/// `i2osp` yields exactly `len` octets.
pub proof fn lemma_i2osp_len(x: nat, len: nat)
    ensures
        i2osp(x, len).len() == len,
    decreases len,
{
    if len > 0 {
        lemma_i2osp_len(x / 256, (len - 1) as nat);
    }
}

/// Bytewise XOR; the result has the length of `a`.
pub open spec fn xor_bytes(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    Seq::new(a.len(), |i: int| a[i] ^ b[i])
}

/// OS2IP of a concatenation: the prefix is shifted left by the suffix's length in octets.
pub proof fn lemma_os2ip_append(a: Seq<u8>, b: Seq<u8>)
    ensures
        os2ip(a + b) == os2ip(a) * vstd::arithmetic::power::pow(256, b.len()) + os2ip(b),
    decreases b.len(),
{
    reveal(vstd::arithmetic::power::pow);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        let b1 = b.drop_last();
        assert((a + b).drop_last() =~= a + b1);
        lemma_os2ip_append(a, b1);
        vstd::arithmetic::mul::lemma_mul_is_associative(
            os2ip(a) as int,
            vstd::arithmetic::power::pow(256, b1.len()),
            256,
        );
        vstd::arithmetic::mul::lemma_mul_is_commutative(
            256,
            vstd::arithmetic::power::pow(256, b1.len()),
        );
    }
}

/// I2OSP into la + lb octets splits into the high la octets and the low lb octets.
pub proof fn lemma_i2osp_append(x: nat, la: nat, lb: nat)
    ensures
        i2osp(x, la + lb) == i2osp((x as int / vstd::arithmetic::power::pow(256, lb)) as nat, la) + i2osp(
            (x as int % vstd::arithmetic::power::pow(256, lb)) as nat,
            lb,
        ),
    decreases lb,
{
    reveal(vstd::arithmetic::power::pow);
    if lb == 0 {
        assert(i2osp(x, la) + i2osp(0, 0) =~= i2osp(x, la));
    } else {
        let xi = x as int;
        let p1 = vstd::arithmetic::power::pow(256, (lb - 1) as nat);
        vstd::arithmetic::power::lemma_pow_positive(256, (lb - 1) as nat);
        let y = xi % (256 * p1);
        lemma_i2osp_append(x / 256, la, (lb - 1) as nat);
        vstd::arithmetic::div_mod::lemma_div_denominator(xi, 256, p1);
        vstd::arithmetic::div_mod::lemma_mod_breakdown(xi, 256, p1);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(xi / 256, p1);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(xi, 256 * p1);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            y,
            256,
            (xi / 256) % p1,
            xi % 256,
        );
        assert(la + lb - 1 == la + (lb - 1) as nat);
        assert(i2osp(x, la + lb) =~= i2osp((xi / (256 * p1)) as nat, la) + i2osp(y as nat, lb));
    }
}

/// OS2IP of s is below 256^|s|.
pub proof fn lemma_os2ip_bound(s: Seq<u8>)
    ensures
        os2ip(s) < vstd::arithmetic::power::pow(256, s.len()),
    decreases s.len(),
{
    reveal(vstd::arithmetic::power::pow);
    if s.len() > 0 {
        lemma_os2ip_bound(s.drop_last());
    }
}

/// OS2IP inverts I2OSP for x < 256^len.
pub proof fn lemma_os2ip_i2osp(x: nat, len: nat)
    requires
        x < vstd::arithmetic::power::pow(256, len),
    ensures
        os2ip(i2osp(x, len)) == x,
    decreases len,
{
    reveal(vstd::arithmetic::power::pow);
    if len > 0 {
        let s = i2osp(x, len);
        assert(s.drop_last() =~= i2osp(x / 256, (len - 1) as nat));
        lemma_os2ip_i2osp(x / 256, (len - 1) as nat);
    }
}

/// I2OSP inverts OS2IP at the string's own length.
pub(crate) proof fn lemma_i2osp_os2ip(s: Seq<u8>)
    ensures
        i2osp(os2ip(s), s.len()) == s,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(i2osp(0, 0) =~= s);
    } else {
        let d = s.drop_last();
        lemma_i2osp_os2ip(d);
        let x = os2ip(s);
        assert(x == os2ip(d) * 256 + s.last() as nat);
        assert(x / 256 == os2ip(d) && x % 256 == s.last() as nat) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                x as int,
                256,
                os2ip(d) as int,
                s.last() as int,
            );
        }
        assert(i2osp(x, s.len()) =~= s);
    }
}

/// A value below 256^k is held entirely in the string's low k octets.
pub(crate) proof fn lemma_os2ip_tail(s: Seq<u8>, k: nat)
    requires
        k <= s.len(),
        os2ip(s) < vstd::arithmetic::power::pow(256, k),
    ensures
        os2ip(s.subrange(s.len() - k, s.len() as int)) == os2ip(s),
{
    let a = s.subrange(0, s.len() - k);
    let b = s.subrange(s.len() - k, s.len() as int);
    let p = vstd::arithmetic::power::pow(256, k);
    assert(s =~= a + b);
    lemma_os2ip_append(a, b);
    vstd::arithmetic::mul::lemma_mul_basics(p);
    if os2ip(a) > 0 {
        vstd::arithmetic::power::lemma_pow_positive(256, k);
        vstd::arithmetic::mul::lemma_mul_inequality(1, os2ip(a) as int, p);
    }
}

/// `copy_at` on a `Vec`: the form for code ct-check's MIR model runs on a `Vec` (it has no `&mut Vec` to `&mut [u8]`
/// conversion), the GCM roots' outputs.
#[ct::secret(dst, src)] #[ct::public(at)]
pub fn copy_at_vec(dst: &mut Vec<u8>, at: usize, src: &[u8]) -> (w: Ghost<nat>)
    requires
        at + src@.len() <= old(dst)@.len() <= usize::MAX,
    ensures
        final(dst)@ == old(dst)@.take(at as int) + src@ + old(dst)@.skip(at + src@.len()),
        w@ == src@.len(),
{
    let ghost mut work: nat = 0;
    let mut j: usize = 0;
    while j < src.len()
        invariant
            j <= src@.len(),
            work == j,
            at + src@.len() <= old(dst)@.len() <= usize::MAX,
            dst@.len() == old(dst)@.len(),
            forall|x: int| 0 <= x < j ==> #[trigger] dst@[at + x] == src@[x],
            forall|x: int| 0 <= x < dst@.len() && !(at <= x < at + j) ==> #[trigger] dst@[x] == old(dst)@[x],
        decreases src@.len() - j,
    {
        dst.set(at + j, src[j]);
        j += 1;
        proof { work = work + 1; }
    }
    let ghost want = old(dst)@.take(at as int) + src@ + old(dst)@.skip(at + src@.len());
    assert forall|x: int| 0 <= x < dst@.len() implies #[trigger] dst@[x] == want[x] by {
        if at <= x < at + j {
            assert(dst@[at + (x - at)] == src@[x - at]);
        }
    }
    assert(dst@ =~= want);
    Ghost(work)
}

/// s[i], out of line: its bounds compare and its load share one index register. Inlined into a copy loop, LLVM
/// vectorises it or unrolls it with `i + 1` compared and a base advanced by 1, forms CT-ASM does not bound.
#[ct::secret(s)] #[ct::public(i)]
#[inline(never)]
pub fn byte_at(s: &[u8], i: usize) -> (b: u8)
    requires
        i < s@.len(),
    ensures
        b == s@[i as int],
{
    s[i]
}

/// s[i], or 0 past s's end, out of line for `byte_at`'s reason.
#[ct::secret(s)] #[ct::public(i)]
#[inline(never)]
pub fn byte_or0(s: &[u8], i: usize) -> (b: u8)
    ensures
        b == if i < s@.len() { s@[i as int] } else { 0u8 },
{
    if i < s.len() { s[i] } else { 0u8 }
}

/// `x`, which is at most `m`: the bound as a compare in the compiled code. Where a caller's checks are folded into one flag
/// (`setbe; and`) or the value is read again from the stack, CT-ASM keeps no range for it; the result here has one.
#[ct::public(x, m)]
#[inline(never)]
pub fn at_most(x: usize, m: usize) -> (r: usize)
    requires
        x <= m,
    ensures
        r == x,
{
    if x < m { x } else { m }
}

/// A length known to be at most 512, compared in the compiled code: an array's bounds check, whose other side is the
/// panic. CT-ASM then has the bound on the buffer's length itself, where a caller's checks folded into one flag leave none.
#[ct::public(n)]
#[inline(never)]
pub fn at_most_512(n: usize)
    requires
        n <= 512,
{
    let z = [0u8; 513];
    let _x = z[n];
}

/// `at_most_512` for 1024.
#[ct::public(n)]
#[inline(never)]
pub fn at_most_1024(n: usize)
    requires
        n <= 1024,
{
    let z = [0u8; 1025];
    let _x = z[n];
}

/// s[i] := b, out of line, as `byte_at` reads: the bounds compare and the store share one index register. Inlined into a
/// loop at an offset, LLVM compares the counter with the length less the offset, a relation CT-ASM does not carry.
#[ct::secret(s, b)] #[ct::public(i)]
#[inline(never)]
pub fn byte_put(s: &mut [u8], i: usize, b: u8)
    requires
        i < old(s)@.len(),
    ensures
        final(s)@ == old(s)@.update(i as int, b),
{
    s[i] = b;
}

/// dst[at..at + src.len()] := src, the rest unchanged: the in-place write into crypto's buffers, each made at its final
/// length (ruling 12: `vec![0u8; n]`, or a caller's buffer for an `_into` root), at a public offset.
#[ct::secret(dst, src)] #[ct::public(at)]
#[inline(never)]
pub fn copy_at(dst: &mut [u8], at: usize, src: &[u8]) -> (w: Ghost<nat>)
    requires
        at + src@.len() <= old(dst)@.len(),
    ensures
        final(dst)@ == old(dst)@.take(at as int) + src@ + old(dst)@.skip(at + src@.len()),
        w@ == src@.len(),
{
    // dst's length is a usize
    let _dl = dst.len();
    let end = at + src.len();
    let ghost mut work: nat = 0;
    let mut k: usize = at;
    while k < end
        invariant
            at <= k <= end,
            end == at + src@.len(),
            work == k - at,
            end <= old(dst)@.len() == _dl,
            dst@.len() == old(dst)@.len(),
            forall|x: int| 0 <= x < k - at ==> #[trigger] dst@[at + x] == src@[x],
            forall|x: int| 0 <= x < dst@.len() && !(at <= x < k) ==> #[trigger] dst@[x] == old(dst)@[x],
        decreases end - k,
    {
        // both out of line, each with its own bounds compare: CT-ASM needs no relation of k, dst's length and src's
        byte_put(dst, k, byte_at(src, k - at));
        k += 1;
        proof { work = work + 1; }
    }
    let ghost j = k - at;
    let ghost want = old(dst)@.take(at as int) + src@ + old(dst)@.skip(at + src@.len());
    assert forall|x: int| 0 <= x < dst@.len() implies #[trigger] dst@[x] == want[x] by {
        if at <= x < at + j {
            assert(dst@[at + (x - at)] == src@[x - at]);
        }
    }
    assert(dst@ =~= want);
    Ghost(work)
}

/// dst[at..at + n] := src[from..from + n], the rest unchanged: `copy_at` of a part of `src`, whose own length each read is
/// compared with (a slice's pointer and length would leave CT-ASM a relation of three variables to keep).
#[ct::secret(dst, src)] #[ct::public(at, from, n)]
#[inline(never)]
pub fn copy_part(at: usize, from: usize, n: usize, dst: &mut [u8], src: &[u8]) -> (w: Ghost<nat>)
    requires
        from + n <= src@.len(),
        at + n <= old(dst)@.len(),
    ensures
        final(dst)@ == old(dst)@.take(at as int) + src@.subrange(from as int, from + n) + old(dst)@.skip(at + n),
        w@ == n,
{
    // dst's length is a usize
    let _dl = dst.len();
    let _sl = src.len();
    let end = at + n;
    let ghost mut work: nat = 0;
    let mut k: usize = at;
    while k < end
        invariant
            at <= k <= end,
            end == at + n,
            from + n <= src@.len() == _sl,
            work == k - at,
            end <= old(dst)@.len() == _dl,
            dst@.len() == old(dst)@.len(),
            forall|x: int| 0 <= x < k - at ==> #[trigger] dst@[at + x] == src@[from + x],
            forall|x: int| 0 <= x < dst@.len() && !(at <= x < k) ==> #[trigger] dst@[x] == old(dst)@[x],
        decreases end - k,
    {
        byte_put(dst, k, byte_at(src, from + (k - at)));
        k += 1;
        proof { work = work + 1; }
    }
    let ghost j = k - at;
    let ghost want = old(dst)@.take(at as int) + src@.subrange(from as int, from + n) + old(dst)@.skip(at + n);
    assert forall|x: int| 0 <= x < dst@.len() implies #[trigger] dst@[x] == want[x] by {
        if at <= x < at + j {
            assert(dst@[at + (x - at)] == src@[from + (x - at)]);
        }
    }
    assert(dst@ =~= want);
    Ghost(work)
}

/// A left-to-right fill: when dst's first pos octets are pre, copying t's first k octets in at pos makes its first
/// pos + k octets those of pre + t (o2 is copy_at's result on o).
pub(crate) proof fn lemma_copy_at_prefix(o: Seq<u8>, o2: Seq<u8>, pre: Seq<u8>, t: Seq<u8>, pos: int, k: int)
    requires
        0 <= k <= t.len(),
        pre.len() == pos,
        pos + k <= o.len(),
        o.take(pos) == pre,
        o2 == o.take(pos) + t.subrange(0, k) + o.skip(pos + k),
    ensures
        o2.take(pos + k) == (pre + t).take(pos + k),
        k == t.len() ==> o2.take(pos + k) == pre + t,
{
    assert(o2.take(pos + k) =~= (pre + t).take(pos + k));
    assert((pre + t).take(pos + t.len()) =~= pre + t);
}

} // verus!
