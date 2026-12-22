//! Checksummed pages: `PageStore` on any `PageStore`, whose last pages hold a CRC-32C of each of the others. The page
//! stays a whole block, and a page and its checksum are in different blocks but in one atomic batch, so a write the disk
//! lost or put elsewhere is noticed as well as a damaged one. The premise says none of these happen: the theorems do not
//! need this layer. `lemma_noticed` says what it does notice if they do.
use crate::crc::*;
#[allow(unused_imports)]
use dbspec::disk::*;
#[allow(unused_imports)]
use dbspec::lift::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

/// Checksums in a page.
pub const PER: usize = 1024;

/// Pages of checksums among `m`.
pub open spec fn sum_pages(m: int) -> int {
    (m + PER) / 1025
}

/// The pages the layer offers of the `q` below.
pub open spec fn body_of(q: Seq<Page>) -> Seq<Page> {
    q.take(q.len() - sum_pages(q.len() as int))
}

pub open spec fn body_fn() -> spec_fn(Seq<Page>) -> Option<Seq<Page>> {
    |q: Seq<Page>| Some(body_of(q))
}

/// The checksum on record for page `i`.
pub open spec fn sum_of(q: Seq<Page>, i: int) -> u32 {
    un32(q[body_of(q).len() + i / 1024], 4 * (i % 1024))
}

pub open spec fn zeros() -> Page {
    Seq::new(BLOCK as nat, |i: int| 0u8)
}

/// The checksum recorded for a page: relative to that of a page of zeros, so that a new file, all zeros, is sound.
pub open spec fn check_of(x: Page) -> u32 {
    crc32c(x) ^ crc32c(zeros())
}

/// Every page has its checksum on record.
pub open spec fn sound(q: Seq<Page>) -> bool {
    forall|i: int| 0 <= i < body_of(q).len() ==> #[trigger] sum_of(q, i) == check_of(q[i])
}

pub proof fn lemma_zeros_sound(q: Seq<Page>)
    requires
        forall|i: int| 0 <= i < q.len() ==> #[trigger] q[i] == zeros(),
    ensures
        sound(q),
{
    let z = crc32c(zeros());
    assert(z ^ z == 0) by (bit_vector);
    assert(0u32 | 0u32 << 8 | 0u32 << 16 | 0u32 << 24 == 0) by (bit_vector);
    assert forall|i: int| 0 <= i < body_of(q).len() implies #[trigger] sum_of(q, i) == check_of(q[i]) by {
        assert(q[body_of(q).len() + i / 1024] == zeros());
    }
}

/// Damage within 4 consecutive bytes changes the checksum.
pub proof fn lemma_noticed(x: Page, y: Page, k: int)
    requires
        x.len() == y.len(),
        0 <= k,
        forall|i: int| 0 <= i < x.len() && !(k <= i < k + 4) ==> #[trigger] y[i] == x[i],
        check_of(y) == check_of(x),
    ensures
        y == x,
{
    let (cx, cy, z) = (crc32c(x), crc32c(y), crc32c(zeros()));
    assert(cx == cy) by (bit_vector)
        requires
            cx ^ z == cy ^ z,
    ;
    lemma_seal_is_sealed(x);
    lemma_seal_is_sealed(y);
    let (a, b) = (seal(x), seal(y));
    if k + 4 <= x.len() {
        lemma_burst(a, b, k);
    } else {
        lemma_burst(a, b, if x.len() < 4 { 0 } else { x.len() - 4 });
    }
    assert(a.take(x.len() as int) =~= b.take(x.len() as int));
}

pub struct Sums<P: PageStore> {
    inner: P,
    crc: Crc,
    /// CRC-32C of a page of zeros.
    zero: u32,
    /// The checksums on record, a cache of the last pages of `inner`.
    sums: Vec<u32>,
}

fn copy_page(x: &Vec<u8>) -> (r: Vec<u8>)
    ensures
        r@ == x@,
{
    let mut r: Vec<u8> = Vec::with_capacity(x.len());
    r.extend_from_slice(x.as_slice());
    assert(r@ =~= x@);
    r
}

/// The checksums of pages `1024 * g ..`, as a page.
spec fn sum_page(sums: Seq<u32>, g: int, x: Page) -> bool {
    &&& x.len() == BLOCK
    &&& forall|k: int| 0 <= k < 1024 && 1024 * g + k < sums.len() ==> #[trigger] un32(x, 4 * k) == sums[1024 * g + k]
}

fn make_sum_page(sums: &Vec<u32>, g: usize) -> (r: Vec<u8>)
    requires
        1024 * g < sums@.len(),
    ensures
        sum_page(sums@, g as int, r@),
{
    let mut x: Vec<u8> = Vec::with_capacity(BLOCK);
    let mut k: usize = 0;
    while k < 1024
        invariant
            k <= 1024,
            1024 * g < sums@.len(),
            x@.len() == 4 * k,
            forall|j: int| 0 <= j < k && 1024 * g + j < sums@.len() ==> #[trigger] un32(x@, 4 * j) == sums@[1024 * g + j],
        decreases 1024 - k,
    {
        let ghost x0 = x@;
        let v = if k < sums.len() - 1024 * g { sums[1024 * g + k] } else { 0 };
        push_le32(&mut x, v);
        proof {
            assert(x@.subrange(4 * k, 4 * k + 4) =~= le32(v));
            lemma_un32(x@, 4 * k, v);
            assert forall|j: int| 0 <= j < k implies #[trigger] un32(x@, 4 * j) == un32(x0, 4 * j) by {}
        }
        k += 1;
    }
    x
}

impl<P: PageStore> Sums<P> {
    /// The pages below.
    pub closed spec fn below(&self) -> Seq<Page> {
        self.inner.pages()
    }

    /// Every page read back passes its checksum.
    pub open spec fn sound(&self) -> bool {
        sound(self.below())
    }

    /// Opens the pages with the checksums on record.
    pub fn open(inner: P) -> (r: Result<Sums<P>, DbError>)
        requires
            inner.wf(),
            !inner.dead(),
        ensures
            r matches Ok(s) ==> {
                &&& s.wf()
                &&& !s.dead()
                &&& s.below() == inner.pages()
                &&& s.hist() == lift(inner.hist(), body_fn())
                &&& s.batch_max() == inner.batch_max() / 2
            },
    {
        let m = inner.page_count();
        proof {
            inner.lemma_wf();
        }
        let ghost q = inner.pages();
        let n = m - (m / 1025 + (if m % 1025 == 0 { 0 } else { 1 }));
        assert(n == body_of(q).len());
        let mut sums: Vec<u32> = Vec::new();
        let mut i: u64 = 0;
        while i < n
            invariant
                inner.wf(),
                !inner.dead(),
                q == inner.pages(),
                m == q.len(),
                n == body_of(q).len(),
                forall|k: int| 0 <= k < q.len() ==> (#[trigger] q[k]).len() == BLOCK,
                i <= n,
                i % 1024 == 0 || i == n,
                sums@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] sums@[k] == sum_of(q, k),
            decreases n - i,
        {
            let g = i / 1024;
            let x = inner.read(n + g)?;
            let c = if n - i < 1024 { n - i } else { 1024 };
            let mut k: u64 = 0;
            while k < c
                invariant
                    n == body_of(q).len(),
                    x@ == q[n + g],
                    x@.len() == BLOCK,
                    i % 1024 == 0,
                    g == i / 1024,
                    c <= 1024,
                    k <= c,
                    i + c <= n,
                    sums@.len() == i + k,
                    forall|j: int| 0 <= j < i + k ==> #[trigger] sums@[j] == sum_of(q, j),
                decreases c - k,
            {
                let v = read_le32(x.as_slice(), 4 * k as usize);
                assert((i + k) / 1024 == g && (i + k) % 1024 == k);
                sums.push(v);
                k += 1;
            }
            i += c;
        }
        let crc = Crc::new();
        let z = vec![0u8; BLOCK];
        let zero = crc.crc32c(z.as_slice(), BLOCK);
        assert(z@.take(BLOCK as int) =~= zeros());
        Ok(Sums { inner, crc, zero, sums })
    }

    /// `read`, and what a refusal means: on a sound store, only that the disk failed or broke its contract.
    pub fn read_checked(&self, i: u64) -> (r: Result<Vec<u8>, DbError>)
        requires
            self.wf(),
            !self.dead(),
            i < self.pages().len(),
        ensures
            r matches Ok(b) ==> b@ == self.pages()[i as int] && check_of(b@) == sum_of(self.below(), i as int),
            r matches Err(DbError::Corrupt) ==> !self.sound(),
    {
        proof {
            self.inner.lemma_wf();
        }
        let x = match self.inner.read(i) {
            Ok(x) => x,
            // the store below has no checksums: whatever it reports is a failure to read
            Err(_) => return Err(DbError::Io),
        };
        let _n = self.sums.len();
        assert(i < _n);
        assert(x@.take(x@.len() as int) =~= x@);
        assert(self.sums@[i as int] == sum_of(self.below(), i as int));
        assert(self.pages()[i as int] == self.below()[i as int]);
        if self.crc.crc32c(x.as_slice(), x.len()) ^ self.zero != self.sums[i as usize] {
            return Err(DbError::Corrupt);
        }
        Ok(x)
    }

    /// `ws` and the pages of checksums it changes, as one batch for the store below; `sums` is updated to match.
    fn batch_of(crc: &Crc, zero: u32, sums: &mut Vec<u32>, ws: &Vec<(u64, Vec<u8>)>, Ghost(q): Ghost<Seq<Page>>) -> (r: Vec<
        (u64, Vec<u8>),
    >)
        requires
            crc.inv(),
            zero == crc32c(zeros()),
            old(sums)@.len() == body_of(q).len(),
            cached(old(sums)@, q),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < body_of(q).len() && ws@[j].1@.len() == BLOCK,
            q.len() <= u64::MAX,
        ensures
            r@.len() <= 2 * ws@.len(),
            forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j]).0 < q.len() && r@[j].1@.len() == BLOCK,
            put_pages(q, r@).len() == q.len(),
            body_of(put_pages(q, r@)) == put_pages(body_of(q), ws@),
            final(sums)@.len() == old(sums)@.len(),
            cached(final(sums)@, put_pages(q, r@)),
            sound(q) ==> sound(put_pages(q, r@)),
    {
        let ghost b = body_of(q);
        let ghost n = b.len() as int;
        let ghost sums0 = sums@;
        let base = sums.len() as u64;
        let mut out: Vec<(u64, Vec<u8>)> = Vec::new();
        let mut groups: Vec<usize> = Vec::new();
        let ghost mut cur = q;
        let mut j: usize = 0;
        assert(ws@.take(0) =~= Seq::empty());
        while j < ws.len()
            invariant
                crc.inv(),
                zero == crc32c(zeros()),
                b == body_of(q),
                n == b.len(),
                base == n,
                cached(sums0, q),
                sums0.len() == n,
                sums@.len() == n,
                forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < n && ws@[j].1@.len() == BLOCK,
                j <= ws@.len(),
                out@.len() == j,
                groups@.len() <= j,
                forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).0 < q.len() && out@[k].1@.len() == BLOCK,
                cur == put_pages(q, out@),
                cur.len() == q.len(),
                body_of(cur) == put_pages(b, ws@.take(j as int)),
                forall|i: int| n <= i < q.len() ==> #[trigger] cur[i] == q[i],
                forall|k: int| 0 <= k < groups@.len() ==> 1024 * (#[trigger] groups@[k]) < n,
                forall|i: int| 0 <= i < n && !groups@.contains((i / 1024) as usize) ==> #[trigger] sums@[i] == sums0[i] && cur[i] == q[i],
                sound(q) ==> forall|i: int| 0 <= i < n ==> #[trigger] sums@[i] == check_of(cur[i]),
            decreases ws@.len() - j,
        {
            let w = &ws[j];
            let i = w.0 as usize;
            let ghost cur0 = cur;
            let ghost groups0 = groups@;
            assert(w.1@.take(w.1@.len() as int) =~= w.1@);
            let c = crc.crc32c(w.1.as_slice(), w.1.len()) ^ zero;
            sums.set(i, c);
            let g = i / 1024;
            add_group(&mut groups, g);
            let x = copy_page(&w.1);
            let ghost out0 = out@;
            out.push((w.0, x));
            proof {
                cur = cur.update(i as int, w.1@);
                assert(out@.drop_last() =~= out0);
                assert(ws@.take(j + 1).drop_last() =~= ws@.take(j as int));
                assert(body_of(cur) =~= body_of(cur0).update(i as int, w.1@));
                assert forall|e: int| 0 <= e < n && !groups@.contains((e / 1024) as usize) implies #[trigger] sums@[e]
                    == sums0[e] && cur[e] == q[e] by {
                    assert(e != i);
                    assert(!groups0.contains((e / 1024) as usize));
                }
            }
            j += 1;
        }
        assert(ws@.take(j as int) =~= ws@);
        let ghost body = body_of(cur);
        let mut t: usize = 0;
        while t < groups.len()
            invariant
                n == b.len(),
                b == body_of(q),
                base == n,
                n <= q.len() <= u64::MAX,
                n <= usize::MAX,
                sums0.len() == n,
                sums@.len() == n,
                cached(sums0, q),
                t <= groups@.len() <= ws@.len(),
                out@.len() == ws@.len() + t,
                forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).0 < q.len() && out@[k].1@.len() == BLOCK,
                cur == put_pages(q, out@),
                cur.len() == q.len(),
                body_of(cur) == body,
                forall|k: int| 0 <= k < groups@.len() ==> 1024 * (#[trigger] groups@[k]) < n,
                forall|i: int| 0 <= i < n && !groups@.contains((i / 1024) as usize) ==> #[trigger] sums@[i] == sums0[i],
                forall|k: int| 0 <= k < t ==> sum_page(sums@, (#[trigger] groups@[k]) as int, cur[n + groups@[k]]),
                forall|g: int| n <= n + g < q.len() && !groups@.contains(g as usize) ==> #[trigger] cur[n + g] == q[n + g],
            decreases groups@.len() - t,
        {
            let g = groups[t];
            let x = make_sum_page(sums, g);
            let ghost cur0 = cur;
            let ghost out0 = out@;
            let ghost xv = x@;
            assert(n + g < q.len());
            out.push((base + g as u64, x));
            proof {
                cur = cur.update(n + g, xv);
                assert(out@.drop_last() =~= out0);
                assert(body_of(cur) =~= body_of(cur0));
                assert forall|k: int| 0 <= k < t + 1 implies sum_page(sums@, (#[trigger] groups@[k]) as int, cur[n + groups@[k]]) by {
                    if groups@[k] != g {
                        assert(k < t);
                    }
                }
                assert forall|e: int| n <= n + e < q.len() && !groups@.contains(e as usize) implies #[trigger] cur[n + e] == q[n + e] by {
                    assert(groups@[t as int] == g);
                    assert(q.len() - n == sum_pages(q.len() as int));
                    assert(e <= n);
                    assert(n <= usize::MAX);
                }
            }
            t += 1;
        }
        proof {
            assert forall|i: int| 0 <= i < n implies #[trigger] sums@[i] == sum_of(cur, i) by {
                let g = i / 1024;
                if groups@.contains(g as usize) {
                    let k = choose|k: int| 0 <= k < groups@.len() && groups@[k] == g as usize;
                    assert(sum_page(sums@, groups@[k] as int, cur[n + groups@[k]]));
                    assert(un32(cur[n + g], 4 * (i % 1024)) == sums@[1024 * g + i % 1024]);
                } else {
                    assert(sums@[i] == sums0[i]);
                    assert(cur[n + g] == q[n + g]);
                    assert(sums0[i] == sum_of(q, i));
                }
            }
            if sound(q) {
                assert forall|i: int| 0 <= i < body_of(cur).len() implies #[trigger] sum_of(cur, i) == check_of(cur[i]) by {
                    assert(cur[i] == body_of(cur)[i]);
                    assert(sums@[i] == sum_of(cur, i));
                }
            }
        }
        out
    }
}

/// `sums` are the checksums on record.
spec fn cached(sums: Seq<u32>, q: Seq<Page>) -> bool {
    forall|i: int| 0 <= i < body_of(q).len() ==> #[trigger] sums[i] == sum_of(q, i)
}

/// Adds `g` unless it is there.
fn add_group(groups: &mut Vec<usize>, g: usize)
    ensures
        final(groups)@.contains(g),
        final(groups)@.len() <= old(groups)@.len() + 1,
        forall|e: usize| #[trigger] old(groups)@.contains(e) ==> final(groups)@.contains(e),
        forall|k: int| 0 <= k < final(groups)@.len() ==> #[trigger] final(groups)@[k] == g || old(groups)@.contains(final(groups)@[k]),
{
    let ghost g0 = groups@;
    let mut k: usize = 0;
    while k < groups.len()
        invariant
            k <= groups@.len(),
            groups@ == g0,
        decreases groups@.len() - k,
    {
        if groups[k] == g {
            assert(g0[k as int] == g);
            return;
        }
        k += 1;
    }
    groups.push(g);
    proof {
        assert(groups@[g0.len() as int] == g);
        assert forall|e: usize| #[trigger] g0.contains(e) implies groups@.contains(e) by {
            let k = choose|k: int| 0 <= k < g0.len() && g0[k] == e;
            assert(groups@[k] == e);
        }
    }
}

impl<P: PageStore> PageStore for Sums<P> {
    closed spec fn wf(&self) -> bool {
        &&& self.inner.wf()
        &&& self.crc.inv()
        &&& self.zero == crc32c(zeros())
        &&& self.sums@.len() == body_of(self.below()).len()
        &&& !self.dead() ==> cached(self.sums@, self.below())
    }

    open spec fn pages(&self) -> Seq<Page> {
        body_of(self.below())
    }

    closed spec fn hist(&self) -> History<Seq<Page>> {
        lift(self.inner.hist(), body_fn())
    }

    closed spec fn dead(&self) -> bool {
        self.inner.dead()
    }

    proof fn lemma_wf(&self) {
        self.inner.lemma_wf();
        lemma_lift_durable(self.inner.hist(), body_fn(), self.below(), self.pages());
    }

    fn page_count(&self) -> (n: u64) {
        let _m = self.inner.page_count();
        self.sums.len() as u64
    }

    fn read(&self, i: u64) -> (r: Result<Vec<u8>, DbError>) {
        self.read_checked(i)
    }

    closed spec fn batch_max(&self) -> nat {
        self.inner.batch_max() / 2
    }

    fn commit(&mut self, ws: &Vec<(u64, Vec<u8>)>) -> (r: Result<(), DbError>)
        ensures
            r is Ok && old(self).sound() ==> final(self).sound(),
    {
        let ghost q = self.below();
        let _m = self.inner.page_count();
        proof {
            self.inner.lemma_wf();
        }
        let ghost h0 = self.inner.hist();
        let out = Self::batch_of(&self.crc, self.zero, &mut self.sums, ws, Ghost(q));
        let r = self.inner.commit(&out);
        proof {
            lemma_lift_atomic(
                h0,
                self.inner.hist(),
                body_fn(),
                q,
                put_pages(q, out@),
                body_of(q),
                put_pages(body_of(q), ws@),
            );
        }
        r
    }
}

} // verus!
