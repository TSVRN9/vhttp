//! Which files are tracked: git's index file, version 2 (git's Documentation/gitformat-index.txt). Fails closed: another
//! version, an extended or unmerged entry, a symlink or submodule, a mandatory extension (a split or sparse index) and a
//! truncated file are all refused.
use crate::bytes::*;
use vstd::prelude::*;

verus! {

/// The big-endian u32 at `i`.
pub open spec fn be32(s: Seq<u8>, i: int) -> nat {
    (s[i] as nat) * 0x1000000 + (s[i + 1] as nat) * 0x10000 + (s[i + 2] as nat) * 0x100 + s[i + 3] as nat
}

/// The first NUL at or after `i`, or the end of the file.
pub open spec fn nul(s: Seq<u8>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && s[i] != 0 { nul(s, i + 1) } else { i }
}

/// The entry at `i`: 62 fixed bytes (mode at 24, object id at 40, flags at 60), the path, then NULs to a multiple of 8.
pub open spec fn idx_path(s: Seq<u8>, i: int) -> Seq<u8> { s.subrange(i + 62, nul(s, i + 62)) }

pub open spec fn idx_next(s: Seq<u8>, i: int) -> int { i + ((nul(s, i + 62) - i) / 8 + 1) * 8 }

/// Whole, a regular file (100644 or 100755), not extended, stage 0.
pub open spec fn idx_entry_ok(s: Seq<u8>, i: int) -> bool {
    &&& i + 62 < nul(s, i + 62) && idx_next(s, i) <= s.len()
    &&& sub_at(s, i + 24, seq![0u8, 0, 0x81, 0xa4]) || sub_at(s, i + 24, seq![0u8, 0, 0x81, 0xed])
    &&& s[i + 60] % 128 < 16
}

/// The object id of the empty file. An empty read of a file whose id is another is a failed read.
pub open spec fn empty_oid() -> Seq<u8> {
    seq![0xe6u8, 0x9d, 0xe2, 0x9b, 0xb2, 0xd1, 0xd6, 0x43, 0x4b, 0x8b, 0x29, 0xae, 0x77, 0x5a, 0xd8, 0xc2, 0xe4, 0x8c, 0x53, 0x91]
}

/// The extensions from `i`, all optional (a first byte `A`..`Z`), end at the 20-byte checksum.
pub open spec fn exts_ok(s: Seq<u8>, i: int) -> bool
    decreases s.len() - i,
{
    if i + 20 >= s.len() || i < 0 { i + 20 == s.len() }
    else { i + 28 <= s.len() && 65 <= s[i] <= 90 && i + 8 + be32(s, i + 4) <= s.len() && exts_ok(s, i + 8 + be32(s, i + 4)) }
}

/// The `n` entries from `i` are exactly `names[k..]`, in order, and each was read.
pub open spec fn idx_entries_ok(s: Seq<u8>, i: int, n: nat, names: Seq<Seq<u8>>, files: Seq<Seq<u8>>, k: int) -> bool
    decreases n,
{
    if n == 0 { k == names.len() && exts_ok(s, i) } else {
        &&& idx_entry_ok(s, i) && k < names.len() && names[k] == idx_path(s, i)
        &&& files[k].len() == 0 ==> sub_at(s, i + 40, empty_oid())
        &&& idx_entries_ok(s, idx_next(s, i), (n - 1) as nat, names, files, k + 1)
    }
}

/// `names[1..]` is the whole list the index `files[1]` holds, at least one file.
pub open spec fn index_lists(names: Seq<Seq<u8>>, files: Seq<Seq<u8>>) -> bool {
    let s = files[1];
    names.len() == files.len() && names.len() >= 2 && s.len() >= 12 && sub_at(s, 0, b"DIRC\0\0\0\x02"@) && be32(s, 8) > 0
        && idx_entries_ok(s, 12, be32(s, 8), names, files, 2)
}

pub open spec fn all_bytes(v: Seq<Vec<u8>>) -> Seq<Seq<u8>> { v.map_values(|x: Vec<u8>| x@) }

fn x_be32(s: &[u8], i: usize) -> (r: usize)
    requires i + 4 <= s@.len(),
    ensures r == be32(s@, i as int), r <= u32::MAX,
{
    (s[i] as u32 as usize) * 0x1000000 + (s[i + 1] as usize) * 0x10000 + (s[i + 2] as usize) * 0x100 + s[i + 3] as usize
}

fn x_nul(s: &[u8], i: usize) -> (r: usize)
    requires i <= s@.len(),
    ensures r == nul(s@, i as int), i <= r <= s@.len(),
{
    let mut j = i;
    while j < s.len() && s[j] != 0
        invariant i <= j <= s@.len(), nul(s@, j as int) == nul(s@, i as int),
        ensures i <= j <= s@.len(), nul(s@, i as int) == j,
        decreases s.len() - j,
    {
        j += 1;
    }
    j
}

/// The next entry's offset, if the entry at `i` is whole, its path is `name` and its file was read.
fn x_entry(s: &[u8], i: usize, name: &[u8], file: &[u8]) -> (r: Option<usize>)
    requires i <= s@.len(),
    ensures
        r is Some == (idx_entry_ok(s@, i as int) && name@ == idx_path(s@, i as int)
            && (file@.len() == 0 ==> sub_at(s@, i + 40, empty_oid()))),
        r matches Some(j) ==> j == idx_next(s@, i as int) && i < j <= s@.len(),
{
    if s.len() - i < 62 {
        proof { assert(nul(s@, i + 62) == i + 62); }
        return None;
    }
    let z = x_nul(s, i + 62);
    if z == i + 62 { return None; }
    let q = (z - i) / 8;
    if q >= (s.len() - i) / 8 { return None; }
    let w = (q + 1) * 8;
    let m1: [u8; 4] = [0, 0, 0x81, 0xa4];
    let m2: [u8; 4] = [0, 0, 0x81, 0xed];
    let e: [u8; 20] = [0xe6, 0x9d, 0xe2, 0x9b, 0xb2, 0xd1, 0xd6, 0x43, 0x4b, 0x8b, 0x29, 0xae, 0x77, 0x5a, 0xd8, 0xc2, 0xe4, 0x8c, 0x53, 0x91];
    proof {
        assert(m1@ =~= seq![0u8, 0, 0x81, 0xa4]);
        assert(m2@ =~= seq![0u8, 0, 0x81, 0xed]);
        assert(e@ =~= empty_oid());
    }
    if !(x_at(s, i + 24, m1.as_slice()) || x_at(s, i + 24, m2.as_slice())) || s[i + 60] % 128 >= 16 { return None; }
    if !x_sub_is(s, i + 62, z, name) || file.len() == 0 && !x_at(s, i + 40, e.as_slice()) { return None; }
    Some(i + w)
}

fn x_exts_ok(s: &[u8], i: usize) -> (r: bool)
    requires i <= s@.len(),
    ensures r == exts_ok(s@, i as int),
{
    let mut j = i;
    while s.len() - j > 20
        invariant j <= s@.len(), exts_ok(s@, j as int) == exts_ok(s@, i as int),
        decreases s.len() - j,
    {
        if s.len() - j < 28 || s[j] < 65 || s[j] > 90 { return false; }
        let n = x_be32(s, j + 4);
        if n > s.len() - j - 8 { return false; }
        j += 8 + n;
    }
    s.len() - j == 20
}

/// `index_lists`, with how many names matched before the first that did not (for the message).
pub fn x_listed(names: &Vec<Vec<u8>>, files: &Vec<Vec<u8>>) -> (r: (bool, usize))
    ensures r.0 == index_lists(all_bytes(names@), all_bytes(files@)),
{
    let ghost (ns, fs) = (all_bytes(names@), all_bytes(files@));
    if names.len() != files.len() || names.len() < 2 { return (false, 0); }
    let s = files[1].as_slice();
    proof { assert(s@ == fs[1]); }
    if s.len() < 12 || !x_at(s, 0, b"DIRC\0\0\0\x02") { return (false, 0); }
    let n0 = x_be32(s, 8);
    if n0 == 0 { return (false, 0); }
    let mut n = n0;
    let mut i: usize = 12;
    let mut k: usize = 2;
    while n > 0
        invariant
            i <= s@.len(), 2 <= k <= names@.len(), s@ == fs[1], n0 == be32(s@, 8), n0 > 0, s@.len() >= 12, sub_at(s@, 0, b"DIRC\0\0\0\x02"@), ns.len() == names@.len(), fs.len() == files@.len(), names@.len() == files@.len(), ns == all_bytes(names@), fs == all_bytes(files@),
            idx_entries_ok(s@, i as int, n as nat, ns, fs, k as int) == idx_entries_ok(s@, 12, n0 as nat, ns, fs, 2),
        decreases n,
    {
        if k == names.len() { return (false, k); }
        proof { assert(ns[k as int] == names@[k as int]@ && fs[k as int] == files@[k as int]@); }
        match x_entry(s, i, names[k].as_slice(), files[k].as_slice()) {
            Some(j) => { i = j; },
            None => { return (false, k); },
        }
        k += 1;
        n -= 1;
    }
    (k == names.len() && x_exts_ok(s, i), k)
}

} // verus!
