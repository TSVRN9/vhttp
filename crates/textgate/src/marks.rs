//! Lines no tracked file may hold: git's conflict markers (C21, docs/rca/2026-12-01-conflict-markers-committed.md).
use crate::bytes::*;
use vstd::prelude::*;

verus! {

pub open spec fn line_start(s: Seq<u8>, i: int) -> bool { i == 0 || s[i - 1] == 10u8 }

/// The line ends at `i`.
pub open spec fn eol(s: Seq<u8>, i: int) -> bool { i == s.len() || s[i] == 10u8 }

/// A line that starts at `i` and opens with `<<<<<<< `, `||||||| ` or `>>>>>>> `, or is `=======` alone (a trailing CR too).
pub open spec fn conflict_at(s: Seq<u8>, i: int) -> bool {
    line_start(s, i) && {
        ||| sub_at(s, i, b"<<<<<<< "@)
        ||| sub_at(s, i, b"||||||| "@)
        ||| sub_at(s, i, b">>>>>>> "@)
        ||| sub_at(s, i, b"======="@) && (eol(s, i + 7) || s[i + 7] == 13u8 && eol(s, i + 8))
    }
}

pub open spec fn file_marks(s: Seq<u8>) -> bool { exists|i: int| 0 <= i < s.len() && #[trigger] conflict_at(s, i) }

/// A line opens with `p`.
pub open spec fn line_opens(s: Seq<u8>, p: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] line_start(s, i) && sub_at(s, i, p)
}

fn x_mark_at(s: &[u8], i: usize) -> (r: bool)
    requires i < s@.len(),
    ensures r == conflict_at(s@, i as int),
{
    if i > 0 && s[i - 1] != 10 { return false; }
    x_at(s, i, b"<<<<<<< ") || x_at(s, i, b"||||||| ") || x_at(s, i, b">>>>>>> ")
        || x_at(s, i, b"=======") && (s.len() - i == 7 || s[i + 7] == 10
            || s[i + 7] == 13 && (s.len() - i == 8 || s[i + 8] == 10))
}

/// Where the first marker starts.
pub fn x_file_marks(s: &[u8]) -> (r: Option<usize>)
    ensures r is Some == file_marks(s@),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant i <= s@.len(), forall|j: int| 0 <= j < i ==> !#[trigger] conflict_at(s@, j),
        decreases s.len() - i,
    {
        if x_mark_at(s, i) { return Some(i); }
        i += 1;
    }
    None
}

pub fn x_line_opens(s: &[u8], p: &[u8]) -> (r: bool)
    ensures r == line_opens(s@, p@),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant i <= s@.len(), forall|j: int| 0 <= j < i ==> !(#[trigger] line_start(s@, j) && sub_at(s@, j, p@)),
        decreases s.len() - i,
    {
        if (i == 0 || s[i - 1] == 10) && x_at(s, i, p) {
            proof { assert(line_start(s@, i as int)); }
            return true;
        }
        i += 1;
    }
    false
}

} // verus!
