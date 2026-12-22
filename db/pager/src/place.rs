//! Blocks in the wrong place. The checksum of a page and of a log block covers the block's number (`db_disk::crc::stamp`), so a
//! write that the drive put elsewhere, or a read it answered with another block, is not taken for the page asked for. This
//! is certain, not likely: `misplaced` says what `open` makes of a file with such a block. A block that is in its place but
//! old is another matter (docs/db/open-questions.md, 4).
use crate::duo::*;
use crate::pager::*;
use crate::redo::*;
use crate::vol::*;
use db_disk::disk::*;
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::wal::*;
use vstd::prelude::*;

verus! {

/// Block `c` of the page file has a page that was written for block `b`.
pub open spec fn misplaced(f: Image, b: int, c: int) -> bool {
    &&& 0 <= b <= u32::MAX
    &&& 0 <= c <= u32::MAX
    &&& c < f.len()
    &&& b != c
    &&& page_of(b, f[c]) is Some
}

/// Recovery of a file in which block `c` is misplaced, and not in the log, finds nothing there. So what it finds is no
/// committed state, or one in which `c` is neither in use nor free, but was never handed out.
pub proof fn lemma_refused(img: Image, n: u64, rs: Records, b: int, c: int, m: Meta, fl: Seq<u64>)
    requires
        misplaced(file_of(n, img), b, c),
        top(rs, c) is None,
        formed(trim(redo(pages_of(file_of(n, img)), rs)), m, fl),
    ensures
        redo(pages_of(file_of(n, img)), rs)[c] is None,
        c >= m.hwm,
{
    let f = file_of(n, img);
    let s = redo(pages_of(f), rs);
    lemma_misplaced(b, c, f[c]);
    assert(s[c] is None);
    lemma_formed_whole(trim(s), m, fl);
    if c < m.hwm {
        assert(trim(s)[c] is Some);
    }
}

} // verus!
