//! The heap model (P-MIR, part of `ctmir::sem`'s std model table; CT-PROVE5): what the allocator shims and the byte
//! intrinsics that have no MIR body do, for the secret-reach check (`taint_org::vouched`, `taint_heap`). It is not part
//! of `mir_run`: the shims are outside `sem`'s subset, and `ctcore::sem`'s values and frames stay heap-free.
//!
//! - A heap is a sequence of blocks; a block's index is its allocation's identity, the provenance of every pointer into
//!   it (`HPtr::prov`). A block keeps its address, size, alignment, whether it is live, and its bytes (`None`: not
//!   initialised). Blocks are never removed: a freed block stays, dead, so an identity is never reused.
//! - Allocation (`__rust_alloc`, `__rust_alloc_zeroed`) appends a fresh block at the address the allocator chooses, or
//!   fails (null) and changes nothing. The allocator is a parameter (`APol`) that sees only the heap's shape (each
//!   block's address, size, alignment and liveness) and the request; `apol_ok` is P-OS 3.3, the allocator's contract:
//!   an address it returns is non-null, aligned, in the address space and disjoint from every live block.
//! - `__rust_realloc` frees the old block and copies its bytes into a fresh block (a new identity even when the address
//!   is the old one), or fails and changes nothing; `__rust_dealloc` frees. Each requires a live block of exactly the
//!   layout given (else UB, `None`).
//! - `write_bytes` writes a byte value `count` times the element size into the block its pointer points into;
//!   `size_of_val` and `align_of_val` read the pointer's metadata and the type's layout; `handle_error` diverges.
//!
//! Proved: the model hands out no pointer but a fresh block's or null and writes only into its arguments' blocks and the
//! fresh one, bytes taken from them or from its scalar arguments (`lemma_heap_fresh`); what it returns as an address,
//! whether it succeeds and the shape after depend only on the shape before and the arguments `hshape` names
//! (`lemma_heap_shape`, and for equal arguments the same result, whatever the blocks' bytes: `lemma_heap_out`); and live blocks stay disjoint (`lemma_heap_ok`).
use vstd::prelude::*;

verus! {

pub spec const HUSZ: nat = 0xffff_ffff_ffff_ffff;

pub struct Block { pub addr: nat, pub size: nat, pub align: nat, pub live: bool, pub bytes: Seq<Option<u8>> }

/// A pointer: the allocation it may access (`None`: none, e.g. null or dangling) and its address.
pub struct HPtr { pub prov: Option<nat>, pub addr: nat }

/// An argument: an integer, or a pointer with its metadata (a slice's element count; 1 for a sized pointee).
pub enum HArg { Int(nat), Ptr(HPtr, nat) }

pub enum HOut { Ptr(HPtr), Int(nat), Unit, Diverge }

pub struct BShape { pub addr: nat, pub size: nat, pub align: nat, pub live: bool }

pub open spec fn bshape(b: Block) -> BShape { BShape { addr: b.addr, size: b.size, align: b.align, live: b.live } }

/// What the allocator sees of the heap.
pub open spec fn shape(h: Seq<Block>) -> Seq<BShape> { Seq::new(h.len(), |k: int| bshape(h[k])) }

/// The allocator's choice for a request (size, alignment) given the heap's shape: an address, or failure.
pub type APol = spec_fn(Seq<BShape>, nat, nat) -> Option<nat>;

/// Two ranges `[a, a + n)` and `[c, c + w)` do not overlap.
pub open spec fn apart(a: nat, n: nat, c: nat, w: nat) -> bool { a + n <= c || c + w <= a }

/// P-OS 3.3, the allocator's contract: a returned address is non-null, aligned, in the address space, and disjoint from
/// every live block.
pub open spec fn apol_ok(ap: APol) -> bool {
    forall|s: Seq<BShape>, n: nat, al: nat| #[trigger] ap(s, n, al) matches Some(a) ==> {
        &&& a > 0 && al > 0 && a % al == 0 && a + n <= HUSZ
        &&& forall|q: int| 0 <= q < s.len() && s[q].live ==> apart(a, n, s[q].addr, s[q].size)
    }
}

/// Live blocks are disjoint.
pub open spec fn heap_ok(h: Seq<Block>) -> bool {
    forall|p: int, q: int| 0 <= p < h.len() && 0 <= q < h.len() && p != q && h[p].live && h[q].live
        ==> apart(h[p].addr, h[p].size, h[q].addr, h[q].size)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HeapFn { Alloc, AllocZeroed, Realloc, Dealloc, WriteBytes, SizeOfVal, AlignOfVal, HandleError }

/// The table: a fn with no body, by its path (`rel::fn_path`, generic arguments stripped).
pub open spec fn heap_fn(key: Seq<u8>) -> Option<HeapFn> {
    if key == b"alloc::alloc::__rust_alloc"@ { Some(HeapFn::Alloc) }
    else if key == b"alloc::alloc::__rust_alloc_zeroed"@ { Some(HeapFn::AllocZeroed) }
    else if key == b"alloc::alloc::__rust_realloc"@ { Some(HeapFn::Realloc) }
    else if key == b"alloc::alloc::__rust_dealloc"@ { Some(HeapFn::Dealloc) }
    else if key == b"std::intrinsics::write_bytes"@ { Some(HeapFn::WriteBytes) }
    else if key == b"std::intrinsics::size_of_val"@ { Some(HeapFn::SizeOfVal) }
    else if key == b"std::intrinsics::align_of_val"@ { Some(HeapFn::AlignOfVal) }
    else if key == b"alloc::raw_vec::handle_error"@ { Some(HeapFn::HandleError) }
    else { None }
}

pub open spec fn harity(f: HeapFn) -> nat {
    match f {
        HeapFn::Alloc | HeapFn::AllocZeroed => 2,
        HeapFn::Realloc => 4,
        HeapFn::Dealloc | HeapFn::WriteBytes => 3,
        HeapFn::SizeOfVal | HeapFn::AlignOfVal | HeapFn::HandleError => 1,
    }
}

/// The arguments the work depends on (which memory it touches, how long it runs, what address it returns): the
/// layouts and the pointers of the allocator's calls, `write_bytes`' destination and count, `handle_error`'s error.
/// Not `write_bytes`' byte value, and nothing of `size_of_val`'s and `align_of_val`'s (a multiplication, a read).
pub open spec fn hshape(f: HeapFn, k: nat) -> bool {
    match f {
        HeapFn::Alloc | HeapFn::AllocZeroed => k < 2,
        HeapFn::Realloc => k < 4,
        HeapFn::Dealloc => k < 3,
        HeapFn::WriteBytes => k == 0 || k == 2,
        HeapFn::SizeOfVal | HeapFn::AlignOfVal => false,
        HeapFn::HandleError => k == 0,
    }
}

/// Block `q` is live, starts at `p`'s address with exactly the layout `(n, al)`, and `p` may access it.
pub open spec fn owns(h: Seq<Block>, p: HPtr, n: nat, al: nat) -> bool {
    p.prov matches Some(q) && q < h.len() && h[q as int].live && h[q as int].addr == p.addr && h[q as int].size == n && h[q as int].align == al
}

pub open spec fn freed(b: Block) -> Block { Block { live: false, ..b } }

pub open spec fn fresh_block(a: nat, n: nat, al: nat, bytes: Seq<Option<u8>>) -> Block { Block { addr: a, size: n, align: al, live: true, bytes } }

/// Allocation of `n` bytes at alignment `al`, the bytes `init`.
pub open spec fn h_alloc(ap: APol, h: Seq<Block>, n: nat, al: nat, init: Option<u8>) -> Option<(HOut, Seq<Block>)> {
    if n == 0 { None } else {
        match ap(shape(h), n, al) {
            None => Some((HOut::Ptr(HPtr { prov: None, addr: 0 }), h)),
            Some(a) => Some((HOut::Ptr(HPtr { prov: Some(h.len()), addr: a }), h.push(fresh_block(a, n, al, Seq::new(n, |k: int| init))))),
        }
    }
}

/// The realloc'd block's bytes: the old block's, then uninitialised.
pub open spec fn grown(old: Seq<Option<u8>>, n: nat) -> Seq<Option<u8>> { Seq::new(n, |k: int| if k < old.len() { old[k] } else { None }) }

pub open spec fn h_realloc(ap: APol, h: Seq<Block>, p: HPtr, n0: nat, al: nat, n: nat) -> Option<(HOut, Seq<Block>)> {
    if !owns(h, p, n0, al) || n == 0 { None } else {
        let q = p.prov->Some_0;
        let h1 = h.update(q as int, freed(h[q as int]));
        match ap(shape(h1), n, al) {
            None => Some((HOut::Ptr(HPtr { prov: None, addr: 0 }), h)),
            Some(a) => Some((HOut::Ptr(HPtr { prov: Some(h.len()), addr: a }), h1.push(fresh_block(a, n, al, grown(h[q as int].bytes, n))))),
        }
    }
}

/// Block `b`'s bytes after `n` bytes of value `v` are written from offset `o` on.
pub open spec fn wrote(b: Block, o: nat, v: u8, n: nat) -> Seq<Option<u8>> {
    Seq::new(b.size, |k: int| if o <= k < o + n { Some(v) } else if k < b.bytes.len() { b.bytes[k] } else { None })
}

/// `write_bytes`: `n` bytes of value `v` from `p` on, inside one block (zero bytes: anywhere non-null).
pub open spec fn h_write(h: Seq<Block>, p: HPtr, v: u8, n: nat) -> Option<(HOut, Seq<Block>)> {
    if n == 0 { if p.addr == 0 { None } else { Some((HOut::Unit, h)) } } else {
        match p.prov {
            Some(q) => if q < h.len() && h[q as int].live && h[q as int].addr <= p.addr && p.addr + n <= h[q as int].addr + h[q as int].size {
                let b = h[q as int];
                Some((HOut::Unit, h.update(q as int, Block { bytes: wrote(b, (p.addr - b.addr) as nat, v, n), ..b })))
            } else { None },
            None => None,
        }
    }
}

/// One call of `f` on `args`; `lay` is the element type's (size, alignment) from the instance's generic argument.
/// `None`: UB (wrong arguments, or a layout or pointer the allocator's contract forbids).
pub open spec fn heap_step(ap: APol, h: Seq<Block>, f: HeapFn, args: Seq<HArg>, lay: (nat, nat)) -> Option<(HOut, Seq<Block>)> {
    if args.len() != harity(f) { None } else {
        match f {
            HeapFn::Alloc => match (args[0], args[1]) { (HArg::Int(n), HArg::Int(al)) => h_alloc(ap, h, n, al, None), _ => None },
            HeapFn::AllocZeroed => match (args[0], args[1]) { (HArg::Int(n), HArg::Int(al)) => h_alloc(ap, h, n, al, Some(0u8)), _ => None },
            HeapFn::Realloc => match (args[0], args[1], args[2], args[3]) {
                (HArg::Ptr(p, _), HArg::Int(n0), HArg::Int(al), HArg::Int(n)) => h_realloc(ap, h, p, n0, al, n),
                _ => None,
            },
            HeapFn::Dealloc => match (args[0], args[1], args[2]) {
                (HArg::Ptr(p, _), HArg::Int(n), HArg::Int(al)) =>
                    if owns(h, p, n, al) { Some((HOut::Unit, h.update(p.prov->Some_0 as int, freed(h[p.prov->Some_0 as int])))) } else { None },
                _ => None,
            },
            HeapFn::WriteBytes => match (args[0], args[1], args[2]) {
                (HArg::Ptr(p, _), HArg::Int(v), HArg::Int(c)) => h_write(h, p, (v % 256) as u8, c * lay.0),
                _ => None,
            },
            HeapFn::SizeOfVal => match args[0] { HArg::Ptr(_, md) => Some((HOut::Int(md * lay.0), h)), _ => None },
            HeapFn::AlignOfVal => match args[0] { HArg::Ptr(_, _) => Some((HOut::Int(lay.1), h)), _ => None },
            HeapFn::HandleError => Some((HOut::Diverge, h)),
        }
    }
}

// ------------------------------------------------------------------ what the model hands out and writes

/// Block `q` of `h` is one an argument's pointer may access.
pub open spec fn arg_block(args: Seq<HArg>, q: nat) -> bool {
    exists|k: int| 0 <= k < args.len() && ((#[trigger] args[k]) matches HArg::Ptr(p, _) && p.prov == Some(q))
}

/// Byte `x` comes from the call's inputs: uninitialised, zero, a scalar argument's low byte, or a byte of a block an
/// argument may access.
pub open spec fn byte_from(h: Seq<Block>, args: Seq<HArg>, x: Option<u8>) -> bool {
    ||| x is None || x == Some(0u8)
    ||| exists|k: int| 0 <= k < args.len() && ((#[trigger] args[k]) matches HArg::Int(v) && x == Some((v % 256) as u8))
    ||| exists|q: nat, j: int| #![trigger arg_block(args, q), h[q as int].bytes[j]] arg_block(args, q) && q < h.len() && 0 <= j < h[q as int].bytes.len() && h[q as int].bytes[j] == x
}

/// **What `fresh` claimed, proved**: a pointer the model returns is null or into a fresh block (index `h.len()`); a block
/// no argument may access is unchanged; and every byte of every block after the call is the byte before or comes from
/// the call's inputs (so the only pointers it stores are copies of ones its arguments' blocks held).
pub proof fn lemma_heap_fresh(ap: APol, h: Seq<Block>, f: HeapFn, args: Seq<HArg>, lay: (nat, nat))
    requires heap_step(ap, h, f, args, lay) is Some,
    ensures ({
        let (o, h2) = heap_step(ap, h, f, args, lay)->Some_0;
        &&& o matches HOut::Ptr(p) ==> p.prov is None || p.prov == Some(h.len())
        &&& h.len() <= h2.len() <= h.len() + 1
        &&& forall|q: int| 0 <= q < h.len() && !arg_block(args, q as nat) ==> #[trigger] h2[q] == h[q]
        &&& forall|q: int, j: int| 0 <= q < h2.len() && 0 <= j < h2[q].bytes.len()
            ==> (q < h.len() && j < h[q].bytes.len() && #[trigger] h2[q].bytes[j] == h[q].bytes[j]) || byte_from(h, args, h2[q].bytes[j])
    }),
{
    let (o, h2) = heap_step(ap, h, f, args, lay)->Some_0;
    match f {
        HeapFn::Realloc => {
            if let (HArg::Ptr(p, _), HArg::Int(n0), HArg::Int(al), HArg::Int(n)) = (args[0], args[1], args[2], args[3]) {
                let q0 = p.prov->Some_0;
                assert(arg_block(args, q0)) by { assert(args[0] matches HArg::Ptr(pp, _) && pp.prov == Some(q0)); }
                assert forall|q: int, j: int| 0 <= q < h2.len() && 0 <= j < h2[q].bytes.len()
                    implies (q < h.len() && j < h[q].bytes.len() && #[trigger] h2[q].bytes[j] == h[q].bytes[j]) || byte_from(h, args, h2[q].bytes[j]) by {
                    if q == h.len() && j < h[q0 as int].bytes.len() {
                        assert(arg_block(args, q0) && q0 < h.len() && h[q0 as int].bytes[j] == h2[q].bytes[j]);
                    }
                }
            }
        },
        HeapFn::Dealloc => {
            if let HArg::Ptr(p, _) = args[0] { assert(arg_block(args, p.prov->Some_0)) by { assert(args[0] matches HArg::Ptr(pp, _) && pp.prov == p.prov); } }
        },
        HeapFn::WriteBytes => {
            if let (HArg::Ptr(p, _), HArg::Int(v), HArg::Int(c)) = (args[0], args[1], args[2]) {
                if c * lay.0 > 0 {
                    assert(arg_block(args, p.prov->Some_0)) by { assert(args[0] matches HArg::Ptr(pp, _) && pp.prov == p.prov); }
                    assert forall|q: int, j: int| 0 <= q < h2.len() && 0 <= j < h2[q].bytes.len()
                        implies (q < h.len() && j < h[q].bytes.len() && #[trigger] h2[q].bytes[j] == h[q].bytes[j]) || byte_from(h, args, h2[q].bytes[j]) by {
                        assert(args[1] matches HArg::Int(vv) && vv == v);
                    }
                }
            }
        },
        _ => {},
    }
}

// ------------------------------------------------------------------ what the work depends on

/// The same argument form (an integer or a pointer).
pub open spec fn same_form(a: HArg, c: HArg) -> bool { (a is Int) == (c is Int) }

/// Two argument lists that agree on the arguments the work depends on, and in form elsewhere.
pub open spec fn shape_eq(f: HeapFn, a: Seq<HArg>, c: Seq<HArg>) -> bool {
    &&& a.len() == c.len()
    &&& forall|k: int| 0 <= k < a.len() ==> same_form(#[trigger] a[k], c[k])
    &&& forall|k: int| 0 <= k < a.len() && hshape(f, k as nat) ==> #[trigger] a[k] == c[k]
}

/// The outcome's form, and the address of a returned pointer.
pub open spec fn out_shape(o: HOut) -> (u8, Option<HPtr>) {
    match o { HOut::Ptr(p) => (0, Some(p)), HOut::Int(_) => (1, None), HOut::Unit => (2, None), HOut::Diverge => (3, None) }
}

proof fn lemma_shape_at(h: Seq<Block>)
    ensures shape(h).len() == h.len(), forall|k: int| 0 <= k < h.len() ==> #[trigger] shape(h)[k] == bshape(h[k]),
{
}

/// Heaps of one length whose blocks have one shape each have one shape.
proof fn lemma_shape_ext(h: Seq<Block>, h2: Seq<Block>)
    requires h.len() == h2.len(), forall|k: int| 0 <= k < h.len() ==> bshape(#[trigger] h[k]) == bshape(h2[k]),
    ensures shape(h) == shape(h2),
{
    lemma_shape_at(h);
    lemma_shape_at(h2);
    assert(shape(h) =~= shape(h2));
}

proof fn lemma_shape_update(h: Seq<Block>, q: int, b: Block, h2: Seq<Block>, b2: Block)
    requires 0 <= q < h.len(), h.len() == h2.len(), shape(h) == shape(h2), bshape(b) == bshape(b2),
    ensures shape(h.update(q, b)) == shape(h2.update(q, b2)),
{
    lemma_shape_at(h);
    lemma_shape_at(h2);
    assert forall|k: int| 0 <= k < h.len() implies bshape(#[trigger] h.update(q, b)[k]) == bshape(h2.update(q, b2)[k]) by {
        if k != q {
            assert(shape(h)[k] == bshape(h[k]));
            assert(shape(h2)[k] == bshape(h2[k]));
            assert(shape(h)[k] == shape(h2)[k]);
            assert(h.update(q, b)[k] == h[k]);
            assert(h2.update(q, b2)[k] == h2[k]);
        } else {
            assert(h.update(q, b)[k] == b);
            assert(h2.update(q, b2)[k] == b2);
        }
    }
    lemma_shape_ext(h.update(q, b), h2.update(q, b2));
}

proof fn lemma_shape_push(h: Seq<Block>, b: Block, h2: Seq<Block>, b2: Block)
    requires shape(h) == shape(h2), bshape(b) == bshape(b2),
    ensures shape(h.push(b)) == shape(h2.push(b2)),
{
    lemma_shape_at(h);
    lemma_shape_at(h2);
    assert forall|k: int| 0 <= k < h.len() + 1 implies bshape(#[trigger] h.push(b)[k]) == bshape(h2.push(b2)[k]) by {
        if k < h.len() {
            assert(shape(h)[k] == bshape(h[k]));
            assert(shape(h2)[k] == bshape(h2[k]));
            assert(shape(h)[k] == shape(h2)[k]);
            assert(h.push(b)[k] == h[k]);
            assert(h2.push(b2)[k] == h2[k]);
        } else {
            assert(h.push(b)[k] == b);
            assert(h2.push(b2)[k] == b2);
        }
    }
    lemma_shape_ext(h.push(b), h2.push(b2));
}

/// **Addresses are a function of the shape**: on heaps of one shape and arguments that agree where `hshape` says, the
/// call is UB on both or neither, its outcome has one form, a returned pointer is the same, and the shapes after agree.
pub proof fn lemma_heap_shape(ap: APol, h: Seq<Block>, h2: Seq<Block>, f: HeapFn, a: Seq<HArg>, a2: Seq<HArg>, lay: (nat, nat))
    requires shape(h) == shape(h2), shape_eq(f, a, a2),
    ensures heap_step(ap, h, f, a, lay) is Some == heap_step(ap, h2, f, a2, lay) is Some,
        heap_step(ap, h, f, a, lay) matches Some((o, hh)) ==> ({
            let (o2, hh2) = heap_step(ap, h2, f, a2, lay)->Some_0;
            out_shape(o) == out_shape(o2) && shape(hh) == shape(hh2)
        }),
{
    lemma_shape_at(h);
    lemma_shape_at(h2);
    assert forall|q: int| 0 <= q < h.len() implies bshape(#[trigger] h[q]) == bshape(h2[q]) by {
        assert(shape(h)[q] == bshape(h[q]) && shape(h2)[q] == bshape(h2[q]));
    }
    if a.len() == harity(f) {
        match f {
            HeapFn::Alloc | HeapFn::AllocZeroed => {
                assert(a[0] == a2[0] && a[1] == a2[1]);
                if let (HArg::Int(n), HArg::Int(al)) = (a[0], a[1]) {
                    if n > 0 {
                        let init = if f is Alloc { None } else { Some(0u8) };
                        if let Some(ad) = ap(shape(h), n, al) {
                            lemma_shape_push(h, fresh_block(ad, n, al, Seq::new(n, |k: int| init)), h2, fresh_block(ad, n, al, Seq::new(n, |k: int| init)));
                        }
                    }
                }
            },
            HeapFn::Realloc => {
                assert(a[0] == a2[0] && a[1] == a2[1] && a[2] == a2[2] && a[3] == a2[3]);
                if let (HArg::Ptr(p, _), HArg::Int(n0), HArg::Int(al), HArg::Int(n)) = (a[0], a[1], a[2], a[3]) {
                    if owns(h, p, n0, al) && n > 0 {
                        let q = p.prov->Some_0 as int;
                        assert(bshape(h[q]) == bshape(h2[q]));
                        lemma_shape_update(h, q, freed(h[q]), h2, freed(h2[q]));
                        let h1 = h.update(q, freed(h[q]));
                        let h12 = h2.update(q, freed(h2[q]));
                        if let Some(ad) = ap(shape(h1), n, al) {
                            lemma_shape_push(h1, fresh_block(ad, n, al, grown(h[q].bytes, n)), h12, fresh_block(ad, n, al, grown(h2[q].bytes, n)));
                        }
                    }
                }
            },
            HeapFn::Dealloc => {
                assert(a[0] == a2[0] && a[1] == a2[1] && a[2] == a2[2]);
                if let (HArg::Ptr(p, _), HArg::Int(n), HArg::Int(al)) = (a[0], a[1], a[2]) {
                    if owns(h, p, n, al) {
                        let q = p.prov->Some_0 as int;
                        assert(bshape(h[q]) == bshape(h2[q]));
                        lemma_shape_update(h, q, freed(h[q]), h2, freed(h2[q]));
                    }
                }
            },
            HeapFn::WriteBytes => {
                assert(a[0] == a2[0] && a[2] == a2[2] && same_form(a[1], a2[1]));
                if let (HArg::Ptr(p, _), HArg::Int(v), HArg::Int(c)) = (a[0], a[1], a[2]) {
                    let v2 = a2[1]->Int_0;
                    let n = c * lay.0;
                    if n > 0 && p.prov is Some {
                        let q = p.prov->Some_0;
                        if q < h.len() {
                            assert(bshape(h[q as int]) == bshape(h2[q as int]));
                            if h[q as int].live && h[q as int].addr <= p.addr && p.addr + n <= h[q as int].addr + h[q as int].size {
                                let b = h[q as int];
                                let b2 = h2[q as int];
                                let o = (p.addr - b.addr) as nat;
                                lemma_shape_update(h, q as int, Block { bytes: wrote(b, o, (v % 256) as u8, n), ..b },
                                    h2, Block { bytes: wrote(b2, o, (v2 % 256) as u8, n), ..b2 });
                            }
                        }
                    }
                }
            },
            _ => {},
        }
    }
}

/// After a call that hands out block `n` of `h2`, that block holds the bytes of the block `p` pointed into, each at its own
/// offset, and nothing else initialised.
pub open spec fn kept(h: Seq<Block>, h2: Seq<Block>, p: HPtr, n: nat) -> bool {
    let old = h[p.prov->Some_0 as int].bytes;
    forall|k: int| 0 <= k < h2[n as int].size ==> #[trigger] h2[n as int].bytes[k] == if k < old.len() { old[k] } else { None }
}

/// **A row's result is a function of the heap's shape and its arguments' own values** (addresses, metadata, sizes): on
/// heaps of one shape, whatever the blocks' bytes, one argument list gives one result. The rule for a heap row's own
/// bytes (`taint_kind::kret`) rests on this: a block's bytes reach the block a call returns, never its address. And the
/// block a `realloc` returns holds the old block's bytes in place (`kept`): what lies behind the result lay behind the argument.
pub proof fn lemma_heap_out(ap: APol, h: Seq<Block>, h2: Seq<Block>, f: HeapFn, a: Seq<HArg>, lay: (nat, nat))
    requires shape(h) == shape(h2),
    ensures heap_step(ap, h, f, a, lay) is Some == heap_step(ap, h2, f, a, lay) is Some,
        heap_step(ap, h, f, a, lay) matches Some((o, hh)) ==> ({
            let (o2, hh2) = heap_step(ap, h2, f, a, lay)->Some_0;
            o == o2 && shape(hh) == shape(hh2)
        }),
        heap_step(ap, h, f, a, lay) matches Some((HOut::Ptr(q), hh)) ==> (f is Realloc && q.prov is Some ==> kept(h, hh, a[0]->Ptr_0, q.prov->Some_0)),
{
    lemma_heap_shape(ap, h, h2, f, a, a, lay);
}

// ------------------------------------------------------------------ disjointness

/// A block appended at an address the allocator chose keeps live blocks disjoint.
proof fn lemma_ok_push(ap: APol, h: Seq<Block>, n: nat, al: nat, bytes: Seq<Option<u8>>)
    requires apol_ok(ap), heap_ok(h), ap(shape(h), n, al) is Some,
    ensures heap_ok(h.push(fresh_block(ap(shape(h), n, al)->Some_0, n, al, bytes))),
{
    let ad = ap(shape(h), n, al)->Some_0;
    let h2 = h.push(fresh_block(ad, n, al, bytes));
    assert forall|p: int, q: int| 0 <= p < h2.len() && 0 <= q < h2.len() && p != q && h2[p].live && h2[q].live
        implies apart(h2[p].addr, h2[p].size, h2[q].addr, h2[q].size) by {
        if p == h.len() { assert(shape(h)[q] == bshape(h[q])); }
        else if q == h.len() { assert(shape(h)[p] == bshape(h[p])); }
        else { assert(h2[p] == h[p] && h2[q] == h[q]); }
    }
}

/// Changing blocks without moving, growing or reviving any keeps live blocks disjoint.
proof fn lemma_ok_same(h: Seq<Block>, h2: Seq<Block>)
    requires heap_ok(h), h.len() == h2.len(),
        forall|q: int| 0 <= q < h.len() ==> (#[trigger] h2[q]).addr == h[q].addr && h2[q].size == h[q].size && (h2[q].live ==> h[q].live),
    ensures heap_ok(h2),
{
    assert forall|p: int, q: int| 0 <= p < h2.len() && 0 <= q < h2.len() && p != q && h2[p].live && h2[q].live
        implies apart(h2[p].addr, h2[p].size, h2[q].addr, h2[q].size) by {
        assert(h2[p].addr == h[p].addr && h2[q].addr == h[q].addr);
    }
}

/// **Live blocks stay disjoint** under an allocator that keeps its contract.
pub proof fn lemma_heap_ok(ap: APol, h: Seq<Block>, f: HeapFn, args: Seq<HArg>, lay: (nat, nat))
    requires apol_ok(ap), heap_ok(h), heap_step(ap, h, f, args, lay) is Some,
    ensures heap_ok(heap_step(ap, h, f, args, lay)->Some_0.1),
{
    let h2 = heap_step(ap, h, f, args, lay)->Some_0.1;
    match f {
        HeapFn::Alloc | HeapFn::AllocZeroed => {
            if let (HArg::Int(n), HArg::Int(al)) = (args[0], args[1]) {
                if ap(shape(h), n, al) is Some {
                    let init = if f is Alloc { None } else { Some(0u8) };
                    lemma_ok_push(ap, h, n, al, Seq::new(n, |k: int| init));
                }
            }
        },
        HeapFn::Realloc => {
            if let (HArg::Ptr(p, _), HArg::Int(n0), HArg::Int(al), HArg::Int(n)) = (args[0], args[1], args[2], args[3]) {
                let q0 = p.prov->Some_0 as int;
                let h1 = h.update(q0, freed(h[q0]));
                if ap(shape(h1), n, al) is Some {
                    lemma_ok_same(h, h1);
                    lemma_ok_push(ap, h1, n, al, grown(h[q0].bytes, n));
                }
            }
        },
        HeapFn::Dealloc => {
            if let HArg::Ptr(p, _) = args[0] {
                let q0 = p.prov->Some_0 as int;
                lemma_ok_same(h, h.update(q0, freed(h[q0])));
            }
        },
        HeapFn::WriteBytes => {
            if h2 != h { lemma_ok_same(h, h2); }
        },
        _ => {},
    }
}

// ------------------------------------------------------------------ exec

pub fn x_heap_fn(key: &[u8]) -> (r: Option<HeapFn>)
    ensures r == heap_fn(key@),
{
    use crate::json::bytes_eq;
    if bytes_eq(key, b"alloc::alloc::__rust_alloc") { Some(HeapFn::Alloc) }
    else if bytes_eq(key, b"alloc::alloc::__rust_alloc_zeroed") { Some(HeapFn::AllocZeroed) }
    else if bytes_eq(key, b"alloc::alloc::__rust_realloc") { Some(HeapFn::Realloc) }
    else if bytes_eq(key, b"alloc::alloc::__rust_dealloc") { Some(HeapFn::Dealloc) }
    else if bytes_eq(key, b"std::intrinsics::write_bytes") { Some(HeapFn::WriteBytes) }
    else if bytes_eq(key, b"std::intrinsics::size_of_val") { Some(HeapFn::SizeOfVal) }
    else if bytes_eq(key, b"std::intrinsics::align_of_val") { Some(HeapFn::AlignOfVal) }
    else if bytes_eq(key, b"alloc::raw_vec::handle_error") { Some(HeapFn::HandleError) }
    else { None }
}

pub fn x_harity(f: HeapFn) -> (r: usize)
    ensures r as nat == harity(f),
{
    match f {
        HeapFn::Alloc | HeapFn::AllocZeroed => 2,
        HeapFn::Realloc => 4,
        HeapFn::Dealloc | HeapFn::WriteBytes => 3,
        HeapFn::SizeOfVal | HeapFn::AlignOfVal | HeapFn::HandleError => 1,
    }
}

pub fn x_hshape(f: HeapFn, k: usize) -> (r: bool)
    ensures r == hshape(f, k as nat),
{
    match f {
        HeapFn::Alloc | HeapFn::AllocZeroed => k < 2,
        HeapFn::Realloc => k < 4,
        HeapFn::Dealloc => k < 3,
        HeapFn::WriteBytes => k == 0 || k == 2,
        HeapFn::SizeOfVal | HeapFn::AlignOfVal => false,
        HeapFn::HandleError => k == 0,
    }
}

} // verus!
