//! 9b5 P11 (spec D17), the spec half: a SETTINGS payload checked and folded pair by pair as its bytes arrive
//! (`set_run`), proved equal to `rfc_frame_payload(FRAME_SETTINGS, p)` and its fold to `pairs_fs` (pre-flight F6's
//! names). Each pair's two varints collect in `tok` and are processed at the byte that completes the value; a
//! duplicate or HTTP/2-reserved identifier is a pending flag (D1), reported at the payload's end in
//! `rfc_frame_payload`'s order. Task 11 drives it from the control stream.
// Spec-only uses, erased by a plain `cargo build`; `pairs_fs` is named by its path for the same reason.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::frame::*;
use crate::limits::MAX_SETTINGS_FRAME;
use byteq::avl::{self, Tree};
use byteq::budget::{tick, Budget};
use byteq::queue::ByteQueue;
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use wire::varint::parse_varint_w_b;

verus! {

/// The pair's bytes so far (`tok`, a strict prefix of one pair: at most 15 bytes by `tok_open` and
/// `lemma_decode_len_bounds`, which Task 11's fixed-size exec token proves), the identifiers seen (the exec avl
/// set's view), the last SETTINGS_MAX_FIELD_SECTION_SIZE value (`fold`), `flags` (1: a duplicate or reserved
/// identifier, else 0) and the pairs so far (`ps`, ghost in the exec event).
pub struct SetS {
    pub tok: Seq<u8>,
    pub ids: Set<u64>,
    pub fold: Option<u64>,
    pub flags: u8,
    pub ps: Seq<(u64, u64)>,
}

pub open spec fn set_init() -> SetS {
    SetS { tok: Seq::empty(), ids: Set::empty(), fold: None, flags: 0, ps: Seq::empty() }
}

/// One complete pair applied.
pub open spec fn set_pair(s: SetS, id: u64, v: u64) -> SetS {
    SetS {
        tok: Seq::empty(),
        ids: s.ids.insert(id),
        fold: if id == SETTINGS_MAX_FIELD_SECTION_SIZE {
            Some(v)
        } else {
            s.fold
        },
        flags: if s.flags != 0 || is_h2_reserved_setting_spec(id) || s.ids.contains(id) {
            1
        } else {
            0
        },
        ps: s.ps.push((id, v)),
    }
}

pub open spec fn set_step(s: SetS, b: u8) -> SetS {
    let t = s.tok.push(b);
    let keep = SetS { tok: t, ids: s.ids, fold: s.fold, flags: s.flags, ps: s.ps };
    match rfc_varint_decode(t) {
        Some((n1, id)) => match rfc_varint_decode(t.skip(n1 as int)) {
            Some((_, v)) => set_pair(s, id, v),
            None => keep,
        },
        None => keep,
    }
}

pub open spec fn set_run(s: SetS, q: Seq<u8>) -> SetS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        set_step(set_run(s, q.drop_last()), q.last())
    }
}

/// `rfc_frame_payload(FRAME_SETTINGS, p)` read off the state at the payload's end.
pub open spec fn set_result(s: SetS) -> Result<SpecFrame, u64> {
    if s.tok.len() > 0 {
        Err(H3_FRAME_ERROR)
    } else if s.flags != 0 {
        Err(H3_SETTINGS_ERROR)
    } else {
        Ok(SpecFrame::Settings(s.ps))
    }
}

/// The identifiers of `ps`.
pub open spec fn ids_of(ps: Seq<(u64, u64)>) -> Set<u64>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Set::empty()
    } else {
        ids_of(ps.drop_last()).insert(ps.last().0)
    }
}

/// `t` is a strict prefix of one pair: its identifier or its value is still incomplete.
pub open spec fn tok_open(t: Seq<u8>) -> bool {
    match rfc_varint_decode(t) {
        None => true,
        Some((n1, _)) => rfc_varint_decode(t.skip(n1 as int)) is None,
    }
}

pub open spec fn set_inv(s: SetS, q: Seq<u8>) -> bool {
    &&& s.tok.len() <= q.len()
    &&& s.tok == q.subrange(q.len() - s.tok.len(), q.len() as int)
    &&& rfc_settings_pairs(q.subrange(0, q.len() - s.tok.len())) == Some(s.ps)
    &&& tok_open(s.tok)
    &&& s.ids == ids_of(s.ps)
    &&& s.fold == crate::conn::pairs_fs(s.ps, None)
    &&& (s.flags == 0) == rfc_settings_valid(s.ps)
}

proof fn lemma_ids_of(ps: Seq<(u64, u64)>, id: u64)
    ensures
        ids_of(ps).contains(id) == exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).0 == id,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let p = ps.drop_last();
        lemma_ids_of(p, id);
        if exists|j: int| 0 <= j < p.len() && (#[trigger] p[j]).0 == id {
            let j = choose|j: int| 0 <= j < p.len() && (#[trigger] p[j]).0 == id;
            assert(ps[j] == p[j]);
        }
        if ps.last().0 == id {
            assert(ps[ps.len() - 1] == ps.last());
        }
        if exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).0 == id {
            let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).0 == id;
            if j < p.len() {
                assert(p[j] == ps[j]);
            }
        }
    }
}

proof fn lemma_valid_push(ps: Seq<(u64, u64)>, x: (u64, u64))
    ensures
        rfc_settings_valid(ps.push(x)) == (rfc_settings_valid(ps) && !is_h2_reserved_setting_spec(x.0)
            && !ids_of(ps).contains(x.0)),
{
    let t = ps.push(x);
    lemma_ids_of(ps, x.0);
    assert forall|i: int| 0 <= i < ps.len() implies #[trigger] t[i] == ps[i] by {}
    assert(t[ps.len() as int] == x);
    if rfc_settings_valid(t) {
        assert forall|i: int, j: int| 0 <= i < j < ps.len() implies (#[trigger] ps[i]).0 != (#[trigger] ps[j]).0 by {
            assert(t[i] == ps[i] && t[j] == ps[j]);
        }
        assert forall|i: int| 0 <= i < ps.len() implies !is_h2_reserved_setting_spec((#[trigger] ps[i]).0) by {
            assert(t[i] == ps[i]);
        }
        assert(!is_h2_reserved_setting_spec(t[ps.len() as int].0));
        if ids_of(ps).contains(x.0) {
            let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).0 == x.0;
            assert(t[j].0 != t[ps.len() as int].0);
        }
    }
    if rfc_settings_valid(ps) && !is_h2_reserved_setting_spec(x.0) && !ids_of(ps).contains(x.0) {
        assert forall|i: int, j: int| 0 <= i < j < t.len() implies (#[trigger] t[i]).0 != (#[trigger] t[j]).0 by {
            assert(t[i] == ps[i]);
            if j < ps.len() {
                assert(t[j] == ps[j]);
            }
        }
        assert forall|i: int| 0 <= i < t.len() implies !is_h2_reserved_setting_spec((#[trigger] t[i]).0) by {
            if i < ps.len() {
                assert(t[i] == ps[i]);
            }
        }
    }
}

/// A varint that was incomplete completes at the next byte only, so it is exactly that long.
proof fn lemma_decode_grow(x: Seq<u8>, b: u8)
    requires
        rfc_varint_decode(x) is None,
        rfc_varint_decode(x.push(b)) is Some,
    ensures
        rfc_varint_decode(x.push(b)).unwrap().0 == x.len() + 1,
{
    lemma_decode_len_bounds(x.push(b));
    if x.len() > 0 {
        assert(x.push(b)[0] == x[0]);
    }
}

/// The pairs of `a + r` when `a` is whole pairs: `a`'s, then `r`'s.
proof fn lemma_pairs_concat(a: Seq<u8>, r: Seq<u8>)
    requires
        rfc_settings_pairs(a) is Some,
    ensures
        rfc_settings_pairs(a + r) == match rfc_settings_pairs(r) {
            Some(y) => Some(rfc_settings_pairs(a).unwrap() + y),
            None => None,
        },
    decreases a.len(),
{
    hide(rfc_varint_decode);
    if a.len() == 0 {
        assert(a + r =~= r);
        if let Some(y) = rfc_settings_pairs(r) {
            assert(Seq::<(u64, u64)>::empty() + y =~= y);
        }
    } else {
        let (n1, id) = rfc_varint_decode(a).unwrap();
        lemma_decode_len_bounds(a);
        lemma_decode_prefix(a, r);
        let a1 = a.skip(n1 as int);
        assert((a + r).skip(n1 as int) =~= a1 + r);
        let (n2, v) = rfc_varint_decode(a1).unwrap();
        lemma_decode_len_bounds(a1);
        lemma_decode_prefix(a1, r);
        let a2 = a.skip((n1 + n2) as int);
        assert((a + r).skip((n1 + n2) as int) =~= a2 + r);
        lemma_pairs_concat(a2, r);
        let rest = rfc_settings_pairs(a2).unwrap();
        if let Some(y) = rfc_settings_pairs(r) {
            assert(seq![(id, v)].add(rest + y) =~= seq![(id, v)].add(rest) + y);
        }
    }
}

/// A buffer holding exactly one pair parses as that pair.
proof fn lemma_pairs_one(t: Seq<u8>)
    requires
        rfc_varint_decode(t) is Some,
        rfc_varint_decode(t.skip(rfc_varint_decode(t).unwrap().0 as int)) is Some,
        rfc_varint_decode(t).unwrap().0 + rfc_varint_decode(t.skip(rfc_varint_decode(t).unwrap().0 as int)).unwrap().0
            == t.len(),
    ensures
        rfc_settings_pairs(t) == Some(
            seq![
                (
                    rfc_varint_decode(t).unwrap().1,
                    rfc_varint_decode(t.skip(rfc_varint_decode(t).unwrap().0 as int)).unwrap().1,
                ),
            ],
        ),
{
    let (n1, id) = rfc_varint_decode(t).unwrap();
    let (n2, v) = rfc_varint_decode(t.skip(n1 as int)).unwrap();
    let e = t.skip((n1 + n2) as int);
    assert(e =~= Seq::<u8>::empty());
    assert(rfc_settings_pairs(e) == Some(Seq::<(u64, u64)>::empty()));
    assert(seq![(id, v)].add(Seq::<(u64, u64)>::empty()) =~= seq![(id, v)]);
}

/// The pair completes at this byte only if `tok` was open: its two varints then fill `tok.push(b)` exactly.
proof fn lemma_tok_completes(tok: Seq<u8>, b: u8)
    requires
        tok_open(tok),
        rfc_varint_decode(tok.push(b)) is Some,
        rfc_varint_decode(tok.push(b).skip(rfc_varint_decode(tok.push(b)).unwrap().0 as int)) is Some,
    ensures
        rfc_varint_decode(tok.push(b)).unwrap().0 + rfc_varint_decode(
            tok.push(b).skip(rfc_varint_decode(tok.push(b)).unwrap().0 as int),
        ).unwrap().0 == tok.len() + 1,
{
    let t = tok.push(b);
    let n1 = rfc_varint_decode(t).unwrap().0;
    if let Some((m1, _)) = rfc_varint_decode(tok) {
        lemma_decode_prefix(tok, seq![b]);
        assert(tok + seq![b] =~= t);
        assert(t.skip(n1 as int) =~= tok.skip(n1 as int).push(b));
        lemma_decode_grow(tok.skip(n1 as int), b);
    } else {
        lemma_decode_grow(tok, b);
        assert(t.skip(n1 as int).len() == 0);
    }
}

/// A completing byte: `done + t` is whole pairs, one more than `done`.
proof fn lemma_set_step_pair(s: SetS, q: Seq<u8>, b: u8)
    requires
        set_inv(s, q),
        rfc_varint_decode(s.tok.push(b)) is Some,
        rfc_varint_decode(s.tok.push(b).skip(rfc_varint_decode(s.tok.push(b)).unwrap().0 as int)) is Some,
    ensures
        set_inv(set_step(s, b), q.push(b)),
{
    let t = s.tok.push(b);
    let q2 = q.push(b);
    let done = q.subrange(0, q.len() - s.tok.len());
    let (n1, id) = rfc_varint_decode(t).unwrap();
    let (n2, v) = rfc_varint_decode(t.skip(n1 as int)).unwrap();
    lemma_tok_completes(s.tok, b);
    lemma_pairs_one(t);
    assert(q2 =~= done + t);
    lemma_pairs_concat(done, t);
    assert(s.ps + seq![(id, v)] =~= s.ps.push((id, v)));
    assert(q2.subrange(0, q2.len() - 0) =~= q2);
    assert(q2.subrange(q2.len() as int, q2.len() as int) =~= Seq::<u8>::empty());
    lemma_valid_push(s.ps, (id, v));
    assert(s.ps.push((id, v)).drop_last() =~= s.ps);
}

/// One step keeps the invariant.
proof fn lemma_set_step(s: SetS, q: Seq<u8>, b: u8)
    requires
        set_inv(s, q),
    ensures
        set_inv(set_step(s, b), q.push(b)),
{
    let t = s.tok.push(b);
    let q2 = q.push(b);
    if rfc_varint_decode(t) is Some && rfc_varint_decode(t.skip(rfc_varint_decode(t).unwrap().0 as int)) is Some {
        lemma_set_step_pair(s, q, b);
    } else {
        let done = q.subrange(0, q.len() - s.tok.len());
        assert(q2.subrange(0, q2.len() - t.len()) =~= done);
        assert(q2.subrange(q2.len() - t.len(), q2.len() as int) =~= t);
    }
}

pub proof fn lemma_set_inv(q: Seq<u8>)
    ensures
        set_inv(set_run(set_init(), q), q),
    decreases q.len(),
{
    if q.len() == 0 {
        assert(q.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(q.subrange(0, q.len() as int) =~= Seq::<u8>::empty());
    } else {
        lemma_set_inv(q.drop_last());
        lemma_set_step(set_run(set_init(), q.drop_last()), q.drop_last(), q.last());
        assert(q.drop_last().push(q.last()) =~= q);
    }
}

/// P11's theorem: the per-pair machine's result is `rfc_frame_payload(FRAME_SETTINGS, p)`, and its fold is
/// `pairs_fs` of the pairs whenever they parse.
pub proof fn theorem_settings(p: Seq<u8>)
    ensures
        set_result(set_run(set_init(), p)) == rfc_frame_payload(FRAME_SETTINGS, p),
        rfc_settings_pairs(p) is Some ==> set_run(set_init(), p).fold == crate::conn::pairs_fs(
            rfc_settings_pairs(p)->Some_0,
            None,
        ),
{
    lemma_set_inv(p);
    let s = set_run(set_init(), p);
    let done = p.subrange(0, p.len() - s.tok.len());
    if s.tok.len() == 0 {
        assert(done =~= p);
    } else {
        assert(p =~= done + s.tok);
        lemma_pairs_concat(done, s.tok);
    }
}

// =============================================================================
// The exec half (9b5 P11, D17): SETTINGS checked and folded one pair at a time.
// =============================================================================

/// The bytes an open pair holds at most, plus one: `SetsExec`'s token queue holds 16.
pub const SETS_TOK_CAP: usize = 16;

/// A pair completing at a byte: its membership test and insert in the set (at most 20 and `c_ins() * 20 = 380` at the
/// 19-high ceiling of a 512-pair set) and the flag and fold updates.
pub open spec fn c_pair() -> nat {
    410
}

/// One byte fed to the pair machine, beside the potential `sets_pot`: the push (2), the varint parses (16) and 1, plus
/// half of `c_pair()`, which the first byte of a pair pays for the byte that completes it.
pub open spec fn c_sbyte() -> nat {
    240
}

/// The potential of a pair under way.
pub open spec fn sets_pot(s: SetS) -> nat {
    if s.tok.len() > 0 {
        220
    } else {
        0
    }
}

/// The pair machine: `set_step`'s state in exec form. The identifiers seen are an AVL set (at most 512 nodes: a pair is
/// at least 2 bytes of a payload of at most `MAX_SETTINGS_FRAME`), which lives with the control stream until the
/// connection's teardown (R2); the open pair's bytes are at most 15.
pub struct SetsExec {
    ids: Tree<()>,
    fold: Option<u64>,
    flags: u8,
    stok: ByteQueue,
    s: Ghost<SetS>,
    used: Ghost<nat>,
}

impl SetsExec {
    /// The spec state.
    pub closed spec fn view(&self) -> SetS {
        self.s@
    }

    /// The payload bytes fed so far.
    pub closed spec fn used(&self) -> nat {
        self.used@
    }

    /// The bytes requested: the token queue's `2 * 16` and a node (40 bytes) per identifier held.
    pub closed spec fn bytes(&self) -> nat {
        self.stok.requested() + 40 * avl::seq(self.ids).len()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& avl::wf(self.ids)
        &&& self.stok.wf()
        &&& self.stok.cap() == SETS_TOK_CAP
        &&& self.stok@ == self.s@.tok
        &&& self.s@.tok.len() < 16
        &&& tok_open(self.s@.tok)
        &&& forall|x: u64| avl::has_key(self.ids, x) == #[trigger] self.s@.ids.contains(x)
        &&& self.fold == self.s@.fold
        &&& self.flags == self.s@.flags
        &&& avl::seq(self.ids).len() <= self.s@.ps.len()
        &&& 2 * self.s@.ps.len() + self.s@.tok.len() <= self.used@
    }

    /// At most 512 identifiers: `bytes()` is a constant.
    pub proof fn lemma_bytes(&self)
        requires
            self.wf(),
            self.used() <= MAX_SETTINGS_FRAME,
        ensures
            self.bytes() <= 2 * SETS_TOK_CAP + 40 * 512,
    {
        self.stok.lemma_wf();
    }

    /// Drops the set, a unit per identifier held; the count is returned.
    pub fn discard_b(self, Tracked(bud): Tracked<&mut Budget>) -> (c: u64)
        requires
            self.wf(),
            self.used() <= MAX_SETTINGS_FRAME,
            old(bud).n() >= 512,
        ensures
            c <= 512,
            old(bud).n() - final(bud).n() == c,
            final(bud).asked() == old(bud).asked(),
            forall|z: nat| #[trigger] owed(*final(bud), z) <= owed(*old(bud), z),
    {
        let SetsExec { ids, fold: _, flags: _, stok: _, s: _, used: _ } = self;
        avl::free_nodes_b(ids, Tracked(bud))
    }

    /// The token queue's buffer, ticked by `with_slots_b`.
    pub fn new(Tracked(bud): Tracked<&mut Budget>) -> (r: Self)
        requires
            old(bud).n() >= 2 * SETS_TOK_CAP + 1,
        ensures
            r.wf(),
            r@ == set_init(),
            r.used() == 0,
            r.bytes() == 2 * SETS_TOK_CAP,
            old(bud).n() - final(bud).n() == 2 * SETS_TOK_CAP + 1,
            final(bud).asked() == old(bud).asked() + 2 * SETS_TOK_CAP,
            forall|z: nat| z >= 1 ==> #[trigger] owed(*final(bud), z) <= owed(*old(bud), z),
    {
        let r = SetsExec {
            ids: None,
            fold: None,
            flags: 0,
            stok: ByteQueue::with_slots_b(SETS_TOK_CAP, Tracked(bud)),
            s: Ghost(set_init()),
            used: Ghost(0),
        };
        proof {
            assert(rfc_varint_decode(Seq::<u8>::empty()) is None);
            assert(avl::seq(r.ids) =~= Seq::<(u64, ())>::empty());
            assert forall|x: u64| avl::has_key(r.ids, x) == #[trigger] r.s@.ids.contains(x) by {
                assert(!avl::has_key(r.ids, x));
            }
        }
        r
    }

    pub fn fold(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == self@.fold,
    {
        self.fold
    }

    /// A pair is open: the payload so far ends mid-pair.
    pub fn pending(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self@.tok.len() > 0),
    {
        self.stok.len() > 0
    }

    pub fn flags(&self) -> (r: u8)
        requires
            self.wf(),
        ensures
            r == self@.flags,
    {
        self.flags
    }

    /// One payload byte (`set_step`), paying `c_sbyte()` less the pair potential released.
    pub fn step_b(&mut self, b: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).used() < MAX_SETTINGS_FRAME,
            old(bud).n() >= c_sbyte() + sets_pot(old(self)@),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(self).wf(),
            final(self)@ == set_step(old(self)@, b),
            final(self).used() == old(self).used() + 1,
            old(bud).n() - final(bud).n() + sets_pot(final(self)@) <= sets_pot(old(self)@) + c_sbyte(),
    {
        let ghost s0 = self.s@;
        let ghost n0 = bud.n();
        proof {
            assert(MAX_SETTINGS_FRAME == 1024) by (compute);
            assert(2 * s0.ps.len() <= self.used@);
            assert(avl::seq(self.ids).len() <= 512);
            avl::lemma_ht_512(self.ids);
            lemma_ask_sizes();
        }
        tick(Tracked(bud), 1);
        let one = [b];
        let _w = self.stok.push_slice_b(&one, Tracked(bud));
        let ghost t = s0.tok.push(b);
        proof {
            assert(one@ =~= seq![b]);
            assert(self.stok@ =~= t);
        }
        self.used = Ghost(self.used@ + 1);
        let p1 = parse_varint_w_b(self.stok.as_slice(), Tracked(bud));
        let (n1, id) = match p1 {
            None => {
                self.s = Ghost(set_step(s0, b));
                proof {
                    lemma_decode_none_short(t);
                    assert(tok_open(t));
                    assert(set_step(s0, b).tok == t);
                }
                return;
            },
            Some(x) => x,
        };
        let rest = slice_subrange(self.stok.as_slice(), n1, self.stok.len());
        proof {
            assert(rest@ =~= t.skip(n1 as int));
        }
        let p2 = parse_varint_w_b(rest, Tracked(bud));
        let v = match p2 {
            None => {
                self.s = Ghost(set_step(s0, b));
                proof {
                    lemma_decode_none_short(t.skip(n1 as int));
                    lemma_decode_len_bounds(t);
                    assert(tok_open(t));
                    assert(set_step(s0, b).tok == t);
                }
                return;
            },
            Some((_, v)) => v,
        };
        proof {
            assert(set_step(s0, b) == set_pair(s0, id, v));
            lemma_tok_completes(s0.tok, b);
            lemma_decode_len_bounds(t);
            lemma_decode_len_bounds(t.skip(rfc_varint_decode(t).unwrap().0 as int));
        }
        let _d = self.stok.drop_front_b(self.stok.len(), Tracked(bud));
        tick(Tracked(bud), 2);
        let reserved = crate::codes::is_h2_reserved_setting(id);
        let dup = avl::contains_b(&self.ids, id, Tracked(bud));
        if !dup {
            proof {
                assert(byteq::avl::c_ins() == 19);
            }
            let ids = self.ids.take();
            byteq::drops::refill(&mut self.ids, avl::insert_b(ids, id, (), Tracked(bud)));
        } else {
            proof {
                assert(avl::has_key(self.ids, id));
            }
        }
        if id == crate::codes::SETTINGS_MAX_FIELD_SECTION_SIZE {
            self.fold = Some(v);
        }
        self.flags = if self.flags != 0 || reserved || dup {
            1
        } else {
            0
        };
        self.s = Ghost(set_step(s0, b));
        proof {
            let s1 = set_pair(s0, id, v);
            assert(self.s@ == s1);
            assert(s1.tok =~= Seq::<u8>::empty());
            assert(self.stok@ =~= Seq::<u8>::empty());
            assert(rfc_varint_decode(Seq::<u8>::empty()) is None);
            assert(tok_open(s1.tok));
            assert(s1.ps.len() == s0.ps.len() + 1);
            assert forall|x: u64| avl::has_key(self.ids, x) == #[trigger] s1.ids.contains(x) by {
                assert(s1.ids.contains(x) == (s0.ids.contains(x) || x == id));
            }
        }
    }
}

} // verus!

// The node size `SetsExec::bytes` charges.
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<()>>() <= 40);
