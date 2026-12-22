//! The request heads the glue holds until the application answers them (C34, ruling COORD-R6): h3's `Request` outputs,
//! by stream ID, in a search tree (h3's table helpers). `next_request` reads the least; a `send_response` that is not
//! refused `Busy` removes it, as does the call at which h3 stops tracking its stream. At most `H3_MAX_PEER_STREAMS` are
//! held (each held stream is one h3 tracks while open, `h3s_held_at`), each at most `held_one_max()`.
use vstd::prelude::*;

use byteq::avl::*;
use byteq::budget::Budget;
#[cfg(verus_keep_ghost)]
use h3::conn::tables::*;
use h3::head::SecRequest;
#[cfg(verus_keep_ghost)]
use h3::head::head_bytes_max;
#[cfg(verus_keep_ghost)]
use h3::limits::H3_MAX_PEER_STREAMS;
#[cfg(verus_keep_ghost)]
use h3::message::SpecRequest;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

pub type Held = Tree<Box<SecRequest>>;

/// The held heads' view: stream ID to the request.
pub open spec fn held_view(t: Held) -> Map<u64, SpecRequest> {
    tv(t).map_values(|v: Box<SecRequest>| v@)
}

/// One held entry's tree node and its boxed head's own fields (rustc checks it, at the end of this file); what the head
/// owns besides is `SecRequest::bytes`.
pub const HELD_NODE_BYTES: usize = 384;

pub open spec fn held_one_bytes(h: SecRequest) -> nat {
    HELD_NODE_BYTES as nat + h.bytes()
}

pub open spec fn held_seq_bytes(s: Seq<(u64, Box<SecRequest>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        held_seq_bytes(s.drop_last()) + held_one_bytes(*s.last().1)
    }
}

/// The bytes charged to the held heads (T7): `held_one_max` per entry, at least what each takes (`lemma_held_max`), so
/// the charge only falls when a head goes.
pub open spec fn held_bytes(t: Held) -> nat {
    seq(t).len() * held_one_max()
}

/// The most one held entry takes.
pub open spec fn held_one_max() -> nat {
    HELD_NODE_BYTES as nat + head_bytes_max()
}

/// The most the held heads take.
pub open spec fn held_max() -> nat {
    H3_MAX_PEER_STREAMS as nat * held_one_max()
}

/// The tree's shape: a request-stream table (keys 0 mod 4) of at most `H3_MAX_PEER_STREAMS` entries.
pub open spec fn held_wf(t: Held) -> bool {
    &&& tbl(t, 0)
    &&& seq(t).len() <= H3_MAX_PEER_STREAMS
    &&& forall|k: u64| #[trigger] tv(t).contains_key(k) ==> (*tv(t)[k]).wf()
}

/// What one insert, removal or first-key read costs at most (`c_take`, `c_join`, `c_join2` at height 19, a head's
/// drop).
pub open spec fn c_held_op() -> nat {
    0x1000 + h3::qpack::section::c_section_drop() + h3::head::c_index_drop()
}

/// The constants' values (C34: the glue's memory cap and its teardown charge, ruling REQ2-R2).
pub proof fn lemma_held_values()
    ensures
        c_held_op() == 4358,
        held_one_max() == 39_047,
        held_max() == 3_904_700,
        HELD_DROP as nat == H3_MAX_PEER_STREAMS as nat * c_held_op(),
{
}

/// What dropping every held head charges (`drop_empty`, as the glue charges its queue whole: ruling QSG-G6).
pub const HELD_DROP: u64 = 435_800;

/// The empty tree: no head held.
pub proof fn lemma_held_empty()
    ensures
        held_wf(None),
        held_view(None) == Map::<u64, SpecRequest>::empty(),
        held_bytes(None) == 0,
{
    assert(held_bytes(None) == 0 * held_one_max());
    let t: Held = None;
    assert(seq(t) =~= Seq::<(u64, Box<SecRequest>)>::empty());
    assert(tv(t).dom() =~= Set::<u64>::empty());
    assert(held_view(t) =~= Map::<u64, SpecRequest>::empty());
    reveal(keys_mod);
}

/// Room for stream `id`'s head (`held_put`): every held stream, and `id`, is one of the `known` request streams, at
/// most `H3_MAX_PEER_STREAMS` (h3's own count, `h3_load_ok`).
pub proof fn lemma_held_room(t: Held, known: Set<u64>, id: u64)
    requires
        held_wf(t),
        forall|k: u64| #[trigger] held_view(t).contains_key(k) ==> known.contains(k),
        known.contains(id),
        known.finite(),
        known.len() <= H3_MAX_PEER_STREAMS,
    ensures
        tv(t).contains_key(id) || seq(t).len() < H3_MAX_PEER_STREAMS,
{
    lemma_held_max(t);
    lemma_tv_len(t);
    if !tv(t).contains_key(id) {
        let s = tv(t).dom().insert(id);
        assert(s.subset_of(known));
        vstd::set_lib::lemma_len_subset(s, known);
    }
}

pub proof fn lemma_held_bytes(s: Seq<(u64, Box<SecRequest>)>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (*(#[trigger] s[i]).1).wf(),
    ensures
        held_seq_bytes(s) <= s.len() * held_one_max(),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies (*(#[trigger] d[i]).1).wf() by {
            assert(d[i] == s[i]);
        }
        lemma_held_bytes(d);
        let h = *s.last().1;
        assert((*s[s.len() - 1].1).wf());
        h.lemma_wf();
        assert(d.len() * held_one_max() + held_one_max() == s.len() * held_one_max()) by (nonlinear_arith)
            requires
                d.len() + 1 == s.len(),
        ;
    }
}

/// The held heads take at most `held_max()`.
pub proof fn lemma_held_max(t: Held)
    requires
        held_wf(t),
    ensures
        held_seq_bytes(seq(t)) <= held_bytes(t),
        held_bytes(t) <= held_max(),
        tv(t).dom().len() == seq(t).len(),
        held_view(t).dom() == tv(t).dom(),
        ht(t) <= 19,
{
    lemma_wf_sorted(t);
    assert forall|i: int| 0 <= i < seq(t).len() implies (*(#[trigger] seq(t)[i]).1).wf() by {
        lemma_mview_at(seq(t), i);
        assert(tv(t).contains_key(seq(t)[i].0));
    }
    lemma_held_bytes(seq(t));
    assert(seq(t).len() * held_one_max() <= H3_MAX_PEER_STREAMS as nat * held_one_max()) by (nonlinear_arith)
        requires
            seq(t).len() <= H3_MAX_PEER_STREAMS,
    ;
    lemma_tv_len(t);
    assert(held_view(t).dom() =~= tv(t).dom());
    lemma_ht_512(t);
}

/// Takes stream `id`'s entry, if any, out of `t`: the entries below it, the entry, and those above it.
#[allow(unused_variables)]
fn held_take(t: Held, id: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Held, Option<Box<SecRequest>>, Held))
    requires
        old(bud).n() >= c_take() * (ht(t) + 1),
        tbl(t, 0),
    ensures
        tbl(r.0, 0),
        tbl(r.2, 0),
        keys_lt(r.0, id),
        keys_gt(r.2, id),
        ht(r.0) <= ht(t),
        ht(r.2) <= ht(t),
        (r.1 is Some) == tv(t).contains_key(id),
        r.1 matches Some(e) ==> e == tv(t)[id],
        tv(r.0).union_prefer_right(tv(r.2)) == tv(t).remove(id),
        seq(r.0).len() + seq(r.2).len() + (if r.1 is Some { 1int } else { 0int }) == seq(t).len(),
        old(bud).n() - final(bud).n() <= c_take() * (ht(t) + 1),
{
    let ghost t0 = t;
    let ghost bs0 = bud.n();
    proof {
        lemma_tbl_len(t0, 0);
        assert(c_split6() == 37 && c_first() == 1 && c_pop() == 6);
    }
    let (a, b) = split_b(t, id, Tracked(bud));
    let ghost c1: nat = if bs0 - bud.n() > 0 { (bs0 - bud.n()) as nat } else { 0 };
    proof {
        lemma_split_cost(t0, a, b, c1);
        lemma_split_tbl(t0, a, b, id, 0);
    }
    let f = first_b(&b, Tracked(bud));
    let hit = match f {
        Some((k, _)) => k == id,
        None => false,
    };
    proof {
        lemma_take_hit(t0, a, b, id, 0, hit);
    }
    if hit {
        let ghost b0 = b;
        let (b2, k2, e) = pop_min_b(b, Tracked(bud));
        proof {
            lemma_take(t0, a, b0, b2, id, k2, e, 0);
            assert(seq(b0).len() == 1 + seq(b2).len());
        }
        (a, Some(e), b2)
    } else {
        proof {
            assert(tv(t0).remove(id) =~= tv(t0));
            lemma_split_tbl(t0, a, b, id, 0);
        }
        (a, None, b)
    }
}

/// Holds `h` for request stream `id`, replacing any head held for it (dropped, charged).
pub fn held_put(t: &mut Held, id: u64, h: Box<SecRequest>, Tracked(bud): Tracked<&mut Budget>)
    requires
        held_wf(*old(t)),
        id % 4 == 0,
        tv(*old(t)).contains_key(id) || seq(*old(t)).len() < H3_MAX_PEER_STREAMS,
        old(bud).n() >= c_held_op(),
    ensures
        held_wf(*final(t)),
        held_view(*final(t)) == held_view(*old(t)).insert(id, h@),
        seq(*final(t)).len() <= seq(*old(t)).len() + 1,
        old(bud).n() - final(bud).n() <= c_held_op(),
{
    let ghost t0 = *t;
    proof {
        lemma_held_max(t0);
        use_type_invariant(&*h);
    }
    let mut tmp: Held = None;
    std::mem::swap(&mut tmp, t);
    let (lo, old_h, hi) = held_take(tmp, id, Tracked(bud));
    match old_h {
        Some(o) => {
            let o: SecRequest = *o;
            o.discard(Tracked(bud));
        },
        None => {},
    }
    proof {
        lemma_put_len(lo, id, h, hi, 0);
        assert(vstd::math::abs(ht(lo) - ht(hi)) <= 19);
    }
    let ghost hv = h;
    let j = join_b(lo, id, h, hi, Tracked(bud));
    proof {
        reveal(keys_mod);
        lemma_put(lo, id, hv, hi, j, 0);
        assert(keys_mod(j, 0));
        assert(tv(j) == tv(t0).remove(id).insert(id, hv));
        assert(held_view(j) =~= held_view(t0).insert(id, hv@));
        assert(seq(j).len() == seq(lo).len() + seq(hi).len() + 1);
        assert forall|k: u64| #[trigger] tv(j).contains_key(k) implies (*tv(j)[k]).wf() by {
            if k != id {
                assert(tv(t0).contains_key(k));
            }
        }
    }
    byteq::drops::refill(t, j);
}

/// Drops the head held for request stream `id`, if any (charged).
pub fn held_remove(t: &mut Held, id: u64, Tracked(bud): Tracked<&mut Budget>)
    requires
        held_wf(*old(t)),
        old(bud).n() >= c_held_op(),
    ensures
        held_wf(*final(t)),
        held_view(*final(t)) == held_view(*old(t)).remove(id),
        held_bytes(*final(t)) <= held_bytes(*old(t)),
        old(bud).n() - final(bud).n() <= c_held_op(),
{
    let ghost t0 = *t;
    proof {
        lemma_held_max(t0);
    }
    let mut tmp: Held = None;
    std::mem::swap(&mut tmp, t);
    let (lo, old_h, hi) = held_take(tmp, id, Tracked(bud));
    match old_h {
        Some(o) => {
            let o: SecRequest = *o;
            o.discard(Tracked(bud));
        },
        None => {},
    }
    proof {
        reveal(keys_mod);
        lemma_wf_sorted(lo);
        lemma_wf_sorted(hi);
        assert forall|i: int, j: int| 0 <= i < seq(lo).len() && 0 <= j < seq(hi).len() implies #[trigger] seq(lo)[i].0
            < #[trigger] seq(hi)[j].0 by {
            assert(seq(lo)[i].0 < id);
            assert(seq(hi)[j].0 > id);
        }
        lemma_tbl_len(t0, 0);
        vstd::arithmetic::power2::lemma2_to64();
        assert(vstd::math::max(ht(lo) as int, ht(hi) as int) <= 19);
    }
    let j = join2_b(lo, hi, Tracked(bud));
    proof {
        lemma_mview_app(seq(lo), seq(hi));
        assert(forall|i: int| 0 <= i < seq(j).len() ==> (#[trigger] seq(j)[i]).0 % 4 == 0) by {
            assert forall|i: int| 0 <= i < seq(j).len() implies (#[trigger] seq(j)[i]).0 % 4 == 0 by {
                if i < seq(lo).len() {
                    assert(seq(j)[i] == seq(lo)[i]);
                } else {
                    assert(seq(j)[i] == seq(hi)[i - seq(lo).len()]);
                }
            }
        }
        assert(keys_mod(j, 0));
        assert(held_view(j) =~= held_view(t0).remove(id));
        assert(seq(j).len() <= seq(t0).len());
        assert(seq(j).len() * held_one_max() <= seq(t0).len() * held_one_max()) by (nonlinear_arith)
            requires
                seq(j).len() <= seq(t0).len(),
        ;
        assert forall|k: u64| #[trigger] tv(j).contains_key(k) implies (*tv(j)[k]).wf() by {
            assert(tv(t0).contains_key(k));
        }
    }
    byteq::drops::refill(t, j);
}

/// Frees every held head: `c_held_op` each.
pub fn held_free(t: Held, Tracked(bud): Tracked<&mut Budget>)
    requires
        held_wf(t),
        old(bud).n() >= HELD_DROP,
    ensures
        old(bud).n() - final(bud).n() <= HELD_DROP,
{
    let mut t = t;
    let ghost mut k: nat = 0;
    let ghost b0 = bud.n();
    proof {
        lemma_held_values();
    }
    while t.is_some()
        invariant
            byteq::avl::wf(t),
            seq(t).len() + k <= 100,
            H3_MAX_PEER_STREAMS == 100,
            HELD_DROP == 435_800,
            c_held_op() == 4358,
            b0 >= HELD_DROP,
            b0 - bud.n() <= k * 4358,
        ensures
            t is None,
        decreases seq(t).len(),
    {
        proof {
            lemma_ht_512(t);
        }
        let (rest, _id, h) = pop_min_b(t, Tracked(bud));
        proof {
            assert(seq(rest).len() + 1 == seq(t).len()) by {
                assert(seq(t).len() == (seq![(_id, h)] + seq(rest)).len());
            }
            k = k + 1;
        }
        let h: SecRequest = *h;
        h.discard(Tracked(bud));
        t = rest;
    }
    byteq::drops::spent(t);
}

/// The least stream ID held and its head, if any.
pub fn held_first<'a>(t: &'a Held, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(u64, &'a SecRequest)>)
    requires
        held_wf(*t),
        old(bud).n() >= c_held_op(),
    ensures
        (r is Some) == (held_view(*t).dom().len() > 0),
        r matches Some(p) ==> held_view(*t).contains_key(p.0) && held_view(*t)[p.0] == p.1@ && p.1.wf(),
        r matches Some(p) ==> forall|k: u64| #[trigger] held_view(*t).contains_key(k) ==> p.0 <= k,
        old(bud).n() - final(bud).n() <= c_held_op(),
{
    proof {
        lemma_held_max(*t);
        if seq(*t).len() > 0 {
            lemma_wf_sorted(*t);
            lemma_mview_at(seq(*t), 0);
            assert forall|k: u64| #[trigger] held_view(*t).contains_key(k) implies seq(*t)[0].0 <= k by {
                assert(tv(*t).contains_key(k));
                lemma_mview_has(seq(*t), k);
                let i = choose|i: int| 0 <= i < seq(*t).len() && (#[trigger] seq(*t)[i]).0 == k;
                assert(seq(*t)[0].0 <= seq(*t)[i].0);
            }
        }
    }
    match first_b(t, Tracked(bud)) {
        Some((k, h)) => Some((k, &**h)),
        None => None,
    }
}

} // verus!

const _: () = assert!(
    core::mem::size_of::<Node<Box<SecRequest>>>() + core::mem::size_of::<SecRequest>() <= HELD_NODE_BYTES
);
