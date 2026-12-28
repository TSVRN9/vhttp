//! `RouteTable`, `RouteApi`'s implementation (fills QR-1, QR-2; design §9.4): our connection IDs on a
//! three-level `byteq::avl` trie (9b4 F30), the peers' reset tokens on a trie keyed by `crypto::siphash::token_key`
//! (a keyed SipHash of the token, then its words masked by keyed SipHashes, the key drawn at boot: no comparison in an
//! index touches a raw token byte), and the admitted connections with their own CID sets. Every operation is a constant
//! number of trie operations on capped trees, within `x_route_op`; `remove_conn` takes one per entry of the
//! connection. The view is a ghost `SpecTable`: insertion order lives only there (`add_cid` pushes, `remove_conn` is an
//! order-preserving `drop_conn`).
// A plain build erases spec code, so imports only the specs use go unused there.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use super::hdr::*;
use super::inv::*;
use super::key::*;
use super::map::*;
use super::seqs::*;
use super::trie::*;
use crate::api::cost::*;
use crate::api::route::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, m_route_op, m_route_remove, m_vn, sized};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::route_spec;
use crate::cid::LOCAL_CID_LEN;
use crate::codes::*;
use crate::header::*;
use crate::stateless::*;
use byteq::avl::*;
use byteq::budget::{tick, Budget};
use crypto::siphash::token_key;

verus! {

pub struct RouteTable {
    cidx: T3<ConnId>,
    tidx: T3<ConnId>,
    tbc: T3<[u8; 16]>,
    conns: Tree<ConnEntry>,
    nconns: usize,
    ntoks: usize,
    key: [u8; 16],
    v: Ghost<SpecTable>,
}

/// T7: an avl node of the table's, and the table's own fields, at most (rustc checks both, at the end of this file).
pub spec const NODE_BYTES: nat = 64;

pub spec const TABLE_BYTES: nat = 256;

/// The avl nodes of the admitted connections: each one's own and its CID set's.
pub open spec fn conn_nodes(s: Seq<(u64, ConnEntry)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let ConnEntry { cids, n: _ } = s.last().1;
        conn_nodes(s.drop_last()) + 1 + nod3(cids)
    }
}

proof fn lemma_conn_nodes_le(s: Seq<(u64, ConnEntry)>)
    requires
        forall|i: int| 0 <= i < s.len() ==> nod3((#[trigger] s[i]).1.cids) <= 3 * PER_CONN,
    ensures
        conn_nodes(s) <= s.len() * (1 + 3 * PER_CONN),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies nod3((#[trigger] d[i]).1.cids) <= 3 * PER_CONN by {
            assert(d[i] == s[i]);
        }
        lemma_conn_nodes_le(d);
        assert(nod3(s[s.len() - 1].1.cids) <= 3 * PER_CONN);
        assert(d.len() * (1 + 3 * PER_CONN) + (1 + 3 * PER_CONN) == s.len() * (1 + 3 * PER_CONN)) by (nonlinear_arith)
            requires
                d.len() + 1 == s.len(),
        ;
    }
}

/// A connection owns at most `PER_CONN` CIDs (`table_wf`), so its set holds at most three nodes for each.
proof fn lemma_conn_nodes(t: Tree<ConnEntry>, v: SpecTable)
    requires
        table_wf(v),
        conns_ok(t, v.cids, v.conns),
    ensures
        conn_nodes(seq(t)) <= seq(t).len() * (1 + 3 * PER_CONN),
{
    lemma_conns_get(t, v.cids, v.conns, 0);
    assert forall|i: int| 0 <= i < seq(t).len() implies nod3((#[trigger] seq(t)[i]).1.cids) <= 3 * PER_CONN by {
        let (c, e) = seq(t)[i];
        lemma_mget_at(t, i);
        lemma_conns_get(t, v.cids, v.conns, c);
        assert(ok3(e.cids) && cnt3(e.cids) == count_of(v.cids, c)) by {
            reveal(set_ok);
        }
        lemma_nod3(e.cids);
        assert(count_of(v.cids, c) <= PER_CONN);
    }
    lemma_conn_nodes_le(seq(t));
}

/// The fixed charge for a Version Negotiation answer: `parse_long_header`'s two CID copies (at most 255 bytes each)
/// and the reply built at its final length (at most 521 bytes: a zero fill, two copies, four stores). The sum is at
/// most 510 + 521 + 510 + 8 < 2048, so the charge stays (VNB-R1).
pub open spec fn c_vn() -> nat {
    2048
}

/// The most one `apply` takes: two trie insertions or removals, a lookup in each of two tries, a connection update.
pub open spec fn c_apply() -> nat {
    12_000
}

/// What one token drained by `remove_conn` takes: a pop, a removal, the loop's own unit.
pub open spec fn c_tokdrain() -> nat {
    4160
}

/// What one CID drained by `remove_conn` takes.
pub open spec fn c_ciddrain() -> nat {
    4424
}

pub open spec fn pw2(j: nat) -> nat
    decreases j,
{
    if j == 0 {
        1
    } else {
        2 * pw2((j - 1) as nat)
    }
}

proof fn lemma_log2_ge(m: nat, j: nat)
    requires
        m >= pw2(j),
    ensures
        log2(m) >= j,
    decreases j,
{
    if j > 0 {
        assert(pw2(j) >= 2) by {
            lemma_pw2_pos((j - 1) as nat);
        }
        assert(m / 2 >= pw2((j - 1) as nat));
        lemma_log2_ge(m / 2, (j - 1) as nat);
    }
}

proof fn lemma_pw2_pos(j: nat)
    ensures
        pw2(j) >= 1,
    decreases j,
{
    if j > 0 {
        lemma_pw2_pos((j - 1) as nat);
    }
}

/// Every route call's bound is at least the per-call floor.
proof fn lemma_xop_floor(n: nat)
    ensures
        x_route_op(n) >= 106_496,
{
    lemma_conn_cost_values();
    let l = log2(n + 1);
    assert(x_route_op(n) == 1024 * 20 * (2 * l + 2) + 65536);
    assert(1024 * 20 * (2 * l + 2) + 65536 >= 106_496) by (nonlinear_arith)
        requires
            l >= 0,
    ;
}

/// `remove_conn`'s work for a connection with `k` tokens fits its bound: `k <= n`, and `k <= MAX_TOKENS`.
proof fn lemma_remove_budget(n: nat, k: nat)
    requires
        k <= n,
        k <= 816,
    ensures
        77_716 + k * c_tokdrain() <= x_route_remove(n),
{
    lemma_conn_cost_values();
    assert(PER_CONN == 17);
    assert(MAX_TOKENS / MAX_CONNS == 8) by (compute);
    let l = log2(n + 1);
    assert(x_route_op(n) == 1024 * 20 * (2 * l + 2) + 65536);
    assert(x_route_remove(n) == 26 * x_route_op(n));
    if k >= 256 {
        reveal_with_fuel(pw2, 9);
        lemma_log2_ge(n + 1, 8);
        assert(77_716 + k * 4160 <= 26 * (1024 * 20 * (2 * l + 2) + 65536)) by (nonlinear_arith)
            requires
                l >= 8,
                k <= 816,
        ;
    } else {
        assert(77_716 + k * 4160 <= 26 * (1024 * 20 * (2 * l + 2) + 65536)) by (nonlinear_arith)
            requires
                l >= 0,
                k < 256,
        ;
    }
}

// =====================================================================================================================
// `table_wf` across each update
// =====================================================================================================================

proof fn lemma_wf_add(v: SpecTable, k: Seq<u8>, c: ConnId)
    requires
        table_wf(v),
        k.len() <= MAX_CID_LEN,
        find_key(v.cids, k) is None,
        count_of(v.cids, c) < PER_CONN,
        member(v.conns, c) || v.conns.len() < MAX_CONNS,
    ensures
        table_wf(
            SpecTable {
                cids: v.cids.push((k, c)),
                tokens: v.tokens,
                conns: if member(v.conns, c) { v.conns } else { v.conns.push(c) },
            },
        ),
{
    let v2 = SpecTable {
        cids: v.cids.push((k, c)),
        tokens: v.tokens,
        conns: if member(v.conns, c) { v.conns } else { v.conns.push(c) },
    };
    lemma_unique_push(v.cids, (k, c));
    assert(keys_short(v2.cids)) by {
        assert forall|i: int| 0 <= i < v2.cids.len() implies (#[trigger] v2.cids[i]).0.len() <= MAX_CID_LEN by {
            if i < v.cids.len() {
                assert(v2.cids[i] == v.cids[i]);
            }
        }
    }
    assert forall|c2: ConnId| #[trigger] count_of(v2.cids, c2) <= PER_CONN && (count_of(v2.cids, c2) > 0 ==> member(
        v2.conns,
        c2,
    )) by {
        lemma_count_push(v.cids, (k, c), c2);
        lemma_member_push(v.conns, c, c2);
    }
    lemma_len_bound(v2.cids, v2.conns);
    assert(v2.conns.len() * PER_CONN <= MAX_TABLE) by (nonlinear_arith)
        requires
            v2.conns.len() <= MAX_CONNS,
    ;
}

proof fn lemma_wf_cid_remove(v: SpecTable, k: Seq<u8>, i: int)
    requires
        table_wf(v),
        0 <= i < v.cids.len(),
        v.cids[i].0 == k,
        forall|j: int| 0 <= j < i ==> (#[trigger] v.cids[j]).0 != k,
    ensures
        table_wf(SpecTable { cids: v.cids.remove(i), ..v }),
{
    lemma_remove_first(v.cids, k, i);
    lemma_short_remove(v.cids, i);
    assert forall|c2: ConnId| #[trigger] count_of(v.cids.remove(i), c2) <= count_of(v.cids, c2) by {
        lemma_count_remove(v.cids, i, c2);
    }
}

proof fn lemma_wf_tok_push(v: SpecTable, x: Seq<u8>, c: ConnId)
    requires
        table_wf(v),
        find_key(v.tokens, x) is None,
        v.tokens.len() < MAX_TOKENS,
    ensures
        table_wf(SpecTable { tokens: v.tokens.push((x, c)), ..v }),
{
    lemma_unique_push(v.tokens, (x, c));
}

proof fn lemma_wf_tok_remove(v: SpecTable, x: Seq<u8>, i: int)
    requires
        table_wf(v),
        0 <= i < v.tokens.len(),
        v.tokens[i].0 == x,
        forall|j: int| 0 <= j < i ==> (#[trigger] v.tokens[j]).0 != x,
    ensures
        table_wf(SpecTable { tokens: v.tokens.remove(i), ..v }),
{
    lemma_remove_first(v.tokens, x, i);
}

proof fn lemma_wf_drop(v: SpecTable, c: ConnId)
    requires
        table_wf(v),
    ensures
        table_wf(
            SpecTable { cids: drop_conn(v.cids, c), tokens: drop_conn(v.tokens, c), conns: drop_id(v.conns, c) },
        ),
{
    lemma_drop_unique(v.cids, c);
    lemma_drop_unique(v.tokens, c);
    lemma_short_drop(v.cids, c);
    lemma_member_drop(v.conns, c, c);
    let d = drop_conn(v.cids, c);
    let dc = drop_id(v.conns, c);
    assert forall|c2: ConnId| #[trigger] count_of(d, c2) <= PER_CONN && (count_of(d, c2) > 0 ==> member(dc, c2)) by {
        lemma_count_drop(v.cids, c, c2);
        lemma_member_drop(v.conns, c, c2);
    }
}

/// `add_cid_op`'s invariant after the update.
proof fn lemma_add_cid_inv(
    v: SpecTable,
    k: Seq<u8>,
    c: ConnId,
    ci0: T3<ConnId>,
    ci2: T3<ConnId>,
    ct0: Tree<ConnEntry>,
    ct2: Tree<ConnEntry>,
    lo: Tree<ConnEntry>,
    eo0: Option<ConnEntry>,
    hi: Tree<ConnEntry>,
    s0: T3<Ghost<Seq<u8>>>,
    set2: T3<Ghost<Seq<u8>>>,
    gk: Ghost<Seq<u8>>,
    e2g: ConnEntry,
)
    requires
        table_wf(v),
        ids_distinct(v.conns),
        cid_idx(ci0, v.cids),
        conns_ok(ct0, v.cids, v.conns),
        k.len() <= MAX_CID_LEN,
        find_key(v.cids, k) is None,
        count_of(v.cids, c) < PER_CONN,
        member(v.conns, c) || v.conns.len() < MAX_CONNS,
        ok3(ci2),
        cnt3(ci2) == cnt3(ci0) + 1,
        forall|x: u64, y: u64, z: u64| #[trigger] g3(ci2, x, y, z) == if x == enc_cid(k).0 && y == enc_cid(k).1 && z
            == enc_cid(k).2 { Some(c) } else { g3(ci0, x, y, z) },
        small(lo),
        small(hi),
        keys_lt(lo, c),
        keys_gt(hi, c),
        seq(ct0) == seq(lo) + opt(c, eo0) + seq(hi),
        eo0 == mget(ct0, c),
        set_ok(s0, c, v.cids),
        gk@ == k,
        ok3(set2),
        cnt3(set2) == cnt3(s0) + 1,
        forall|x: u64, y: u64, z: u64| #[trigger] g3(set2, x, y, z) == if x == enc_cid(k).0 && y == enc_cid(k).1 && z
            == enc_cid(k).2 { Some(gk) } else { g3(s0, x, y, z) },
        e2g.cids == set2,
        e2g.n == count_of(v.cids, c) + 1,
        small(ct2),
        seq(ct2) == seq(lo) + seq![(c, e2g)] + seq(hi),
    ensures
        ({
            let v2 = SpecTable {
                cids: v.cids.push((k, c)),
                tokens: v.tokens,
                conns: if member(v.conns, c) { v.conns } else { v.conns.push(c) },
            };
            &&& table_wf(v2)
            &&& ids_distinct(v2.conns)
            &&& cid_idx(ci2, v2.cids)
            &&& conns_ok(ct2, v2.cids, v2.conns)
            &&& v2.conns.len() == v.conns.len() + if member(v.conns, c) { 0int } else { 1 }
        }),
{
    let v2 = SpecTable {
        cids: v.cids.push((k, c)),
        tokens: v.tokens,
        conns: if member(v.conns, c) { v.conns } else { v.conns.push(c) },
    };
    lemma_conns_get(ct0, v.cids, v.conns, c);
    lemma_wf_add(v, k, c);
    if !member(v.conns, c) {
        lemma_distinct_push(v.conns, c);
    }
    lemma_cid_push(ci0, ci2, v.cids, k, c);
    lemma_set_push(s0, set2, v.cids, k, gk, c);
    lemma_count_push(v.cids, (k, c), c);
    assert(seq(ct2) =~= seq(lo) + opt(c, Some(e2g)) + seq(hi));
    lemma_put_view(ct0, lo, eo0, hi, c, ct2, Some(e2g));
    assert(eo0 is Some <==> member(v.conns, c));
    assert forall|x2: u64| x2 != c implies #[trigger] member(v2.conns, x2) == member(v.conns, x2) by {
        lemma_member_push(v.conns, c, x2);
    }
    lemma_member_push(v.conns, c, c);
    assert forall|x2: u64| x2 != c implies #[trigger] same_owner(v.cids, v2.cids, x2) by {
        lemma_count_push(v.cids, (k, c), x2);
        assert forall|k2: Seq<u8>| (#[trigger] find_key(v2.cids, k2) == Some(x2)) == (find_key(v.cids, k2) == Some(
            x2,
        )) by {
            lemma_find_push(v.cids, (k, c), k2);
        }
    }
    lemma_conns_step(ct0, ct2, v.cids, v2.cids, v.conns, v2.conns, c, Some(e2g));
}

// =====================================================================================================================
// The table
// =====================================================================================================================

impl RouteTable {
    pub closed spec fn inv(&self) -> bool {
        let v = self.v@;
        &&& table_wf(v)
        &&& ids_distinct(v.conns)
        &&& cid_idx(self.cidx, v.cids)
        &&& tok_idx(self.tidx, self.key@, v.tokens)
        &&& tbc_idx(self.tbc, self.key@, v.tokens)
        &&& conns_ok(self.conns, v.cids, v.conns)
        &&& self.nconns == v.conns.len()
        &&& self.ntoks == v.tokens.len()
    }

    /// The owner of connection ID `d[o..o + n]`.
    fn cid_owner(&self, d: &[u8], o: usize, n: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<ConnId>)
        requires
            self.inv(),
            o + n <= d.len(),
            n <= MAX_CID_LEN,
            old(bud).n() >= c_get3(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r == find_key(self.v@.cids, d@.subrange(o as int, o + n)),
            old(bud).n() - final(bud).n() <= c_get3(),
    {
        let (x, y, z) = enc_cid_at(d, o, n);
        proof {
            lemma_cid_get(self.cidx, self.v@.cids, d@.subrange(o as int, o + n));
        }
        match get3_b(&self.cidx, x, y, z, Tracked(bud)) {
            Some(p) => Some(*p),
            None => None,
        }
    }

    /// The owner of reset token `t` (SipHash under the boot key, then the trie; the SipHash is a CT root).
    fn tok_owner(&self, t: &[u8; 16], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<ConnId>)
        requires
            self.inv(),
            old(bud).n() >= c_get3(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r == find_key(self.v@.tokens, t@),
            old(bud).n() - final(bud).n() <= c_get3(),
    {
        let (h, a, b) = token_key(&self.key, t);
        proof {
            lemma_tok_get(self.tidx, self.key@, self.v@.tokens, t@);
        }
        match get3_b(&self.tidx, h, a, b, Tracked(bud)) {
            Some(p) => Some(*p),
            None => None,
        }
    }

    /// Rule 1 of `rfc_route`: the connection the header's DCID names.
    fn hdr_owner(&self, d: &[u8], h: &Option<(Kind, usize, usize)>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<
        ConnId,
    >)
        requires
            self.inv(),
            classified(d@, *h),
            old(bud).n() >= c_get3(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r == header_owner(rfc_header(d@, LOCAL_CID_LEN as nat), self.v@),
            old(bud).n() - final(bud).n() <= c_get3(),
    {
        match h {
            Some((Kind::Long(_), o, n)) => self.cid_owner(d, *o, *n, Tracked(bud)),
            Some((Kind::Short, o, n)) => self.cid_owner(d, *o, *n, Tracked(bud)),
            _ => None,
        }
    }

    /// Rule 2: the connection whose reset token ends `d`.
    fn reset_part(&self, d: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<ConnId>)
        requires
            self.inv(),
            old(bud).n() >= c_get3(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            r == reset_of(d@, self.v@),
            old(bud).n() - final(bud).n() <= c_get3(),
    {
        if d.len() < MIN_SHORT_PACKET {
            return None;
        }
        let tail = tail16(d);
        self.tok_owner(&tail, Tracked(bud))
    }

    /// Rule 3: an Initial that may open a connection.
    fn opens_part(&self, d: &[u8], h: &Option<(Kind, usize, usize)>) -> (r: bool)
        requires
            self.inv(),
            classified(d@, *h),
        ensures
            r == opens_connection(d@, rfc_header(d@, LOCAL_CID_LEN as nat)),
    {
        match h {
            Some((Kind::Long(LongType::Initial), _, n)) => d.len() >= MIN_INITIAL_DATAGRAM && 8 <= *n,
            _ => false,
        }
    }

    fn add_cid_op(&mut self, c: ConnId, k: &Vec<u8>, Tracked(bud): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).inv(),
            old(bud).n() >= c_apply(),
        ensures
            final(bud).asked() <= old(bud).asked() + z_ins3::<ConnId>() + z_ins3::<Ghost<Seq<u8>>>() + node_bytes::<ConnEntry>(),
            final(self).inv(),
            add_cid(old(self).v@, final(self).v@, c, k@, ok),
            old(bud).n() - final(bud).n() <= c_apply(),
    {
        let ghost v = self.v@;
        if k.len() > MAX_CID_LEN {
            return false;
        }
        let ks = k.as_slice();
        proof {
            assert(ks@.subrange(0, ks@.len() as int) =~= k@);
        }
        let (x, y, z) = enc_cid_at(ks, 0, ks.len());
        proof {
            lemma_cid_get(self.cidx, v.cids, k@);
        }
        if get3_b(&self.cidx, x, y, z, Tracked(bud)).is_some() {
            return false;
        }
        proof {
            lemma_conns_get(self.conns, v.cids, v.conns, c);
        }
        let en: Option<usize> = match m_get_b(&self.conns, c, Tracked(bud)) {
            Some(e) => Some(e.n),
            None => None,
        };
        proof {
            lemma_conns_get(self.conns, v.cids, v.conns, c);
            if en is None {
                assert(count_of(v.cids, c) == 0);
            }
        }
        match en {
            Some(n) => {
                if n >= PER_CONN {
                    return false;
                }
            },
            None => {
                if self.nconns >= MAX_CONNS {
                    return false;
                }
            },
        }
        proof {
            lemma_cid_get(self.cidx, v.cids, k@);
        }
        self.add_cid_commit(c, k, x, y, z, en.is_some(), Tracked(bud));
        true
    }

    /// `add_cid_op`'s update, once every check passed.
    fn add_cid_commit(
        &mut self,
        c: ConnId,
        k: &Vec<u8>,
        x: u64,
        y: u64,
        z: u64,
        admitted: bool,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).inv(),
            k@.len() <= MAX_CID_LEN,
            (x, y, z) == enc_cid(k@),
            find_key(old(self).v@.cids, k@) is None,
            count_of(old(self).v@.cids, c) < PER_CONN,
            member(old(self).v@.conns, c) || old(self).v@.conns.len() < MAX_CONNS,
            admitted == member(old(self).v@.conns, c),
            old(bud).n() >= 7800,
        ensures
            final(bud).asked() <= old(bud).asked() + z_ins3::<ConnId>() + z_ins3::<Ghost<Seq<u8>>>() + node_bytes::<ConnEntry>(),
            final(self).inv(),
            final(self).v@ == (SpecTable {
                cids: old(self).v@.cids.push((k@, c)),
                tokens: old(self).v@.tokens,
                conns: if admitted { old(self).v@.conns } else { old(self).v@.conns.push(c) },
            }),
            old(bud).n() - final(bud).n() <= 7800,
    {
        let ghost v = self.v@;
        proof {
            lemma_cid_get(self.cidx, v.cids, k@);
            lemma_conns_get(self.conns, v.cids, v.conns, c);
            assert(count_of(v.cids, c) > 0 ==> member(v.conns, c));
        }
        let mut ci: T3<ConnId> = None;
        core::mem::swap(&mut self.cidx, &mut ci);
        let ghost ci0 = ci;
        let ci2 = ins3_b(ci, x, y, z, c, Tracked(bud));
        self.cidx = ci2;
        let mut ct: Tree<ConnEntry> = None;
        core::mem::swap(&mut self.conns, &mut ct);
        let ghost ct0 = ct;
        let (lo, eo, hi) = m_take_b(ct, c, Tracked(bud));
        let ghost eo0 = eo;
        let (set0, n0) = match eo {
            Some(e) => (e.cids, e.n),
            None => (None, 0),
        };
        let ghost s0 = set0;
        proof {
            if eo0 is None {
                lemma_set_empty(c, v.cids);
            }
            lemma_conns_get(ct0, v.cids, v.conns, c);
            assert(set_ok(s0, c, v.cids));
            assert(n0 == count_of(v.cids, c));
            lemma_set_get(s0, c, v.cids, k@);
            lemma_cid_get(ci0, v.cids, k@);
        }
        let gk: Ghost<Seq<u8>> = Ghost(k@);
        let set2 = ins3_b(set0, x, y, z, gk, Tracked(bud));
        let e2 = ConnEntry { cids: set2, n: n0 + 1 };
        let ghost e2g = e2;
        let ct2 = m_put_b(lo, c, e2, hi, Tracked(bud));
        self.conns = ct2;
        if !admitted {
            self.nconns = self.nconns + 1;
        }
        let ghost v2 = SpecTable {
            cids: v.cids.push((k@, c)),
            tokens: v.tokens,
            conns: if member(v.conns, c) { v.conns } else { v.conns.push(c) },
        };
        self.v = Ghost(v2);
        proof {
            lemma_add_cid_inv(v, k@, c, ci0, ci2, ct0, ct2, lo, eo0, hi, s0, set2, gk, e2g);
        }
    }

    fn rem_cid_op(&mut self, c: ConnId, k: &Vec<u8>, Tracked(bud): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).inv(),
            old(bud).n() >= c_apply(),
        ensures
            final(bud).asked() <= old(bud).asked() + z_rem3::<ConnId>() + z_rem3::<Ghost<Seq<u8>>>() + node_bytes::<ConnEntry>(),
            final(self).inv(),
            final(self).v@.conns == old(self).v@.conns,
            final(self).v@.tokens == old(self).v@.tokens,
            list_update(old(self).v@.cids, final(self).v@.cids, c, k@, false, MAX_TABLE as nat, ok),
            old(bud).n() - final(bud).n() <= c_apply(),
    {
        let ghost v = self.v@;
        if k.len() > MAX_CID_LEN {
            proof {
                if find_key(v.cids, k@) is Some {
                    lemma_owned_short(v.cids, k@);
                }
            }
            return false;
        }
        let ks = k.as_slice();
        proof {
            assert(ks@.subrange(0, ks@.len() as int) =~= k@);
        }
        let (x, y, z) = enc_cid_at(ks, 0, ks.len());
        proof {
            lemma_cid_get(self.cidx, v.cids, k@);
        }
        let owner = match get3_b(&self.cidx, x, y, z, Tracked(bud)) {
            Some(p) => *p,
            None => return false,
        };
        if owner != c {
            return false;
        }
        let ghost i = find_index(v.cids, k@);
        let mut ci: T3<ConnId> = None;
        core::mem::swap(&mut self.cidx, &mut ci);
        let ghost ci0 = ci;
        let (ci2, _r) = rem3_b(ci, x, y, z, Tracked(bud));
        self.cidx = ci2;
        let mut ct: Tree<ConnEntry> = None;
        core::mem::swap(&mut self.conns, &mut ct);
        let ghost ct0 = ct;
        proof {
            lemma_owned_count(v.cids, k@, c);
            lemma_conns_get(ct0, v.cids, v.conns, c);
        }
        let (lo, eo, hi) = m_take_b(ct, c, Tracked(bud));
        let ghost eo0 = eo;
        let e = match eo {
            Some(e) => e,
            None => {
                proof {
                    assert(false);
                }
                return false;
            },
        };
        let ghost s0 = e.cids;
        proof {
            assert(set_ok(s0, c, v.cids));
            lemma_set_get(s0, c, v.cids, k@);
            lemma_cid_get(ci0, v.cids, k@);
        }
        let (set2, _g) = rem3_b(e.cids, x, y, z, Tracked(bud));
        let e2 = ConnEntry { cids: set2, n: e.n - 1 };
        let ghost e2g = e2;
        let ct2 = m_put_b(lo, c, e2, hi, Tracked(bud));
        self.conns = ct2;
        let ghost v2 = SpecTable { cids: v.cids.remove(i), ..v };
        self.v = Ghost(v2);
        proof {
            lemma_remove_first(v.cids, k@, i);
            lemma_wf_cid_remove(v, k@, i);
            lemma_cid_remove(ci0, ci2, v.cids, k@, i);
            lemma_set_remove(s0, set2, v.cids, k@, c, i);
            lemma_count_remove(v.cids, i, c);
            assert(seq(ct2) =~= seq(lo) + opt(c, Some(e2g)) + seq(hi));
            lemma_put_view(ct0, lo, eo0, hi, c, ct2, Some(e2g));
            assert forall|x2: u64| x2 != c implies #[trigger] same_owner(v.cids, v2.cids, x2) by {
                lemma_count_remove(v.cids, i, x2);
                assert forall|k2: Seq<u8>| (#[trigger] find_key(v2.cids, k2) == Some(x2)) == (find_key(v.cids, k2)
                    == Some(x2)) by {}
            }
            lemma_conns_step(ct0, ct2, v.cids, v2.cids, v.conns, v.conns, c, Some(e2g));
        }
        true
    }

    #[verifier::spinoff_prover]
    fn add_tok_op(&mut self, c: ConnId, t: &[u8; 16], Tracked(bud): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).inv(),
            old(bud).n() >= c_apply(),
        ensures
            final(bud).asked() <= old(bud).asked() + z_ins3::<ConnId>() + z_ins3::<[u8; 16]>(),
            final(self).inv(),
            final(self).v@.conns == old(self).v@.conns,
            final(self).v@.cids == old(self).v@.cids,
            list_update(old(self).v@.tokens, final(self).v@.tokens, c, t@, true, MAX_TOKENS as nat, ok),
            old(bud).n() - final(bud).n() <= c_apply(),
    {
        let ghost v = self.v@;
        if self.ntoks >= MAX_TOKENS {
            return false;
        }
        let (h, a, b) = token_key(&self.key, t);
        proof {
            lemma_tok_get(self.tidx, self.key@, v.tokens, t@);
        }
        if get3_b(&self.tidx, h, a, b, Tracked(bud)).is_some() {
            return false;
        }
        let mut ti: T3<ConnId> = None;
        core::mem::swap(&mut self.tidx, &mut ti);
        let ghost ti0 = ti;
        let ti2 = ins3_b(ti, h, a, b, c, Tracked(bud));
        self.tidx = ti2;
        let mut tb: T3<[u8; 16]> = None;
        core::mem::swap(&mut self.tbc, &mut tb);
        let ghost tb0 = tb;
        proof {
            lemma_tbc_get(tb0, self.key@, v.tokens, c, t@);
        }
        let tb2 = ins3_b(tb, c, a, b, *t, Tracked(bud));
        self.tbc = tb2;
        self.ntoks = self.ntoks + 1;
        let ghost v2 = SpecTable { tokens: v.tokens.push((t@, c)), ..v };
        self.v = Ghost(v2);
        proof {
            lemma_wf_tok_push(v, t@, c);
            lemma_tok_push(ti0, ti2, self.key@, v.tokens, t@, c);
            lemma_tbc_push(tb0, tb2, self.key@, v.tokens, *t, c);
        }
        true
    }

    #[verifier::spinoff_prover]
    fn rem_tok_op(&mut self, c: ConnId, t: &[u8; 16], Tracked(bud): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).inv(),
            old(bud).n() >= c_apply(),
        ensures
            final(bud).asked() <= old(bud).asked() + z_rem3::<ConnId>() + z_rem3::<[u8; 16]>(),
            final(self).inv(),
            final(self).v@.conns == old(self).v@.conns,
            final(self).v@.cids == old(self).v@.cids,
            list_update(old(self).v@.tokens, final(self).v@.tokens, c, t@, false, MAX_TOKENS as nat, ok),
            old(bud).n() - final(bud).n() <= c_apply(),
    {
        let ghost v = self.v@;
        let (h, a, b) = token_key(&self.key, t);
        proof {
            lemma_tok_get(self.tidx, self.key@, v.tokens, t@);
        }
        let owner = match get3_b(&self.tidx, h, a, b, Tracked(bud)) {
            Some(p) => *p,
            None => return false,
        };
        if owner != c {
            return false;
        }
        let ghost i = find_index(v.tokens, t@);
        let mut ti: T3<ConnId> = None;
        core::mem::swap(&mut self.tidx, &mut ti);
        let ghost ti0 = ti;
        let (ti2, _r) = rem3_b(ti, h, a, b, Tracked(bud));
        self.tidx = ti2;
        let mut tb: T3<[u8; 16]> = None;
        core::mem::swap(&mut self.tbc, &mut tb);
        let ghost tb0 = tb;
        proof {
            lemma_tbc_get(tb0, self.key@, v.tokens, c, t@);
        }
        let (tb2, _s) = rem3_b(tb, c, a, b, Tracked(bud));
        self.tbc = tb2;
        self.ntoks = self.ntoks - 1;
        let ghost v2 = SpecTable { tokens: v.tokens.remove(i), ..v };
        self.v = Ghost(v2);
        proof {
            lemma_remove_first(v.tokens, t@, i);
            lemma_wf_tok_remove(v, t@, i);
            lemma_tok_remove(ti0, ti2, self.key@, v.tokens, t@, i);
            lemma_tbc_remove(tb0, tb2, self.key@, v.tokens, t@, c, i);
        }
        true
    }
}

/// Rules 3 to 5 of `rfc_route`, for a datagram that names no connection by ID or by a token that counts for it: the
/// table is not looked at (`rfc_past_token`).
pub fn past_token(d: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Route)
    requires
        old(bud).n() >= x_route_op(0),
    ensures
        r@ == rfc_past_token(d@),
        old(bud).n() - final(bud).n() <= 16 + c_vn(),
        final(bud).asked() <= old(bud).asked() + (if r is VersionNegotiation { m_vn() } else { 0 }),
{
    proof {
        lemma_xop_floor(0);
    }
    let (h, Ghost(w)) = classify(d);
    tick(Tracked(bud), 16);
    assert(w <= 16);
    let opens = match &h {
        Some((Kind::Long(LongType::Initial), _, n)) => d.len() >= MIN_INITIAL_DATAGRAM && 8 <= *n,
        _ => false,
    };
    if opens {
        return Route::NewInitial;
    }
    match vn_part(d, &h, Tracked(bud)) {
        Some(vn) => Route::VersionNegotiation(vn),
        None => Route::Drop,
    }
}

/// The last 16 bytes of `d`.
fn tail16(d: &[u8]) -> (r: [u8; 16])
    requires
        d.len() >= 16,
    ensures
        r@ == d@.subrange(d@.len() - RESET_TOKEN_LEN, d@.len() as int),
{
    let l = d.len();
    let r: [u8; 16] = [
        d[l - 16],
        d[l - 15],
        d[l - 14],
        d[l - 13],
        d[l - 12],
        d[l - 11],
        d[l - 10],
        d[l - 9],
        d[l - 8],
        d[l - 7],
        d[l - 6],
        d[l - 5],
        d[l - 4],
        d[l - 3],
        d[l - 2],
        d[l - 1],
    ];
    assert(r@ =~= d@.subrange(d@.len() - RESET_TOKEN_LEN, d@.len() as int));
    r
}

/// Rule 4: the Version Negotiation answer to an unsupported version, at the fixed charge `c_vn()`.
fn vn_part(d: &[u8], h: &Option<(Kind, usize, usize)>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<Vec<u8>>)
    requires
        classified(d@, *h),
        old(bud).n() >= c_vn(),
    ensures
        final(bud).asked() <= old(bud).asked() + (if r is Some { m_vn() } else { 0 }),
        r is Some <==> (rfc_header(d@, LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })
            && rfc_version_negotiation(d@) is Some),
        r matches Some(v) ==> rfc_version_negotiation(d@) == Some(v@),
        old(bud).n() - final(bud).n() <= c_vn(),
{
    match h {
        Some((Kind::Unsupported, _, _)) => {
            tick(Tracked(bud), 2048);
            let (r, Ghost(w)) = version_negotiation(d);
            proof {
                bud.ask(if w == 0 { 0 } else { m_vn() });
            }
            assert(w <= 2048);
            r
        },
        _ => None,
    }
}

/// The nodes one token drained makes, and one CID.
pub open spec fn z_tokdrain() -> nat {
    z_rem2::<[u8; 16]>() + z_rem3::<ConnId>()
}

pub open spec fn z_ciddrain() -> nat {
    z_rem3::<Ghost<Seq<u8>>>() + z_rem3::<ConnId>()
}

/// The table's nodes at the size `mem_len` charges, each checked by rustc at the end of this file.
pub open spec fn nodes_sized() -> bool {
    &&& node_bytes::<ConnId>() <= NODE_BYTES
    &&& node_bytes::<Tree<ConnId>>() <= NODE_BYTES
    &&& node_bytes::<T2<ConnId>>() <= NODE_BYTES
    &&& node_bytes::<[u8; 16]>() <= NODE_BYTES
    &&& node_bytes::<Tree<[u8; 16]>>() <= NODE_BYTES
    &&& node_bytes::<T2<[u8; 16]>>() <= NODE_BYTES
    &&& node_bytes::<Ghost<Seq<u8>>>() <= NODE_BYTES
    &&& node_bytes::<Tree<Ghost<Seq<u8>>>>() <= NODE_BYTES
    &&& node_bytes::<T2<Ghost<Seq<u8>>>>() <= NODE_BYTES
    &&& node_bytes::<ConnEntry>() <= NODE_BYTES
}

pub fn x_nodes_sized() -> (r: bool)
    ensures
        r == nodes_sized(),
{
    x_node_bytes::<ConnId>() <= 64
        && x_node_bytes::<Tree<ConnId>>() <= 64
        && x_node_bytes::<T2<ConnId>>() <= 64
        && x_node_bytes::<[u8; 16]>() <= 64
        && x_node_bytes::<Tree<[u8; 16]>>() <= 64
        && x_node_bytes::<T2<[u8; 16]>>() <= 64
        && x_node_bytes::<Ghost<Seq<u8>>>() <= 64
        && x_node_bytes::<Tree<Ghost<Seq<u8>>>>() <= 64
        && x_node_bytes::<T2<Ghost<Seq<u8>>>>() <= 64
        && x_node_bytes::<ConnEntry>() <= 64
}

/// What a removal asks for, within its cap: every token and CID the table can hold for one connection.
proof fn lemma_remove_ask(t: nat, c: nat)
    requires
        nodes_sized(),
        t <= MAX_TOKENS,
        c <= PER_CONN,
    ensures
        t * z_tokdrain() + c * z_ciddrain() <= m_route_remove(),
{
    assert(t * z_tokdrain() <= 816 * 192) by (nonlinear_arith)
        requires
            t <= 816,
            z_tokdrain() <= 192,
    ;
    assert(c * z_ciddrain() <= 17 * 256) by (nonlinear_arith)
        requires
            c <= 17,
            z_ciddrain() <= 256,
    ;
}

/// Drains connection `c`'s tokens (`inner`, taken out of `tbc`) from the SipHash-keyed index; returns their number.
#[verifier::spinoff_prover]
fn drain_toks(
    ti: T3<ConnId>,
    inner: T2<[u8; 16]>,
    key: &[u8; 16],
    Ghost(c): Ghost<ConnId>,
    Ghost(s0): Ghost<Seq<(Seq<u8>, ConnId)>>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: (T3<ConnId>, usize))
    requires
        tok_idx(ti, key@, s0),
        keys_unique(s0),
        s0.len() <= MAX_TOKENS,
        ok2(inner),
        cnt2(inner) == count_of(s0, c),
        forall|a: u64, b: u64| #[trigger]
            g2(inner, a, b) matches Some(arr) ==> tkey(key@, arr@).1 == a && tkey(key@, arr@).2 == b && find_key(s0, arr@) == Some(c),
        old(bud).n() >= count_of(s0, c) * c_tokdrain(),
    ensures
        final(bud).asked() <= old(bud).asked() + count_of(s0, c) * z_tokdrain(),
        tok_idx(r.0, key@, drop_conn(s0, c)),
        r.1 == count_of(s0, c),
        old(bud).n() - final(bud).n() <= count_of(s0, c) * c_tokdrain(),
{
    let mut ti = ti;
    let mut inner = inner;
    let mut n: usize = 0;
    let ghost mut s = s0;
    let ghost b0 = bud.n();
    let ghost k0 = count_of(s0, c);
    proof {
        lemma_count_le(s0, c);
    }
    while inner.is_some()
        invariant
            bud.asked() <= old(bud).asked() + n * z_tokdrain(),
            tok_idx(ti, key@, s),
            keys_unique(s),
            ok2(inner),
            cnt2(inner) == count_of(s, c),
            forall|a: u64, b: u64| #[trigger]
                g2(inner, a, b) matches Some(arr) ==> tkey(key@, arr@).1 == a && tkey(key@, arr@).2 == b && find_key(s, arr@) == Some(c),
            drop_conn(s, c) == drop_conn(s0, c),
            k0 == count_of(s0, c),
            k0 <= MAX_TOKENS,
            n + count_of(s, c) == k0,
            b0 - bud.n() <= n * c_tokdrain(),
            b0 >= k0 * c_tokdrain(),
        decreases cnt2(inner),
    {
        proof {
            lemma_ok2_none(inner);
            assert(bud.n() >= c_tokdrain()) by (nonlinear_arith)
                requires
                    b0 - bud.n() <= n * c_tokdrain(),
                    b0 >= k0 * c_tokdrain(),
                    n + 1 <= k0,
            ;
        }
        tick(Tracked(bud), 1);
        let ghost in0 = inner;
        let ghost ti0 = ti;
        let (in2, a, b, arr) = pop2_b(inner, Tracked(bud));
        let (h, _a, _b) = token_key(key, &arr);
        proof {
            lemma_tok_get(ti0, key@, s, arr@);
        }
        let (ti2, _r) = rem3_b(ti, h, a, b, Tracked(bud));
        let ghost i = find_index(s, arr@);
        let ghost s2 = s.remove(i);
        proof {
            lemma_remove_first(s, arr@, i);
            lemma_tok_remove(ti0, ti2, key@, s, arr@, i);
            lemma_drop_remove(s, i, c);
            lemma_count_remove(s, i, c);
            assert forall|a2: u64, b2: u64| #[trigger]
                g2(in2, a2, b2) matches Some(arr2) ==> tkey(key@, arr2@).1 == a2 && tkey(key@, arr2@).2 == b2 && find_key(s2, arr2@) == Some(
                c,
            ) by {
                if let Some(arr2) = g2(in2, a2, b2) {
                    assert(g2(in0, a2, b2) == Some(arr2));
                    if arr2@ == arr@ {
                        assert(a2 == a && b2 == b);
                    }
                }
            }
            assert((n + 1) * c_tokdrain() == n * c_tokdrain() + c_tokdrain()) by (nonlinear_arith);
            assert((n + 1) * z_tokdrain() == n * z_tokdrain() + z_tokdrain()) by (nonlinear_arith);
        }
        ti = ti2;
        inner = in2;
        n = n + 1;
        proof {
            s = s2;
        }
    }
    proof {
        lemma_ok2_none(inner);
        lemma_drop_zero(s, c);
    }
    (ti, n)
}

/// Drains connection `c`'s CIDs (its set `set`) from the CID index.
// The popped key's ghost bytes are read only by the proof.
#[allow(unused_variables)]
fn drain_cids(
    ci: T3<ConnId>,
    set: T3<Ghost<Seq<u8>>>,
    Ghost(c): Ghost<ConnId>,
    Ghost(s0): Ghost<Seq<(Seq<u8>, ConnId)>>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: T3<ConnId>)
    requires
        cid_idx(ci, s0),
        keys_unique(s0),
        set_ok(set, c, s0),
        count_of(s0, c) <= PER_CONN,
        old(bud).n() >= count_of(s0, c) * c_ciddrain(),
    ensures
        final(bud).asked() <= old(bud).asked() + count_of(s0, c) * z_ciddrain(),
        cid_idx(r, drop_conn(s0, c)),
        old(bud).n() - final(bud).n() <= count_of(s0, c) * c_ciddrain(),
{
    let mut ci = ci;
    let mut set = set;
    let ghost mut s = s0;
    let ghost b0 = bud.n();
    let ghost k0 = count_of(s0, c);
    let ghost mut n: nat = 0;
    while set.is_some()
        invariant
            bud.asked() <= old(bud).asked() + n * z_ciddrain(),
            cid_idx(ci, s),
            keys_unique(s),
            set_ok(set, c, s),
            drop_conn(s, c) == drop_conn(s0, c),
            k0 == count_of(s0, c),
            k0 <= PER_CONN,
            n + count_of(s, c) == k0,
            b0 - bud.n() <= n * c_ciddrain(),
            b0 >= k0 * c_ciddrain(),
        decreases cnt3(set),
    {
        proof {
            lemma_set_get(set, c, s, Seq::empty());
            lemma_ok3_small(set);
            lemma_tot3_bounds(seq(set));
            assert(bud.n() >= c_ciddrain()) by (nonlinear_arith)
                requires
                    b0 - bud.n() <= n * c_ciddrain(),
                    b0 >= k0 * c_ciddrain(),
                    n + 1 <= k0,
            ;
        }
        tick(Tracked(bud), 1);
        let ghost set0 = set;
        let ghost ci0 = ci;
        let (set2, x, y, z, g) = pop3_b(set, Tracked(bud));
        proof {
            lemma_set_sound(set0, c, s, x, y, z);
            lemma_cid_get(ci0, s, g@);
        }
        let (ci2, _r) = rem3_b(ci, x, y, z, Tracked(bud));
        let ghost i = find_index(s, g@);
        let ghost s2 = s.remove(i);
        proof {
            lemma_remove_first(s, g@, i);
            lemma_cid_remove(ci0, ci2, s, g@, i);
            lemma_set_remove(set0, set2, s, g@, c, i);
            lemma_drop_remove(s, i, c);
            lemma_count_remove(s, i, c);
            assert((n + 1) * c_ciddrain() == n * c_ciddrain() + c_ciddrain()) by (nonlinear_arith);
            assert((n + 1) * z_ciddrain() == n * z_ciddrain() + z_ciddrain()) by (nonlinear_arith);
        }
        ci = ci2;
        set = set2;
        proof {
            s = s2;
            n = n + 1;
        }
    }
    proof {
        lemma_set_get(set, c, s, Seq::empty());
        lemma_ok3_small(set);
        assert(seq(set) =~= Seq::<(u64, T2<Ghost<Seq<u8>>>)>::empty());
        lemma_drop_zero(s, c);
    }
    ci
}

/// `tbc` without connection `c`'s tokens.
#[verifier::spinoff_prover]
proof fn lemma_tbc_take(
    t: T3<[u8; 16]>,
    t2: T3<[u8; 16]>,
    inner: T2<[u8; 16]>,
    key: Seq<u8>,
    s: Seq<(Seq<u8>, ConnId)>,
    c: ConnId,
)
    requires
        tbc_idx(t, key, s),
        keys_unique(s),
        ok3(t2),
        cnt2(inner) == c3at(t, c),
        cnt3(t2) + cnt2(inner) == cnt3(t),
        forall|y: u64, z: u64| #[trigger] g2(inner, y, z) == g3(t, c, y, z),
        forall|x: u64, y: u64, z: u64| #[trigger] g3(t2, x, y, z) == if x == c { None } else { g3(t, x, y, z) },
        forall|x: u64| #[trigger] c3at(t2, x) == if x == c { 0 } else { c3at(t, x) },
    ensures
        tbc_idx(t2, key, drop_conn(s, c)),
        cnt2(inner) == count_of(s, c),
        forall|a: u64, b: u64| #[trigger]
            g2(inner, a, b) matches Some(arr) ==> tkey(key, arr@).1 == a && tkey(key, arr@).2 == b && find_key(s, arr@) == Some(c),
{
    reveal(tbc_idx);
    let d = drop_conn(s, c);
    lemma_count_drop(s, c, c);
    assert forall|c2: u64, a: u64, b: u64| #[trigger]
        g3(t2, c2, a, b) matches Some(arr) ==> tkey(key, arr@).1 == a && tkey(key, arr@).2 == b && find_key(d, arr@) == Some(c2) by {
        if let Some(arr) = g3(t2, c2, a, b) {
            assert(g3(t, c2, a, b) == Some(arr));
            lemma_drop_find(s, c, arr@);
        }
    }
    assert forall|c2: u64, x: Seq<u8>| x.len() == 16 && find_key(d, x) == Some(c2) implies #[trigger] gb(t2, key, c2, x) is Some by {
        lemma_drop_find(s, c, x);
        assert(gb(t, key, c2, x) is Some);
    }
    assert forall|c2: u64| #[trigger] c3at(t2, c2) == count_of(d, c2) by {
        lemma_count_drop(s, c, c2);
        assert(c3at(t, c2) == count_of(s, c2));
    }
    assert forall|a: u64, b: u64| #[trigger]
        g2(inner, a, b) matches Some(arr) ==> tkey(key, arr@).1 == a && tkey(key, arr@).2 == b && find_key(s, arr@) == Some(c) by {
        if let Some(arr) = g2(inner, a, b) {
            assert(g3(t, c, a, b) == Some(arr));
        }
    }
}

impl RouteApi for RouteTable {
    closed spec fn view(&self) -> SpecTable {
        self.v@
    }

    closed spec fn wf(&self) -> bool {
        self.inv()
    }

    /// The bytes held, a term per field (no `..`): the three tries' nodes, each admitted connection's node and its CID
    /// set's, and the struct itself; the sizes are checked by rustc (the `const` asserts below).
    closed spec fn mem_len(&self) -> nat {
        let RouteTable { cidx, tidx, tbc, conns, nconns: _, ntoks: _, key: _, v: _ } = *self;
        NODE_BYTES * (nod3(cidx) + nod3(tidx) + nod3(tbc) + conn_nodes(seq(conns))) + TABLE_BYTES
    }

    open spec fn capped() -> bool {
        sized()
    }

    proof fn lemma_capped() {
    }

    proof fn lemma_wf(&self) {
        lemma_conn_cost_values();
        let v = self.v@;
        lemma_cid_get(self.cidx, v.cids, Seq::empty());
        lemma_tok_get(self.tidx, self.key@, v.tokens, Seq::empty());
        lemma_tbc_get(self.tbc, self.key@, v.tokens, 0, Seq::empty());
        lemma_conns_get(self.conns, v.cids, v.conns, 0);
        lemma_nod3(self.cidx);
        lemma_nod3(self.tidx);
        lemma_nod3(self.tbc);
        lemma_conn_nodes(self.conns, v);
        // The nodes at the caps: 3 * 1734 + 6 * 816 + 102 * 52 = 15,402, 64 bytes each.
        let c = seq(self.conns).len();
        assert(c * (1 + 3 * PER_CONN) <= 102 * 52) by (nonlinear_arith)
            requires
                c <= 102,
                PER_CONN == 17,
        ;
        assert(self.mem_len() <= 64 * 15_402 + TABLE_BYTES);
    }

    fn new(key: &[u8; 16], Tracked(b): Tracked<&mut Budget>) -> (r: Self) {
        let r = RouteTable {
            cidx: None,
            tidx: None,
            tbc: None,
            conns: None,
            nconns: 0,
            ntoks: 0,
            key: *key,
            v: Ghost(route_empty()),
        };
        proof {
            reveal(cid_idx);
            reveal(tok_idx);
            reveal(tbc_idx);
            reveal(conns_ok);
            let e = route_empty();
            lemma_ok3_empty::<ConnId>();
            lemma_ok3_empty::<[u8; 16]>();
            assert(keys_unique(e.cids));
            assert(keys_unique(e.tokens));
            assert forall|c2: ConnId| #[trigger] count_of(e.cids, c2) <= PER_CONN && (count_of(e.cids, c2) > 0
                ==> member(e.conns, c2)) by {}
            assert(ids_distinct(e.conns));
            assert(seq(r.conns) =~= Seq::<(u64, ConnEntry)>::empty());
            assert forall|c: u64| #[trigger] mget(r.conns, c) is Some <==> member(e.conns, c) by {
                lemma_mget_none::<ConnEntry>(c);
            }
            assert forall|c: u64| #[trigger] mget(r.conns, c) matches Some(en) ==> en.n == count_of(e.cids, c) && set_ok(
                en.cids,
                c,
                e.cids,
            ) by {
                lemma_mget_none::<ConnEntry>(c);
            }
        }
        r
    }

    fn lookup(&self, d: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Route) {
        proof {
            lemma_xop_floor(route_size(self.v@));
        }
        let (h, Ghost(w)) = classify(d);
        tick(Tracked(b), 16);
        assert(w <= 16);
        if let Some(c) = self.hdr_owner(d, &h, Tracked(b)) {
            return Route::Existing(c);
        }
        if let Some(c) = self.reset_part(d, Tracked(b)) {
            return Route::Reset(c);
        }
        if self.opens_part(d, &h) {
            return Route::NewInitial;
        }
        match vn_part(d, &h, Tracked(b)) {
            Some(vn) => Route::VersionNegotiation(vn),
            None => Route::Drop,
        }
    }

    fn apply(&mut self, id: ConnId, u: &CidUpdate, Tracked(b): Tracked<&mut Budget>) -> (ok: bool) {
        proof {
            lemma_xop_floor(route_size(self.v@));
            if sized() {
                lemma_sized();
            }
        }
        match u {
            CidUpdate::Add(k) => self.add_cid_op(id, k, Tracked(b)),
            CidUpdate::Remove(k) => self.rem_cid_op(id, k, Tracked(b)),
            CidUpdate::AddToken(t) => self.add_tok_op(id, t, Tracked(b)),
            CidUpdate::RemoveToken(t) => self.rem_tok_op(id, t, Tracked(b)),
        }
    }

    fn remove_conn(&mut self, id: ConnId, Tracked(b): Tracked<&mut Budget>) {
        let ghost v = self.v@;
        let ghost b0 = b.n();
        proof {
            lemma_count_le(v.tokens, id);
            lemma_remove_budget(route_size(v), count_of(v.tokens, id));
            if sized() {
                lemma_sized();
                lemma_remove_ask(count_of(v.tokens, id), count_of(v.cids, id));
            }
        }
        let mut tb: T3<[u8; 16]> = None;
        core::mem::swap(&mut self.tbc, &mut tb);
        let ghost tb0 = tb;
        proof {
            lemma_tbc_get(tb0, self.key@, v.tokens, id, Seq::empty());
        }
        let (tb2, inner) = take3_b(tb, id, Tracked(b));
        self.tbc = tb2;
        proof {
            lemma_tbc_take(tb0, tb2, inner, self.key@, v.tokens, id);
        }
        let mut ti: T3<ConnId> = None;
        core::mem::swap(&mut self.tidx, &mut ti);
        let (ti2, k) = drain_toks(ti, inner, &self.key, Ghost(id), Ghost(v.tokens), Tracked(b));
        self.tidx = ti2;
        proof {
            lemma_count_drop(v.tokens, id, id);
        }
        self.ntoks = self.ntoks - k;
        let mut ct: Tree<ConnEntry> = None;
        core::mem::swap(&mut self.conns, &mut ct);
        let ghost ct0 = ct;
        proof {
            lemma_conns_get(ct0, v.cids, v.conns, id);
        }
        let (lo, eo, hi) = m_take_b(ct, id, Tracked(b));
        let ghost eo0 = eo;
        proof {
            assert(count_of(v.cids, id) <= PER_CONN);
        }
        match eo {
            Some(e) => {
                let mut ci: T3<ConnId> = None;
                core::mem::swap(&mut self.cidx, &mut ci);
                let ci2 = drain_cids(ci, e.cids, Ghost(id), Ghost(v.cids), Tracked(b));
                self.cidx = ci2;
                self.nconns = self.nconns - 1;
            },
            None => {
                proof {
                    assert(count_of(v.cids, id) == 0);
                    lemma_drop_zero(v.cids, id);
                }
            },
        }
        let ct2 = m_join_b(lo, hi, Ghost(id), Tracked(b));
        self.conns = ct2;
        let ghost v2 = SpecTable {
            cids: drop_conn(v.cids, id),
            tokens: drop_conn(v.tokens, id),
            conns: drop_id(v.conns, id),
        };
        self.v = Ghost(v2);
        proof {
            lemma_wf_drop(v, id);
            lemma_distinct_drop(v.conns, id);
            lemma_count_drop(v.cids, id, id);
            assert(seq(ct2) =~= seq(lo) + opt(id, None::<ConnEntry>) + seq(hi));
            lemma_put_view(ct0, lo, eo0, hi, id, ct2, None);
            assert forall|x2: u64| x2 != id implies #[trigger] member(v2.conns, x2) == member(v.conns, x2) by {
                lemma_member_drop(v.conns, id, x2);
            }
            lemma_member_drop(v.conns, id, id);
            assert forall|x2: u64| x2 != id implies #[trigger] same_owner(v.cids, v2.cids, x2) by {
                lemma_count_drop(v.cids, id, x2);
                assert forall|k2: Seq<u8>| (#[trigger] find_key(v2.cids, k2) == Some(x2)) == (find_key(v.cids, k2)
                    == Some(x2)) by {
                    lemma_drop_find(v.cids, id, k2);
                }
            }
            lemma_conns_step(ct0, ct2, v.cids, v2.cids, v.conns, v2.conns, id, None);
        }
    }

    fn reset_owner(&self, tail: &[u8; 16], Tracked(b): Tracked<&mut Budget>) -> (r: Option<ConnId>) {
        proof {
            lemma_xop_floor(route_size(self.v@));
        }
        self.tok_owner(tail, Tracked(b))
    }

    fn has_room(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool) {
        self.nconns < MAX_CONNS
    }
}

} // verus!

// The node sizes `mem_len` charges (`NODE_BYTES`, 64 per avl node).
const _: () = assert!(core::mem::size_of::<Node<ConnId>>() <= 64);
const _: () = assert!(core::mem::size_of::<Node<Tree<ConnId>>>() <= 64);
const _: () = assert!(core::mem::size_of::<Node<T2<ConnId>>>() <= 64);
const _: () = assert!(core::mem::size_of::<Node<[u8; 16]>>() <= 64);
const _: () = assert!(core::mem::size_of::<Node<Tree<[u8; 16]>>>() <= 64);
const _: () = assert!(core::mem::size_of::<Node<T2<[u8; 16]>>>() <= 64);
const _: () = assert!(core::mem::size_of::<Node<Ghost<Seq<u8>>>>() <= 64);
const _: () = assert!(core::mem::size_of::<Node<Tree<Ghost<Seq<u8>>>>>() <= 64);
const _: () = assert!(core::mem::size_of::<Node<T2<Ghost<Seq<u8>>>>>() <= 64);
const _: () = assert!(core::mem::size_of::<Node<ConnEntry>>() <= 64);
const _: () = assert!(core::mem::size_of::<RouteTable>() <= 256); // `TABLE_BYTES`
