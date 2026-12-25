//! The encoder's lookup of a field line in the QPACK static table (`static_table.rs`, generated): the lowest entry with
//! the line's name and value, else the lowest with its name (RFC 9204 §4.5.2, §4.5.4: an indexed line, or a literal
//! line with a static name reference). A linear scan.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
use super::static_table::*;
use byteq::budget::{tick, Budget};
use vstd::prelude::*;

verus! {

#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub enum StaticMatch {
    Exact(u64),
    Name(u64),
    None,
}

pub open spec fn spec_name_is(j: nat, name: Seq<u8>) -> bool {
    spec_static_entry(j) matches Some((n, _)) && n == name
}

/// Index of the first entry whose name and value both match (`Exact`), else of the first entry
/// whose name matches (`Name`), else `None`. Lowest index wins ties.
pub fn find_static(name: &[u8], value: &[u8]) -> (r: StaticMatch)
    ensures
        match r {
            StaticMatch::Exact(i) => {
                &&& i < STATIC_TABLE_LEN
                &&& spec_static_entry(i as nat) == Some((name@, value@))
                &&& forall|j: nat| j < i ==> spec_static_entry(j) != Some((name@, value@))
            },
            StaticMatch::Name(i) => {
                &&& i < STATIC_TABLE_LEN
                &&& spec_name_is(i as nat, name@)
                &&& forall|j: nat| j < STATIC_TABLE_LEN ==> spec_static_entry(j) != Some((name@, value@))
                &&& forall|j: nat| j < i ==> !spec_name_is(j, name@)
            },
            StaticMatch::None => forall|j: nat|
                j < STATIC_TABLE_LEN ==> !spec_name_is(j, name@),
        },
{
    let mut first_name: Option<u64> = None;
    let mut i: u64 = 0;
    while i < STATIC_TABLE_LEN
        invariant
            i <= STATIC_TABLE_LEN,
            forall|j: nat| j < i ==> spec_static_entry(j) != Some((name@, value@)),
            match first_name {
                Some(k) => {
                    &&& k < i
                    &&& spec_name_is(k as nat, name@)
                    &&& forall|j: nat| j < k ==> !spec_name_is(j, name@)
                },
                None => forall|j: nat| j < i ==> !spec_name_is(j, name@),
            },
        decreases STATIC_TABLE_LEN - i,
    {
        match static_entry(i) {
            Some((n, v)) => {
                if bytes_eq(n, name) {
                    if bytes_eq(v, value) {
                        return StaticMatch::Exact(i);
                    }
                    if first_name.is_none() {
                        first_name = Some(i);
                    }
                }
            },
            None => {},
        }
        i += 1;
    }
    match first_name {
        Some(k) => StaticMatch::Name(k),
        None => StaticMatch::None,
    }
}

fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut k = 0;
    while k < a.len()
        invariant
            k <= a.len(),
            a.len() == b.len(),
            forall|m: int| 0 <= m < k ==> a@[m] == b@[m],
        decreases a.len() - k,
    {
        if a[k] != b[k] {
            return false;
        }
        k += 1;
    }
    assert(a@ =~= b@);
    true
}

/// `bytes_eq` on the Budget API: at most `b.len() + 1` ticks (the loop runs only for equal lengths).
fn bytes_eq_b(a: &[u8], b: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= b@.len() + 1,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == (a@ == b@),
        old(bud).n() - final(bud).n() <= b@.len() + 1,
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    if a.len() != b.len() {
        return false;
    }
    let mut k = 0;
    while k < a.len()
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            k <= a.len(),
            a.len() == b.len(),
            forall|m: int| 0 <= m < k ==> a@[m] == b@[m],
            b0 == old(bud).n(),
            b0 >= b@.len() + 1,
            b0 - bud.n() == k + 1,
        decreases a.len() - k,
    {
        tick(Tracked(bud), 1);
        if a[k] != b[k] {
            return false;
        }
        k += 1;
    }
    assert(a@ =~= b@);
    true
}

/// `find_static` on the Budget API: every entry at most a tick, a name compare and a value compare.
pub fn find_static_b(name: &[u8], value: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: StaticMatch)
    requires
        old(bud).n() >= STATIC_TABLE_LEN * (name@.len() + value@.len() + 3),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        match r {
            StaticMatch::Exact(i) => {
                &&& i < STATIC_TABLE_LEN
                &&& spec_static_entry(i as nat) == Some((name@, value@))
                &&& forall|j: nat| j < i ==> spec_static_entry(j) != Some((name@, value@))
            },
            StaticMatch::Name(i) => {
                &&& i < STATIC_TABLE_LEN
                &&& spec_name_is(i as nat, name@)
                &&& forall|j: nat| j < STATIC_TABLE_LEN ==> spec_static_entry(j) != Some((name@, value@))
                &&& forall|j: nat| j < i ==> !spec_name_is(j, name@)
            },
            StaticMatch::None => forall|j: nat| j < STATIC_TABLE_LEN ==> !spec_name_is(j, name@),
        },
        old(bud).n() - final(bud).n() <= STATIC_TABLE_LEN * (name@.len() + value@.len() + 3),
{
    let ghost b0 = bud.n();
    let ghost u = name@.len() + value@.len() + 3;
    let mut first_name: Option<u64> = None;
    let mut i: u64 = 0;
    while i < STATIC_TABLE_LEN
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            i <= STATIC_TABLE_LEN,
            u == name@.len() + value@.len() + 3,
            b0 == old(bud).n(),
            b0 >= STATIC_TABLE_LEN * u,
            b0 - bud.n() <= i * u,
            forall|j: nat| j < i ==> spec_static_entry(j) != Some((name@, value@)),
            match first_name {
                Some(k) => {
                    &&& k < i
                    &&& spec_name_is(k as nat, name@)
                    &&& forall|j: nat| j < k ==> !spec_name_is(j, name@)
                },
                None => forall|j: nat| j < i ==> !spec_name_is(j, name@),
            },
        decreases STATIC_TABLE_LEN - i,
    {
        proof {
            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(u as int, i as int, 1);
            vstd::arithmetic::mul::lemma_mul_inequality(i as int + 1, STATIC_TABLE_LEN as int, u as int);
        }
        tick(Tracked(bud), 1);
        match static_entry(i) {
            Some((n, v)) => {
                if bytes_eq_b(n, name, Tracked(bud)) {
                    if bytes_eq_b(v, value, Tracked(bud)) {
                        return StaticMatch::Exact(i);
                    }
                    if first_name.is_none() {
                        first_name = Some(i);
                    }
                }
            },
            None => {},
        }
        i += 1;
    }
    match first_name {
        Some(k) => StaticMatch::Name(k),
        None => StaticMatch::None,
    }
}

} // verus!
