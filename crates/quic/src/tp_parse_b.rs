//! A peer's transport parameters parsed on the budget (AEAD-COST, ruling AEAD-R4): the repeated-unknown-ID check of
//! RFC 9000 §7.4 keeps the unknown IDs in a `byteq::avl` set (`contains_b`, `insert_b`) instead of a list sorted at
//! the end, so each parameter costs a constant plus O(log n), and n is at most half the extension's 65535 octets: the
//! exported bound is linear, `x_tp_parse(d)`.
use vstd::arithmetic::power2::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use wire::varint::*;

use byteq::avl::{self, Tree};
use byteq::budget::{tick, Budget};

use crate::codes::*;
use crate::frame::*;
use crate::tp::*;

verus! {

/// Each parameter's work outside the set (AEAD-R2): the loop iteration, two varints and `tp_apply`.
pub open spec fn c_tp_step() -> nat {
    64
}

/// `parse_transport_params_b`'s cost for a `d`-octet extension: per parameter (two octets at least) `c_tp_step()`,
/// a lookup (`ht + 1`) and an insert (`c_ins() * (ht + 1)`) with the set's height at most 31, so at most 704 per
/// parameter, 352 per octet; the set's release at most `d + 1`; and one parameter's worth of slack for the last,
/// malformed one.
pub open spec fn x_tp_parse(d: nat) -> nat {
    0x200 * d + 0x400
}

/// The set of unknown IDs holds at most 32767 keys (two octets per parameter, at most 65535 octets): height at
/// most 31.
proof fn lemma_ht_tp(t: Tree<()>)
    requires
        avl::wf(t),
        avl::seq(t).len() <= 32767,
    ensures
        avl::ht(t) <= 31,
        avl::seq(t).len() + 1 < pow2(63),
{
    avl::lemma_height(t);
    lemma2_to64();
    lemma2_to64_rest();
    if avl::ht(t) / 2 >= 16 {
        if avl::ht(t) / 2 > 16 {
            lemma_pow2_strictly_increases(16, avl::ht(t) / 2);
        }
    }
}

/// A repeated unknown ID already seen makes the whole extension a TRANSPORT_PARAMETER_ERROR: every later step keeps
/// the repeat, and every other outcome is that error too.
proof fn lemma_dup_err(b: Seq<u8>, p: int, from_client: bool, t: SpecTp, seen: u32, unk: Seq<u64>)
    requires
        tp_dup(unk),
    ensures
        rfc_tp_from(b, p, from_client, t, seen, unk) == Err::<SpecTp, u64>(TRANSPORT_PARAMETER_ERROR),
    decreases (if p < b.len() {
        b.len() - p
    } else {
        0
    }),
{
    hide(rfc_tp_apply);
    hide(rfc_varint_decode);
    if p < b.len() {
        lemma_decode_len_bounds(b.skip(p));
        if let Some((id, q)) = rfc_vint(b, p) {
            lemma_decode_len_bounds(b.skip(q));
            if let Some((len, r)) = rfc_vint(b, q) {
                if let Some((v, s)) = rfc_bytes(b, r, len as int) {
                    if let Some((t2, seen2)) = rfc_tp_apply(id, v, from_client, t, seen) {
                        lemma_dup_push(unk, id);
                        lemma_dup_err(b, s, from_client, t2, seen2, tp_unk_next(id, unk));
                    }
                }
            }
        }
    }
}

/// An exit's total: the work so far (at most `352 * p + 704`, `p < d`) and the set's release (`2 * n + 1`,
/// `2 * n <= p`) fit `x_tp_parse(d)`.
proof fn lemma_exit_fits(spent: int, p: nat, n: nat, d: nat)
    requires
        spent <= 352 * p + 704,
        2 * n <= p,
        p <= d,
    ensures
        spent + avl::c_free() * (2 * n + 1) <= x_tp_parse(d),
        x_tp_parse(d) - spent >= avl::c_free() * (2 * n + 1),
{
}

/// The varint at offset `off`, with its work.
fn varint_at_w(b: &[u8], off: usize) -> (r: (Option<(usize, u64)>, Ghost<nat>))
    requires
        off <= b.len(),
    ensures
        match r.0 {
            Some((n, v)) => {
                &&& rfc_varint_decode(b@.skip(off as int)) == Some((n as nat, v))
                &&& 1 <= n <= b.len() - off
            },
            None => rfc_varint_decode(b@.skip(off as int)) is None,
        },
        r.1@ <= c_varint(),
{
    let t = slice_subrange(b, off, b.len());
    assert(t@ =~= b@.skip(off as int));
    parse_varint_w(t)
}

/// `parse_transport_params` of a client's parameters (a server parses no other) on the budget, at most
/// `x_tp_parse(b.len())`. The extension is a TLS extension body, at
/// most 65535 octets (RFC 8446 §4.2, `extension_data<0..2^16-1>`).
#[verifier::spinoff_prover]
pub fn parse_transport_params_b(b: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<
    TransportParams,
    u64,
>)
    requires
        b@.len() <= 0xffff,
        old(bud).n() >= x_tp_parse(b@.len()),
    ensures
        match r {
            Ok(t) => rfc_transport_params(b@, true) == Ok::<SpecTp, u64>(t@),
            Err(e) => rfc_transport_params(b@, true) == Err::<SpecTp, u64>(e),
        },
        // RFC 9000 §7.4, §18, §18.2, §20.1: a client's parameters are refused only as the RFC lets a server refuse them
        r is Err ==> r == Err::<TransportParams, u64>(TRANSPORT_PARAMETER_ERROR),
        r is Err ==> allowed_tp_err(b@),
        old(bud).n() - final(bud).n() <= x_tp_parse(b@.len()),
{
    hide(rfc_varint_decode);
    hide(rfc_tp_apply);
    hide(rfc_tp_from);
    proof {
        lemma_tp_err_allowed(b@);
    }
    let ghost b0 = bud.n();
    let mut t = default_transport_params();
    let mut seen: u32 = 0;
    let mut set: Tree<()> = None;
    let ghost mut unk: Seq<u64> = Seq::empty();
    proof {
        lemma_dup_empty();
        assert(avl::seq(set) =~= Seq::<(u64, ())>::empty());
        assert forall|x: u64| avl::has_key(set, x) == unk.contains(x) by {}
    }
    let mut p: usize = 0;
    while p < b.len()
        invariant
            p <= b.len() <= 0xffff,
            b0 == old(bud).n(),
            rfc_transport_params(b@, true) is Err ==> allowed_tp_err(b@),
            b0 >= x_tp_parse(b@.len()),
            b0 - bud.n() <= 352 * p,
            avl::wf(set),
            avl::seq(set).len() == unk.len(),
            forall|x: u64| avl::has_key(set, x) == unk.contains(x),
            !tp_dup(unk),
            2 * unk.len() <= p,
            rfc_transport_params(b@, true) == rfc_tp_from(b@, p as int, true, t@, seen, unk),
        decreases b.len() - p,
    {
        proof {
            lemma_ht_tp(set);
        }
        let ghost fr = rfc_tp_from(b@, p as int, true, t@, seen, unk);
        // the step's 64 and the set's lookup and insert (at most 32 + 19 * 32): within the step's 704
        tick(Tracked(bud), 64);
        let (a1, Ghost(w1)) = varint_at_w(b, p);
        let (n1, id) = match a1 {
            Some(x) => x,
            None => {
                proof {
                    reveal(rfc_tp_from);
                    lemma_exit_fits(b0 - bud.n(), p as nat, unk.len(), b@.len());
                }
                avl::free_b(set, Tracked(bud));
                return Err(TRANSPORT_PARAMETER_ERROR);
            },
        };
        let q = p + n1;
        let (a2, Ghost(w2)) = varint_at_w(b, q);
        let (n2, len) = match a2 {
            Some(x) => x,
            None => {
                proof {
                    reveal(rfc_tp_from);
                    lemma_exit_fits(b0 - bud.n(), p as nat, unk.len(), b@.len());
                }
                avl::free_b(set, Tracked(bud));
                return Err(TRANSPORT_PARAMETER_ERROR);
            },
        };
        let r = q + n2;
        if len > (b.len() - r) as u64 {
            proof {
                reveal(rfc_tp_from);
                lemma_exit_fits(b0 - bud.n(), p as nat, unk.len(), b@.len());
            }
            avl::free_b(set, Tracked(bud));
            return Err(TRANSPORT_PARAMETER_ERROR);
        }
        let s = r + len as usize;
        let v = slice_subrange(b, r, s);
        let (ap, Ghost(wa)) = tp_apply(id, v, true, t, seen);
        assert(1 + w1 + w2 + wa <= 64);
        proof {
            reveal(rfc_tp_from);
            assert(v@ == b@.subrange(r as int, s as int));
        }
        match ap {
            Some((t2, seen2)) => {
                t = t2;
                seen = seen2;
            },
            None => {
                proof {
                    lemma_exit_fits(b0 - bud.n(), p as nat, unk.len(), b@.len());
                }
                avl::free_b(set, Tracked(bud));
                return Err(TRANSPORT_PARAMETER_ERROR);
            },
        }
        if id > TP_RETRY_SOURCE_CONNECTION_ID {
            assert(avl::ht(set) + 1 <= 32);
            assert(b0 - bud.n() <= 352 * p + 64);
            let held = avl::contains_b(&set, id, Tracked(bud));
            proof {
                lemma_dup_push(unk, id);
            }
            if held {
                proof {
                    lemma_dup_err(b@, s as int, true, t@, seen, unk.push(id));
                }
                proof {
                    lemma_exit_fits(b0 - bud.n(), p as nat, unk.len(), b@.len());
                }
                avl::free_b(set, Tracked(bud));
                return Err(TRANSPORT_PARAMETER_ERROR);
            }
            assert(avl::c_ins() * (avl::ht(set) + 1) <= 19 * 32);
            assert(b0 - bud.n() <= 352 * p + 96);
            set = avl::insert_b(set, id, (), Tracked(bud));
            proof {
                unk = unk.push(id);
            }
        }
        assert(b0 - bud.n() <= 352 * p + 704);
        assert(s >= p + 2);
        p = s;
    }
    proof {
        reveal(rfc_tp_from);
        lemma_exit_fits(b0 - bud.n(), p as nat, unk.len(), b@.len());
    }
    avl::free_b(set, Tracked(bud));
    Ok(t)
}

} // verus!
