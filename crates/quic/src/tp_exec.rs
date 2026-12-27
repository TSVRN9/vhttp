//! The client's transport parameters parsed as the extension's bytes arrive: `TpParser`'s
//! state is `tp_machine`'s after `tp_run` over the bytes fed so far, so a call costs `x_tp_feed` of the bytes it was
//! given, and once the last byte is fed `finish` returns `rfc_transport_params` of the whole value (`theorem_tp`).
use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]
use byteq::capvec::{slot_bytes, CapVec};
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use wire::varint::*;

use crate::codes::*;
use crate::tp::*;
use crate::tp_ids::*;
#[allow(unused_imports)]
use crate::tp_machine::*;

verus! {

/// One byte's work at most: the step, the token's decode, `tp_apply`, and the ID's insert.
pub open spec fn c_tp_byte() -> nat {
    0x600
}

/// Feeding `d` bytes.
pub open spec fn x_tp_feed(d: nat) -> nat {
    c_tp_byte() * d
}

/// `finish`, and the drop of a parser cut short: the ID set's constant and the parameters' three connection IDs.
pub open spec fn c_tp_end() -> nat {
    0x110
}

/// `TpParser::new`'s work.
pub open spec fn c_tp_new() -> nat {
    0x90
}

/// The machine's state `m`, or any state when both have failed: a failure is all a failed run says.
pub open spec fn tp_same(s: TpS, m: TpS) -> bool {
    &&& s.err == m.err
    &&& s.rem == m.rem
    &&& !s.err ==> s == m
}

/// Eight bytes hold any varint.
proof fn lemma_tok_full(c: Seq<u8>)
    requires
        c.len() >= 8,
    ensures
        rfc_varint_decode(c) is Some,
{
    let v = c[0];
    assert((1u8 << (v >> 6)) <= 8) by (bit_vector);
}

/// Equal live states step alike.
proof fn lemma_same_step(s: TpS, m: TpS, b: u8)
    requires
        tp_same(s, m),
    ensures
        tp_same(tp_step(s, b, true), tp_step(m, b, true)),
{
}

/// The step after `q`.
proof fn lemma_run_push(s: TpS, q: Seq<u8>, b: u8)
    ensures
        tp_run(s, q.push(b), true) == tp_step(tp_run(s, q, true), b, true),
{
    assert(q.push(b).drop_last() =~= q);
}

pub struct TpParser {
    tok: [u8; 8],
    tn: usize,
    ph: u8,
    id: u64,
    len: usize,
    rem: usize,
    val: [u8; 20],
    vn: usize,
    t: TransportParams,
    seen: u32,
    ids: IdSet,
    /// An ID above 0x10 came twice: `ids` stops growing.
    dup: bool,
    err: bool,
    unk: Ghost<Seq<u64>>,
    /// The value's length, and the bytes fed.
    n: Ghost<nat>,
    fed: Ghost<Seq<u8>>,
}

impl TpParser {
    /// The machine's state.
    pub closed spec fn st(&self) -> TpS {
        TpS {
            tok: self.tok@.take(self.tn as int),
            ph: self.ph,
            id: self.id,
            len: self.len as nat,
            rem: self.rem as nat,
            val: self.val@.take(self.vn as int),
            t: self.t@,
            seen: self.seen,
            unk: self.unk@,
            err: self.err,
        }
    }

    /// The bytes fed so far.
    pub closed spec fn fed(&self) -> Seq<u8> {
        self.fed@
    }

    /// The value's length.
    pub closed spec fn total(&self) -> nat {
        self.n@
    }

    /// The fields' own invariant, with `rem` bytes of `n` to come.
    closed spec fn inv(&self) -> bool {
        &&& self.base()
        &&& !self.err && self.ph == 2 ==> self.len >= 1 && (self.id <= TP_RETRY_SOURCE_CONNECTION_ID ==> self.vn + self.len
            <= 20)
    }

    /// `inv` but for the value's length left: what holds with the value's last byte just kept.
    closed spec fn base(&self) -> bool {
        &&& self.tn < 8
        &&& self.ph <= 2
        &&& self.ph == 2 ==> self.tn == 0
        &&& self.vn <= 20
        &&& !self.err && self.ph < 2 ==> self.vn == 0
        &&& self.ids.wf()
        &&& self.dup == tp_dup(self.unk@)
        &&& !self.dup ==> self.ids@ == self.unk@
        &&& self.ids@.len() <= self.unk@.len()
        &&& self.n@ <= 0xffff
        &&& tp_cids_ok(self.t@)
        &&& 2 * self.unk@.len() + (if self.ph == 0 { 0int } else { 1 }) + self.rem <= self.n@
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.inv()
        &&& self.rem + self.fed@.len() == self.n@
        &&& tp_same(self.st(), tp_run(tp_init(self.n@), self.fed@, true))
    }

    /// The heap bytes held, a term per field that owns any (no `..`): the unknown IDs and the parameters read so far.
    pub closed spec fn mem_len(&self) -> nat {
        let TpParser {
            tok: _, tn: _, ph: _, id: _, len: _, rem: _, val: _, vn: _, t, seen: _, ids, dup: _, err: _, unk: _, n: _, fed: _,
        } = *self;
        ids.mem_len() + t.mem_len()
    }

    /// The bytes the unknown IDs hold, at most `mem_ids()`. They only grow, and each byte of them is asked for once.
    pub closed spec fn ids_bytes(&self) -> nat {
        self.ids.mem_len()
    }

    /// What callers may use of `wf`.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.fed().len() <= self.total() <= 0xffff,
            self.mem_len() <= mem_ids() + tp_mem_max(),
            self.ids_bytes() <= mem_ids(),
    {
        self.t.lemma_mem();
        self.ids.lemma_mem();
    }

    /// Before the first byte of a value of `n` bytes.
    pub fn new(n: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: TpParser)
        requires
            n <= 0xffff,
            old(bud).n() >= c_tp_new(),
        ensures
            final(bud).asked() <= old(bud).asked() + W_CHUNKS as nat * slot_bytes::<CapVec<u64>>(),
            r.wf(),
            r.fed() == Seq::<u8>::empty(),
            r.total() == n,
            old(bud).n() - final(bud).n() <= c_tp_new(),
    {
        tick(Tracked(bud), 8);
        let r = TpParser {
            tok: [0; 8],
            tn: 0,
            ph: 0,
            id: 0,
            len: 0,
            rem: n,
            val: [0; 20],
            vn: 0,
            t: default_transport_params(),
            seen: 0,
            ids: IdSet::new(Tracked(bud)),
            dup: false,
            err: false,
            unk: Ghost(Seq::empty()),
            n: Ghost(n as nat),
            fed: Ghost(Seq::empty()),
        };
        proof {
            lemma_dup_empty();
            assert(r.st().tok =~= Seq::<u8>::empty());
            assert(r.st().val =~= Seq::<u8>::empty());
        }
        r
    }

    /// The bytes still to come.
    pub fn left(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.total() - self.fed().len(),
    {
        self.rem
    }

    /// `tp_end`.
    #[verifier::spinoff_prover]
    fn end(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).base(),
            !old(self).err,
            old(self).tn == 0,
            old(self).ph >= 1,
            2 * old(self).unk@.len() + 2 + old(self).rem <= old(self).n@,
            old(bud).n() >= 40 + c_ids_ins(),
        ensures
            final(bud).asked() + old(self).ids_bytes() <= old(bud).asked() + final(self).ids_bytes() + 20,
            final(self).inv(),
            tp_same(final(self).st(), tp_end(old(self).st(), true)),
            final(self).n == old(self).n,
            final(self).fed == old(self).fed,
            final(self).rem == old(self).rem,
            old(bud).n() - final(bud).n() <= 40 + c_ids_ins(),
    {
        hide(rfc_tp_apply);
        tick(Tracked(bud), 40);
        let mut t = default_transport_params();
        core::mem::swap(&mut t, &mut self.t);
        let ghost s0 = old(self).st();
        let v = slice_subrange(self.val.as_slice(), 0, self.vn);
        assert(v@ =~= s0.val);
        proof {
            lemma_apply_cids(self.id, v@, true, t@, self.seen);
        }
        proof { Budget::ask(bud, 20); }
        let (ap, _) = tp_apply(self.id, v, true, t, self.seen);
        match ap {
            None => {
                self.err = true;
            },
            Some((t2, seen2)) => {
                self.t = t2;
                self.seen = seen2;
                self.ph = 0;
                self.len = 0;
                self.vn = 0;
                if self.id > TP_RETRY_SOURCE_CONNECTION_ID {
                    if !self.dup {
                        let fresh = self.ids.insert(self.id, Tracked(bud));
                        self.dup = !fresh;
                    }
                    proof {
                        lemma_dup_push(self.unk@, self.id);
                    }
                    self.unk = Ghost(self.unk@.push(self.id));
                }
                proof {
                    assert(self.st().tok =~= Seq::<u8>::empty());
                    assert(self.st().val =~= Seq::<u8>::empty());
                }
            },
        }
    }

    /// A complete token `x`: `tp_got`.
    #[verifier::spinoff_prover]
    fn got(&mut self, x: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).inv(),
            !old(self).err,
            old(self).ph < 2,
            old(self).tn == 0,
            2 * old(self).unk@.len() + 1 + old(self).ph + old(self).rem <= old(self).n@,
            old(bud).n() >= 41 + c_ids_ins(),
        ensures
            final(bud).asked() + old(self).ids_bytes() <= old(bud).asked() + final(self).ids_bytes() + 20,
            final(self).inv(),
            tp_same(final(self).st(), tp_got(old(self).st(), x, true)),
            final(self).n == old(self).n,
            final(self).fed == old(self).fed,
            final(self).rem == old(self).rem,
            old(bud).n() - final(bud).n() <= 41 + c_ids_ins(),
    {
        let ghost s0 = self.st();
        proof {
            assert(s0.tok =~= Seq::<u8>::empty());
            assert(s0.val =~= Seq::<u8>::empty());
        }
        tick(Tracked(bud), 1);
        if self.ph == 0 {
            self.ph = 1;
            self.id = x;
        } else if x > self.rem as u64 || (self.id <= TP_RETRY_SOURCE_CONNECTION_ID && x > MAX_CID_LEN as u64) {
            self.err = true;
        } else if x == 0 {
            self.end(Tracked(bud));
        } else {
            self.ph = 2;
            self.len = x as usize;
        }
    }

    /// `tp_step`.
    #[verifier::spinoff_prover]
    fn step(&mut self, b: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).inv(),
            old(self).rem > 0,
            old(bud).n() >= c_tp_byte(),
        ensures
            final(bud).asked() + old(self).ids_bytes() <= old(bud).asked() + final(self).ids_bytes() + 20,
            final(self).inv(),
            tp_same(final(self).st(), tp_step(old(self).st(), b, true)),
            final(self).n == old(self).n,
            final(self).fed == old(self).fed,
            final(self).rem == old(self).rem - 1,
            old(bud).n() - final(bud).n() <= c_tp_byte(),
    {
        hide(tp_got);
        hide(tp_end);
        hide(rfc_varint_decode);
        let ghost s0 = self.st();
        tick(Tracked(bud), 2);
        self.rem = self.rem - 1;
        if self.err {
            return ;
        }
        if self.ph < 2 {
            let k = self.tn;
            self.tok[k] = b;
            let c = slice_subrange(self.tok.as_slice(), 0, k + 1);
            assert(c@ =~= s0.tok.push(b));
            tick(Tracked(bud), 8);
            let (d, _) = parse_varint_w(c);
            match d {
                None => {
                    proof {
                        if k + 1 >= 8 {
                            lemma_tok_full(c@);
                        }
                    }
                    self.tn = k + 1;
                    assert(self.st().tok =~= c@);
                },
                Some((_, x)) => {
                    self.tn = 0;
                    proof {
                        assert(self.st().tok =~= Seq::<u8>::empty());
                        assert(self.st().val =~= s0.val);
                        lemma_got_tok(TpS { tok: s0.tok, rem: (s0.rem - 1) as nat, ..s0 }, self.st(), x);
                    }
                    self.got(x, Tracked(bud));
                },
            }
        } else {
            if self.id <= TP_RETRY_SOURCE_CONNECTION_ID {
                let k = self.vn;
                self.val[k] = b;
                self.vn = k + 1;
                assert(self.st().val =~= s0.val.push(b));
            }
            if self.len <= 1 {
                self.end(Tracked(bud));
            } else {
                self.len = self.len - 1;
            }
        }
    }

    /// The next bytes `q` of the value.
    pub fn feed(&mut self, q: &[u8], Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).fed().len() + q@.len() <= old(self).total(),
            old(bud).n() >= x_tp_feed(q@.len()),
        ensures
            final(bud).asked() + old(self).ids_bytes() <= old(bud).asked() + final(self).ids_bytes() + 20 * q@.len(),
            final(self).wf(),
            final(self).fed() == old(self).fed() + q@,
            final(self).total() == old(self).total(),
            old(bud).n() - final(bud).n() <= x_tp_feed(q@.len()),
    {
        let ghost m0 = tp_init(self.n@);
        let mut i: usize = 0;
        assert(self.fed@ + q@.take(0) =~= self.fed@);
        while i < q.len()
            invariant
                bud.asked() + old(self).ids_bytes() <= old(bud).asked() + self.ids_bytes() + 20 * i,
                self.wf(),
                i <= q@.len(),
                m0 == tp_init(self.n@),
                self.n == old(self).n,
                self.fed@ == old(self).fed@ + q@.take(i as int),
                old(self).fed@.len() + q@.len() <= self.n@,
                old(bud).n() >= c_tp_byte() * q@.len(),
                old(bud).n() - bud.n() <= c_tp_byte() * i,
            decreases q@.len() - i,
        {
            let b = q[i];
            let ghost m = tp_run(m0, self.fed@, true);
            proof {
                lemma_same_step(self.st(), m, b);
                lemma_run_push(m0, self.fed@, b);
                assert(self.fed@.push(b) =~= old(self).fed@ + q@.take(i + 1));
            }
            self.step(b, Tracked(bud));
            self.fed = Ghost(self.fed@.push(b));
            i = i + 1;
        }
        assert(q@.take(i as int) =~= q@);
    }

    /// The parameters, once every byte was fed: `rfc_transport_params` of the value.
    pub fn finish(self, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<TransportParams, u64>)
        requires
            self.wf(),
            self.fed().len() == self.total(),
            old(bud).n() >= c_tp_end(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            match r {
                Ok(t) => rfc_transport_params(self.fed(), true) == Ok::<SpecTp, u64>(t@),
                Err(e) => rfc_transport_params(self.fed(), true) == Err::<SpecTp, u64>(e),
            },
            // RFC 9000 §7.4, §18, §18.2, §20.1: a client's parameters are refused only as the RFC lets a server refuse them
            r is Err ==> r == Err::<TransportParams, u64>(TRANSPORT_PARAMETER_ERROR),
            r is Err ==> allowed_tp_err(self.fed()),
            r matches Ok(t) ==> tp_cids_ok(t@),
            old(bud).n() - final(bud).n() <= c_tp_end(),
    {
        // the ID set's free, and on a failure the parameters'
        tick(Tracked(bud), 0x110);
        proof {
            theorem_tp(self.fed@, true);
            lemma_tp_err_allowed(self.fed@);
        }
        let bad = self.err || self.ph != 0 || self.tn != 0 || self.dup;
        if bad {
            Err(TRANSPORT_PARAMETER_ERROR)
        } else {
            Ok(self.t)
        }
    }

    /// Frees a parser cut short.
    pub fn drop_empty(&self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_tp_end(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() <= c_tp_end(),
    {
        tick(Tracked(bud), 0x110);
    }
}

/// `tp_got` reads the state past its token.
proof fn lemma_got_tok(s: TpS, z: TpS, x: u64)
    requires
        z == (TpS { tok: Seq::empty(), ..s }),
    ensures
        tp_got(z, x, true) == tp_got(s, x, true),
{
}

} // verus!
