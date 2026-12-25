//! F-H3 H3-2: `HdrDec`, the request stream's HEADERS decoder (`req_stream::HeadDec`): the QPACK section machine
//! (`qpack::section_dec::SectionDec`, H3-1) fed the payload as it arrives, with each completed line folded at once into
//! the request validation (`req_fold::ValX`, P10) and the merged-header index (`head::ReqIndex`). At the payload's end
//! the head is decided in O(1) (`SecRequest::assemble`) or the trailers checked (`ValX::tr`).
#[cfg(verus_keep_ghost)]
use crate::ask::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, sized};
use crate::codes::*;
use crate::head::*;
use crate::qpack::field_section::*;
use crate::qpack::section::*;
use crate::qpack::section_dec::*;
use crate::qpack::section_thm::*;
use crate::req_fold::*;
use crate::req_spec::*;
use crate::req_stream::*;
use crate::request::*;
use byteq::budget::{tick, Budget};
use byteq::chunks::*;
use vstd::prelude::*;

verus! {

pub struct HdrDec {
    dec: SectionDec,
    x: ValX,
    idx: ReqIndex,
    q: Ghost<Seq<u8>>,
}

/// Folding `m` lines: a tick each, the index's pushes (two runs), and the index step's headroom.
pub open spec fn c_fold(m: nat) -> nat {
    11 * m + 2 * (CHUNK + 1 + MAX_CHUNKS) as nat + 2 * (4 + CHUNK + MAX_CHUNKS) as nat + 1
}

proof fn lemma_feed_cost(k: nat, m: nat)
    requires
        m <= k,
    ensures
        c_dec_byte() * k + c_dec_call() + c_fold(m) <= c_hd_byte() * k + c_hd_call(),
{
    assert(c_dec_byte() * k + 11 * m <= c_hd_byte() * k) by (nonlinear_arith)
        requires
            m <= k,
            c_dec_byte() + 11 <= c_hd_byte(),
    ;
}

/// Folds the decoder's lines from `n0` on into the request fold and the index: a tick and at most two index pushes
/// per line, the index's two per-run openings, and the index step's headroom.
fn fold_lines_b(dec: &SectionDec, x: &mut ValX, idx: &mut ReqIndex, n0: usize, Tracked(bud): Tracked<&mut Budget>)
    requires
        dec.wf(),
        n0 <= dec@.lines.len(),
        valx_abs(*old(x), dec@.lines.take(n0 as int)),
        old(idx).ok(dec@.lines.take(n0 as int)),
        old(bud).n() >= c_fold((dec@.lines.len() - n0) as nat),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        sized() ==> final(bud).asked() + old(idx).bytes() <= old(bud).asked() + final(idx).bytes(),
        valx_abs(*final(x), dec@.lines),
        final(idx).ok(dec@.lines),
        old(bud).n() - final(bud).n() <= c_fold((dec@.lines.len() - n0) as nat),
{
    let ghost ff = dec@.lines;
    let ghost b1 = bud.n();
    let ghost h0 = idx.hl();
    let ghost k0 = idx.cl();
    let n1 = dec.lines();
    proof {
        dec.lemma_wf();
        idx.lemma_ok(ff.take(n0 as int));
    }
    let mut i = n0;
    while i < n1
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> bud.asked() + old(idx).bytes() <= old(bud).asked() + idx.bytes(),
            n0 <= i <= n1,
            n1 == ff.len(),
            ff.len() <= MAX_LINES,
            dec.wf(),
            dec@.lines == ff,
            forall|l: int| 0 <= l < ff.len() ==> line_sum_ok(ff, l, #[trigger] dec.sum_at(l)),
            valx_abs(*x, ff.take(i as int)),
            x.n == i,
            idx.ok(ff.take(i as int)),
            h0 <= idx.hl() <= h0 + (i - n0),
            k0 <= idx.cl() <= k0 + (i - n0),
            b1 - bud.n() == (i - n0) + chunks_cost(h0, idx.hl()) + chunks_cost(k0, idx.cl()),
            b1 >= c_fold((n1 - n0) as nat),
        decreases n1 - i,
    {
        proof {
            lemma_chunks_cost(h0, idx.hl());
            lemma_chunks_cost(k0, idx.cl());
        }
        tick(Tracked(bud), 1);
        let sm = dec.sum(i);
        x.step(sm, Ghost(ff));
        let ghost h1 = idx.hl();
        let ghost k1 = idx.cl();
        idx.step_b(i, sm, Ghost(ff), Tracked(bud));
        proof {
            lemma_chunks_cost_add(h0, h1, idx.hl());
            lemma_chunks_cost_add(k0, k1, idx.cl());
        }
        i = i + 1;
    }
    proof {
        assert(ff.take(n1 as int) =~= ff);
        lemma_chunks_cost(h0, idx.hl());
        lemma_chunks_cost(k0, idx.cl());
    }
}

impl HeadDec for HdrDec {
    closed spec fn wf(&self) -> bool {
        &&& self.dec.wf()
        &&& self.dec@ == sec_run(sec_init(), self.q@)
        &&& valx_abs(self.x, self.dec@.lines)
        &&& self.idx.ok(self.dec@.lines)
    }

    closed spec fn q(&self) -> Seq<u8> {
        self.q@
    }

    closed spec fn bytes(&self) -> nat {
        self.dec.bytes() + self.idx.bytes()
    }

    proof fn lemma_wf(&self) {
        self.dec.lemma_wf();
        self.idx.lemma_ok(self.dec@.lines);
    }

    fn new() -> (r: Self) {
        let r = HdrDec { dec: SectionDec::new(), x: ValX::new(), idx: ReqIndex::new(), q: Ghost(Seq::empty()) };
        proof {
            assert(sec_run(sec_init(), Seq::<u8>::empty()) == sec_init());
        }
        r
    }

    fn feed_b(&mut self, c: &[u8], Tracked(bud): Tracked<&mut Budget>) {
        let ghost q0 = self.q@;
        let ghost b0 = bud.n();
        let n0 = self.dec.lines();
        proof {
            self.dec.lemma_wf();
            lemma_feed_cost(c@.len(), 0);
        }
        self.dec.step_b(c, Tracked(bud));
        let n1 = self.dec.lines();
        let ghost ff = self.dec@.lines;
        proof {
            self.dec.lemma_wf();
            theorem_sec_run_concat(sec_init(), q0, c@);
            lemma_feed_cost(c@.len(), (n1 - n0) as nat);
            assert(ff.take(n0 as int) =~= old(self).dec@.lines);
        }
        fold_lines_b(&self.dec, &mut self.x, &mut self.idx, n0, Tracked(bud));
        self.q = Ghost(q0 + c@);
    }

    fn head_b(self, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<(SecRequest, Option<u64>), ReqError>)
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            r matches Err(e) ==> allowed_hdr_err(Phase::AwaitHeaders, self.q(), e),
    {
        let ghost q = self.q@;
        let HdrDec { dec, x, idx, q: _ } = self;
        proof {
            theorem_section(q);
        }
        match dec.finish(Tracked(bud)) {
            Err(BoundedError::Qpack(c)) => {
                idx.discard(Tracked(bud));
                Err(ReqError::Connection(c))
            },
            Err(BoundedError::OverBudget) => {
                idx.discard(Tracked(bud));
                Err(ReqError::HeadTooLarge)
            },
            Ok(sec) => {
                let cl = sec.content_length();
                match SecRequest::assemble(sec, x, idx, Tracked(bud)) {
                    Some(h) => Ok((h, cl)),
                    None => Err(ReqError::Stream(H3_MESSAGE_ERROR)),
                }
            },
        }
    }

    fn trailers_b(self, cl: Option<u64>, Tracked(bud): Tracked<&mut Budget>) -> (r: Result<SecTrailers, ReqError>)
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            r matches Err(e) ==> allowed_hdr_err(Phase::Body { cl_left: cl }, self.q(), e),
    {
        let ghost q = self.q@;
        let HdrDec { dec, x, idx, q: _ } = self;
        proof {
            theorem_section(q);
        }
        match dec.finish(Tracked(bud)) {
            Err(e) => {
                idx.discard(Tracked(bud));
                match e {
                    BoundedError::Qpack(c) => Err(ReqError::Connection(c)),
                    BoundedError::OverBudget => Err(ReqError::Stream(H3_EXCESSIVE_LOAD)),
                }
            },
            Ok(sec) => {
                proof {
                    lemma_trailers(x, sec@);
                }
                if x.tr {
                    Ok(SecTrailers::assemble(sec, idx))
                } else {
                    idx.discard(Tracked(bud));
                    sec.discard(Tracked(bud));
                    Err(ReqError::Stream(H3_MESSAGE_ERROR))
                }
            },
        }
    }

    fn discard(self, Tracked(bud): Tracked<&mut Budget>) {
        let HdrDec { dec, x: _, idx, q: _ } = self;
        dec.discard(Tracked(bud));
        idx.discard(Tracked(bud));
    }
}

} // verus!
