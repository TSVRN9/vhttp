//! The ClientHello parser (9b5 P3-P5, exec half): refines `ch_machine`'s `ch_step` byte by byte.
pub mod leaf;
pub mod sums;
pub mod lists;
pub mod ks;
pub mod sn;
pub mod kept;
pub mod env;
pub mod ext;
pub mod field;
pub mod out;
pub mod raw;

pub use kept::ChKept;
pub use out::ChOut;

use crate::config::SchemeTable;
use env::Env;
#[allow(unused_imports)]
use field::*;
use kept::*;
#[allow(unused_imports)]
use crate::ch_machine::*;
#[allow(unused_imports)]
use crate::codes::MAX_HS_BODY;
use byteq::budget::Room;
use vstd::prelude::*;

verus! {

/// The exec ClientHello machine: its state refines `ChS` byte by byte. A keeping parser (CH1) writes CH1's fields
/// into its `ChKept`; a non-keeping one (CH2) compares against CH1's.
pub struct ChParser {
    c: XChS,
    kept: ChKept,
    n: Ghost<nat>,
}

/// The seen-extension bitmap's words.
pub const BITMAP_BYTES: usize = 8 * 1024;

impl ChParser {
    pub closed spec fn view(&self) -> ChS { self.c@ }

    pub closed spec fn keeps(&self) -> bool { self.c.keeps }

    /// Bytes stepped since `new`/`arm`.
    pub closed spec fn count(&self) -> nat { self.n@ }

    pub closed spec fn fresh(&self) -> bool { self.n@ == 0 }

    /// Bytes of the buffers (capacities); constant after `new`.
    /// The heap bytes the parser owns, a term per field (CMEM-R1): the parse state's (the extension bitmap) and the kept
    /// copy's buffer, by its capacity.
    pub closed spec fn mem_len(&self) -> nat {
        let ChParser { c, kept, n: _ } = *self;
        c.heap_bytes() + kept.cap()
    }

    /// Under `wf` the bitmap is `BITMAP_BYTES`.
    proof fn lemma_mem(&self)
        requires
            self.wf(),
        ensures
            self.mem_len() == self.kept.cap() + BITMAP_BYTES,
    {
        self.c.lemma_heap();
    }

    /// The scheme bodies were made with the table `d` (any `d` before the first scheme body).
    pub closed spec fn tab_ok(&self, d: Seq<u16>) -> bool { self.c.xl.tab_ok(d) }

    pub closed spec fn wf(&self) -> bool {
        &&& self.c.wf() && self.kept.wf() && self.c.wf_c(&self.kept)
        &&& self.c.keeps ==> self.kept.cap() == KEPT_CAP && self.c.ch1@ is None && self.kept.blen() <= self.n@
        &&& !self.c.keeps ==> self.kept.cap() == 0
    }

    pub fn new(keep: bool, Tracked(rm): Tracked<&mut Room>) -> (r: ChParser)
        requires
            old(rm).bytes() >= 8192 + if keep { KEPT_CAP as int } else { 0 },
        ensures
            final(rm).bytes() == old(rm).bytes() - 8192 - if keep { KEPT_CAP as int } else { 0 },
            r.wf(), r.view() == ch_init(None), r.keeps() == keep, r.fresh(), r.count() == 0, r.mem_len() <= 0x1_8000,
            forall|d: Seq<u16>| r.tab_ok(d),
    {
        proof {
            kept_cap_facts();
        }
        let kept = ChKept::new(if keep { KEPT_CAP } else { 0 }, Tracked(rm));
        let c = XChS::new(keep, Tracked(rm));
        let r = ChParser { c, kept, n: Ghost(0) };
        proof {
            kept_cap_facts();
            assert(r.kept.region() =~= Seq::<u8>::empty()) by { r.kept.lemma_blen(); }
            assert(tail2(r.c.pre@) =~= Seq::<u8>::empty());
            assert(r.c.wf());
            assert(r.kept.wf());
            assert(r.kept.blen() == 0);
            assert(r.kept.cap() == (if keep { KEPT_CAP } else { 0usize }));
            assert(forall|i: int| 3 <= i < NF ==> !r.kept.on(i));
            r.c.lemma_c_init(&r.kept);
            r.c.lemma_xl();
            assert(r.c.keeps ==> r.kept.cap() == KEPT_CAP && r.c.ch1@ is None && r.kept.blen() <= r.n@);
            assert(!r.c.keeps ==> r.kept.cap() == 0);
            assert(r.wf());
            r.lemma_mem();
        }
        r
    }

    /// A non-keeping fresh parser armed to compare against CH1's kept view.
    pub fn arm(&mut self, Ghost(k): Ghost<ChKeptView>)
        requires
            old(self).wf(), old(self).fresh(), !old(self).keeps(), old(self).view() == ch_init(None),
        ensures
            final(self).wf(), final(self).view() == ch_init(Some(k)), !final(self).keeps(), final(self).fresh(),
            final(self).count() == 0, final(self).mem_len() == old(self).mem_len(),
            forall|d: Seq<u16>| final(self).tab_ok(d),
    {
        proof {
            self.lemma_mem();
        }
        self.c.arm(Ghost(k));
        proof {
            self.c.lemma_xl();
            assert(self.kept.blen() == old(self).kept.blen());
            assert(self.c.wf_c(&self.kept));
            assert(self.wf());
            self.lemma_mem();
        }
    }

    /// One body byte. O(1): no loop, no recursion.
    pub fn step(&mut self, b: u8, tab: &SchemeTable, Ghost(cfg): Ghost<CfgTable>, ch1: Option<&ChKept>)
        requires
            old(self).wf(), tab.wf(), cfg.d == tab.d(),
            old(self).count() < MAX_HS_BODY as nat,
            old(self).tab_ok(tab.d()),
            old(self).keeps() ==> old(self).view().ch1 is None && ch1 is None,
            !old(self).keeps() ==> (old(self).view().ch1 matches Some(k) ==> ch1 matches Some(c) && c.wf() && c.view() == k),
            !old(self).keeps() ==> old(self).view().ch1 is Some,
        ensures
            final(self).wf(), final(self).view() == ch_step(cfg, old(self).view(), b), !final(self).fresh(),
            final(self).keeps() == old(self).keeps(), final(self).mem_len() == old(self).mem_len(),
            final(self).count() == old(self).count() + 1, final(self).tab_ok(tab.d()),
    {
        let ghost g = ChEnv { cfg, k: self.c.ch1@ };
        let env = Env::new(tab, ch1, Ghost(g));
        proof { kept_cap_facts(); self.kept.lemma_blen(); self.lemma_mem(); }
        self.c.step(b, &env, &mut self.kept);
        self.n = Ghost(self.n@ + 1);
        proof { assert(ch_env(cfg, old(self).c@) == g); self.c.lemma_xl(); assert(self.wf()); self.lemma_mem(); }
    }

    /// The outcome at the body's end; `ch1` is the kept copy this parse compared against (CH2).
    pub fn finish(&self, ch1: Option<&ChKept>) -> (r: ChOut)
        requires
            self.wf(),
            self.view().ch1 matches Some(k) ==> ch1 matches Some(c) && c.wf() && c.view() == k,
            self.view().ch1 is None ==> ch1 is None,
        ensures r.ok(self.view()),
    {
        self.c.finish(ch1)
    }

    /// A keeping parser's transport parameters so far, and their declared length.
    pub fn held(&self) -> (r: Option<(&[u8], usize)>)
        requires self.wf(), self.keeps(),
        ensures
            r is Some == crate::tp_held::rw_held(self.view().xb.w) is Some,
            r matches Some((t, n)) ==> crate::tp_held::rw_held(self.view().xb.w) == Some((t@, n as nat)),
    {
        self.c.held(&self.kept)
    }

    /// A keeping parser's kept fields, once its ClientHello is accepted.
    pub fn kept(&self) -> (r: &ChKept)
        requires self.wf(), self.keeps(),
        ensures r.wf(), ch_result(self.view()) is Ok ==> r.view() == ch_kept(self.view()),
    {
        proof {
            if ch_result(self.c@) is Ok { self.c.lemma_kept(&self.kept); }
        }
        &self.kept
    }
}

proof fn kept_cap_facts()
    ensures KEPT_CAP == 0x1_0000, MAX_HS_BODY == 0x1_0000,
{
    assert(1usize << 16usize == 0x1_0000usize) by (bit_vector);
}

} // verus!
