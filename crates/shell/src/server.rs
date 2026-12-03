//! The shell's public API (design §5.2, §9.2): `Server<U: Units>`, the only type the unverified adapter holds. Its
//! fields are private and its type invariant carries `wf`, so no pub fn has a requires: unverified code can neither
//! build a `Server` nor change one except through verified fns. `turn` (one unit of work, §5.3's ensures; it mints
//! `X_TURN` at its top) and `run` (`loop { s.turn(io) }`) are Task 23's, written with their proofs.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::theorem::*;
use crate::units::*;

verus! {

#[allow(dead_code)]  // the fields are `turn`'s and `run`'s (Task 23)
pub struct Server<U: Units> {
    u: U,
    /// The monotone clock (`turn`: `now = max(last_now, io.clock())`), equal to the view's.
    last_now: u64,
    /// The units ticked in the last turn (T8's Verus half).
    used: Ghost<nat>,
}

impl<U: Units> Server<U> {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.u.wf()
        &&& self.last_now == self.u.view().last_now
    }

    pub closed spec fn view(&self) -> SpecServer {
        self.u.view()
    }

    pub closed spec fn hist(&self) -> Seq<Ev> {
        self.u.view().hist
    }

    pub closed spec fn cfg_spec(&self) -> SpecConfig {
        self.u.view().cfg
    }

    /// T8's `n`.
    pub closed spec fn size(&self) -> nat {
        self.u.view().size
    }

    /// T7.
    pub closed spec fn mem_len(&self) -> nat {
        self.u.mem_len()
    }

    /// The units ticked in the last turn.
    pub closed spec fn last_used(&self) -> nat {
        self.used@
    }

    /// Builds the server from the operator's bytes and the result of the adapter's DF request (§5.5 item 4), which the
    /// history records: `[Start { cfg }, DfRequested { ok: df }]`, a history `server_ok` holds of.
    #[allow(unused_variables)]  // `df` is recorded in the ghost history only
    pub fn boot(args: &[Vec<u8>], files: &[Vec<u8>], df: bool) -> (r: Option<Self>)
        ensures
            r matches Some(s) ==> {
                &&& s.hist() == seq![Ev::Start { cfg: s.cfg_spec() }, Ev::DfRequested { ok: df }]
                &&& server_ok(s.hist(), s.cfg_spec())
                &&& s.mem_len() <= MEM_TOTAL()
                &&& s.last_used() == 0
            },
    {
        match U::boot(args, files) {
            None => None,
            Some(u) => {
                let mut u = u;
                let ghost s0 = u.view();
                let ghost e = Ev::DfRequested { ok: df };
                u.record(Ghost(e));
                proof {
                    u.lemma_wf();
                    lemma_server_ok_boot_observe(s0.cfg, s0, e, u.view());
                    assert(u.view().hist =~= seq![Ev::Start { cfg: s0.cfg }, e]);
                }
                Some(Server { u, last_now: 0, used: Ghost(0) })
            },
        }
    }
}

} // verus!
