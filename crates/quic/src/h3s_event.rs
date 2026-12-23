//! What `H3ServerApi` tells the application (ruling H34-R8): `AppEvent`, by move (`CapVec<AppEvent>`, 9b4 D6), the
//! slot type its output buffers hold, and `app_ok`/`app_grew`, which make the same claims over it as the old
//! `h3_server::{app_ok, app_grew}` (deleted with `H3Server`/`QuicServer` at the shell cutover).
use vstd::prelude::*;

use byteq::capvec::SlotType;
use h3::conn::Output;

verus! {

/// What the application is told. `H3` carries only `Request`, `RequestBody` and `RequestEnd`.
pub enum AppEvent {
    H3(Output),
    /// The peer reset this request stream; any body seen so far was cut short.
    Aborted(u64),
}

/// `CapVec<AppEvent>`: outputs returned by move (§9.1, 9b4 D6).
impl SlotType for AppEvent {
    fn dropped() {
        byteq::budget::unpaid()
    }
}

pub open spec fn app_ok(e: AppEvent) -> bool {
    match e {
        AppEvent::H3(o) => o is Request || o is RequestBody || o is RequestEnd,
        AppEvent::Aborted(_) => true,
    }
}

/// `a1` is `a0` and then events the application may see.
pub open spec fn app_grew(a0: Seq<AppEvent>, a1: Seq<AppEvent>) -> bool {
    &&& a0.len() <= a1.len()
    &&& forall|i: int| 0 <= i < a0.len() ==> a1[i] == #[trigger] a0[i]
    &&& forall|i: int| a0.len() <= i < a1.len() ==> app_ok(#[trigger] a1[i])
}

pub proof fn lemma_app_trans(a0: Seq<AppEvent>, a1: Seq<AppEvent>, a2: Seq<AppEvent>)
    requires
        app_grew(a0, a1),
        app_grew(a1, a2),
    ensures
        app_grew(a0, a2),
{
    assert forall|i: int| a0.len() <= i < a2.len() implies app_ok(#[trigger] a2[i]) by {
        if i < a1.len() {
            assert(a2[i] == a1[i]);
            assert(app_ok(a1[i]));
        }
    }
    assert forall|i: int| 0 <= i < a0.len() implies a2[i] == #[trigger] a0[i] by {
        assert(a1[i] == a0[i]);
        assert(a2[i] == a1[i]);
    }
}

} // verus!
