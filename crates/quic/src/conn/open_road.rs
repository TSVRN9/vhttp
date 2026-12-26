//! `road_ok` of a connection (api_spec/road.rs): RFC 9000 §8.1's limit is off a validated path, and a Handshake packet validates one.
use vstd::prelude::*;

use super::*;
#[cfg(verus_keep_ghost)]
use crate::amp::validated_in;
#[cfg(verus_keep_ghost)]
use crate::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use crate::api_spec::road::road_ok;

verus! {

impl Connection {
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_road(&self)
        requires
            self.wf(),
        ensures
            road_ok(self.view_spec()),
    {
        reveal(road_ok);
        assert(self.rs.wf()) by {
            reveal(parts::wf_parts);
            reveal(parts::wf_pn);
        }
        self.rs.lemma_wf();
        let (ps, a, x) = (self.paths, self.paths.active_spec(), self.hs_path);
        assert(ps.wf() && ps.has(x)) by {
            reveal(parts::wf_parts);
        }
        ps.lemma_wf();
        assert(self.hs_seen() ==> ps.state_spec(x) is Validated) by {
            assert(self.wf_epoch());
            reveal(parts::wf_epoch);
        }
        assert forall|q: PathId| #[trigger] ps.has(q) && validated_in(tr(ps, q)) implies crate::api_spec::road::free_path(ps.path(q)) by {
            ps.lemma_free(q);
        }
        if ps.state_spec(x) is Validated {
            ps.lemma_free(x);
        }
        assert(ps.path(a).dcid is Some) by {
            assert(self.wf_dcids());
            reveal(parts::wf_dcids);
        }
        if validated_in(tr(ps, a)) {
            ps.lemma_free(a);
        }
    }
}

} // verus!
