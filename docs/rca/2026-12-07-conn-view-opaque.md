# sc_conn_view emitted unprovable lemmas for an opaque accessor (2026-12-07, QT-2M at the QT-2 merge)

Status: fixed on phase-sc-qt2-merge (this commit).

- **Defect**:
  - QT-2 made `Connection::read_same` `#[verifier::opaque]` (ruling QT2-R7, read_open's rlimit). Once
    `complete_close_ok` moved to module level (docs/rca/2026-12-07-conn-view-assoc-spec.md), `tools/sc_conn_view.py`
    regenerated the conn view. It copied the attribute onto the vocabulary twin `SpecConn::v_read_same`.
  - The generator emits each accessor's unfold lemma (`v_f(..) == body`) and bridge lemma
    (`c.view_spec().v_f(..) == c.f(..)`) with no proof body. It did not model `opaque`: neither lemma revealed the
    accessor, so `lemma_unfold_v_read_same` could not be proved: "postcondition not satisfied" in quick.sh's run, and
    the coordinator saw it fail on seed 2. The cause is the missing reveal, not rlimit. The satisfiability witness `sat::lemma_sat_tls` failed for the same reason: it now has to meet
    `v_read_same(z, z)` and never revealed it.
  - It failed closed: Verus refused the generated lemma, so nothing unproved was accepted.
- **Escape**: QT-2 never ran the generator (the conn-view check crashed earlier on its branch), so the opaque accessor
  first reached the generator at the merge.
- **Class**: C27 GENERATED PROOF UNMODELLED CONSTRUCT (new): a code generator copies a source construct its emitted
  proofs do not account for.
- **Catch**:
  - The instance: the generator records `#[verifier::opaque]` accessors. Their unfold lemma reveals the vocabulary
    accessor, and their bridge reveals `Connection`'s accessor inside the per-argument `assert forall`. The
    satisfiability witness reveals `v_read_same`. Opacity stays where QT2-R7 needs it: every other caller still sees
    the accessor closed and opaque.
  - The class: the generator refuses any other `#[verifier..]` attribute on a vocabulary accessor ("carries X, which
    the generated lemmas do not model"), so an attribute it does not model stops `--check` (quick.sh, verify.sh,
    cheapgates) before Verus runs.
  - Verus still checks every generated lemma, so a construct the refusal misses fails closed in the proof.
  - Demos: scripts/gate-demos.sh "conn view" cases. The tree's vocabulary passes and the opaque unfold reveals its
    accessor; an extra `#[verifier::rlimit(8)]` on `read_same` is refused.
- **Evidence**: `quick.sh quic/api_spec::conn_vocab::unfold` at 2d1ca401 failed with `lemma_unfold_v_read_same`:
  postcondition not satisfied. After the fix, `quick.sh quic/api_spec::conn_vocab::unfold
  quic/api_spec::conn_vocab::sat quic/conn::bridge` verifies all three modules.
