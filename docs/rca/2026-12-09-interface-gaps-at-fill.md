# Interface gaps found at fill time, not at freeze time (2026-12-09, coordinator)

- **Defect**: the scaffold (phase sc, owner rule 14) froze each interface before any consumer was proved against it.
  The first consumer written against the frozen interfaces, QuicServerG (QS-G), found eleven missing or inconsistent
  clauses one at a time (G1-G11): invariants a consumer needs that no provider stated (G1 conn_inv CRYPTO facts, G10
  rx measure), content the provider proved but did not export (G2 crypto read bytes), cost constants that did not
  cover their callees' fixed terms (G3, QSG-R2), unbudgeted getters (G4), missing frames and teardown contracts (G5,
  G6), and unstated size bounds (G9 queued events, G11 PeerParams length). Each cost a round trip through the
  coordinator to the owning lane and, often, a wait for that lane's next merge.
- **Escape**: `quictls::compose` proved only that the callees' step relations imply QuicServerApi's step relations.
  Nothing at freeze time proved a consumer's costs, invariants, bounds or teardown against its providers' specs, and
  the stubs' placeholder bodies exercised none of it. The coordinator ruled each gap as it arrived and did not stop
  to ask why an interface-first process kept producing interface gaps until the owner asked.
- **Class**: C32 INTERFACE NOT COMPOSED AT FREEZE (an interface frozen before a consumer proof uses every clause the
  consumer needs: relation, cost, invariant, bound, teardown).
- **Fix**: for each interface still to be frozen (the shell's Units, the server cutover), a consumer proof runs
  against stubbed providers before freezing: the generic consumer's full ensures (cost, invariants, bounds, closes,
  teardown) verify with every provider body a stub, and any missing provider clause is added then, in one batch.
  Bodies are filled only after that proof is green.
- **Catch**: the freeze step of a scaffold task requires that consumer proof, with the stub gate (`SC-STUB`) marking
  the provider bodies; the coordinator's dispatch brief for any interface task names it as step 1. Coordinator
  practice: when one task reports a third interface gap, stop and look for the class before ruling the next one.
