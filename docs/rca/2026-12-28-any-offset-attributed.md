# A life could claim any ID drawn (C6)

**Defect.** RFC 9000 §8.1: the three-times limit counts only the bytes of datagrams "uniquely attributed to a single connection". `master::id_drawn_by` asked for an entry `l.ids[n]` and took only its draw (`l.ids[n].0`), leaving the
offset free, and `l.ids` entries for sequence numbers never given are unconstrained. So a life could claim every ID ever drawn, another connection's too, and count its datagrams (`attributed`, `came_for`, `bytes_for`, `amp_ok`,
`probe_let`, `packets_for`). `id_made_at` let a spare stand for any range's place, so allowing `spare_for` in `id_drawn_by` would not have been enough.

**Escape.** Found by reading at 47b03bd89. The place in `l.ids` was tied to the bytes where an ID was given (`ids_drawn_for`) and kept apart between lives (`rand_apart`), but the clause that reads attribution used half of it.
The critic `lemma_id_reused_rejects` had to assume that no spare stood for the offset, which showed the looseness; row cl-witness-audit named the spare (O9) as a matter of two IDs, not of attribution.

**Class.** C6: a number kept in a `Life` says nothing until every clause that reads it ties all of it to the bytes. Looked for the other readers of `l.ids`: `issued_id`, `opened_from`'s through `id_made_at`, all now ask the exact place.

**Fix.** `id_made_at` and `id_drawn_by` ask `drawn_at` at exactly `l.ids[n]`; the server records the offset it used, a spare's included.

**Catch.** `critic::fixed::lemma_id_claimed_twice_rejects` (red before the change); `lemma_id_reused_rejects` without the no-spare premise.

**Left.** Rows cl-attr-replay, cl-attr-retry, cl-attr-after-gone, cl-attr-odcid, cl-attr-stateless (found by reading, no critic lemma yet).
