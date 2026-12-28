# cl-rec2: the master theorem, after cl-holerec

Continues `docs/areas/cl-holerec.md` (branch `phase-cl-holerec`). Order: items 1-2 (persistent congestion, handed over alone), 3 and 5, 4 and 7, 6.

## Items 1-2: persistent congestion

Server (done, from `wip/holerec-pc`): each lost batch keeps the duration of the moment it was declared lost (RFC 9002 B.8), and `pc_apply` judges by it.

Rulings (RFC side of the open choices):

- The duration is that of the estimate as it stood when the later packet was declared lost. For a loss found by an ACK frame that is after the
  frame's own RTT sample (A.7). `master::lost_duration` says it.
- "Declared lost together" is by one look for losses: one ACK frame or the loss timer, whatever the controller did between the two acts
  (`master::lost_together`). The old disjunct (only losses between) stays.

Proof (done, checked by module):

- `shell/src/priced.rs`: every queued lost lot waits with `master::lost_duration` of its packets (`priced`, carried by `home::sync`), and each loss a
  timer declares is priced so at its step (`lost_priced`). `priced_ack.rs` does the losses an ACK frame finds.
- `home_lasting`: the walk takes the price at each step that pumps (`priced_pumps`), from the view's `priced` and the unit's `lost_priced`
  (`home_rtt::lemma_unit_lost`); `lemma_shown` reads the batch's duration (`priced::lemma_batch_price`).
- `late::in_time` asks a `Lost` step's `mad` to be the client's.

Not done: a critic that refuses a later sample excusing persistent congestion shown at the loss, and one for a `Counted` between the `Lost` acts of
one look.

Overlap: `phase-cl-acts2` mends the same defect another way (the estimate on `Act::Lost`, `SpecRecBatch.est`;
`docs/rca/2026-12-27-losses-judged-late.md` there). It is not in `phase-srv-int`; the two will conflict, and the `mm-persist-all` patch is written
against that one. The merge has to pick one.

Lesson: `lemma_quiet_slot` and the `lemma_quiets_*` went from out of budget to under 52% by taking every `hide` out (verus-proof-techniques, move 14).
