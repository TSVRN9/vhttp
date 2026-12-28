# cl-recacts3: toward `acts_allowed`

Branch `claude/phase-cl-recacts3-cfx2y5`, on `phase-srv-int`. Stopped 2026-12-28 at the usage limit.

## Done and handed over

| Row | Hand over |
|---|---|
| mm-evict-owed (closed) | (3) cbf298e8d |
| cl-spent-ack, but for `spent::late_ack` (row open, for a ruling) | (4) 257ad141a. After it, `critic::get::lost::lemma_due` got `spinoff_prover`: it was 150% beside its module |

## Merged here, not handed over (no `Ready:`)

- mm-pto-late (closed): `master::pto_due` judges every clock. Checked by `dev.sh` on seeds 0-4 on its own branch.
- cl-reset-corners (1) and (2): a `Reset` act where a closed connection is reset. Its agent was stopped before its report, so what it checked
  is not known. `rfc_tokens::held_by` is renamed `token_held` here (the rfc-quantity gate found two specs of one name).

## Left and next step

1. Verify the merged tree: `dev.sh` or `quick.sh` of every module changed since 257ad141a and their users, the gates, `cargo test`; then `Ready:`.
   Only `quic/rfc_tokens`, `shell/client_reset` and `shell/critic::get::lost` were checked on the merged tree (seed 0).
2. `critic::rests::lemma_waited_unechoed_rejects` is over 8M when its module is checked alone (101-116%, the base too); under it in the whole crate.
3. cl-reset-corners (3), (4); cl-spent-ack's ruling; mm-rec-acts is untouched.
