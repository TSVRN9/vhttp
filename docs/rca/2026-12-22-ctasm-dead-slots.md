# RCA 2026-12-22: returned callees' stack slots crowded a live fact out (packet_keys_into)

## Defect

packet_keys_into calls hkdf_expand_label_into three times. The first two calls kept the saved `rbx` across
`memset(info, 0, 514)` (REP-END, docs/rca/2026-12-22-ctasm-rep-end.md); the third lost it. An entry's state kept every
stack slot ever written, so by the third call it held 56 slots, most of them below `rsp`, in the frames of callees that
had returned. Their equalities and points filled the 64 facts an entry may hold (`infer_g::FCAP`), and
`r8 + 8*rcx <= 514`, which ends memset's `rep stosq`, was not among them. The old return addresses among those slots
also counted in the return chain (`chain_eq`), so states that differed only in which callee had returned last took
separate entries.

## Escape

FCAP drops the worst-ranked facts without a report, and the rank does not ask if a slot is live. The cap was set
on roots that make a long run once; a root that repeats a deep call was the first to fill it with the dead.

## Class

A bounded table with no notion of liveness: old entries push out the needed one, and the loss shows far away.

## Fix

`infer_norm::live_x` drops the slots more than 128 bytes (the red zone) below `rsp`, and the NUM facts that name them,
before either pass records a state. `chain_eq` and `chain_key` skip return addresses there. Forgetting a slot only
weakens an entry, so the certificate stays checkable. p256_ecdh's NUM pass fell from 4.4 GB to 2.9 GB as well.

## Catch

packet_keys_into, master_secret and app_secrets have left tools/ct-asm-pending.txt, so ct-check fails if one stops passing.
infer is untrusted and what it finds carries no proof, so a gate is the highest catch that applies.
