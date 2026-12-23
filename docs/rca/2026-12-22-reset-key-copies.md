# The static reset key was left in memory, and a token compared with an early exit (2026-12-22, cl-ptoloss2-reset)

- **Defect** (fixed in this branch, found by review): three gaps in the first version of the Stateless Reset.
  1. `LocalCids.key`, each connection's copy of the static key, had no wipe on drop, and `conn/accept.rs::first_draw`
     made one more copy on the stack. Whoever reads that memory can make every connection's reset token.
  2. `LocalCids::ever_has` compared a new token with the issued ones by `eq_bytes`, which stops at the first difference.
  3. That a NEW_CONNECTION_ID frame carries its ID's token was proved of the frame made (`pending_frame`) and dropped by
     its caller (`new_cid_frames`), so nothing in `server_ok` said it of what is sent.
- **Escape**: a wipe is a field's own `Drop`, and no gate lists the secret fields without one. The constant-time check
  covers the roots its manifest names, and the new fns were not added to it. For the third, `resets_known` compared a
  reset with the connection's record of issued tokens, not with the frames.
- **Class**: C17 SECRET HYGIENE (the first two); C9 COMPOSITION GAP (the third).
- **Fix**: `Drop` for `LocalCids` and `ResetKey`; `LocalCids::new` reads the key in place from the caller's `Rand`, which is
  wiped; `ct_eq_token`; `quic::stateless::reset_token` and `ResetKey::answer` are constant-time roots
  (tools/ct-driver/manifest-parsers.txt). `log_crypto` states the token of every NEW_CONNECTION_ID frame sent, and
  `resets_known` has `tokens_sent`, transport parameters included.
- **Catch**: the proof for the third; `scripts/ct-check.sh` for the two roots. None for a new secret field without a wipe,
  nor for the copies rustc makes when a value moves, which no source text shows.
