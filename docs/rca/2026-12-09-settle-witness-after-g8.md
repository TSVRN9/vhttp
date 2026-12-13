# receive_step's witness red after G8 strengthened settle (2026-12-09, QS-G)

- **Defect**: QSG-G8 (52f3ac55) added `exists m. h3s_step_pump(old.h3s, m, a0, a1) && h3s_start_ok(old.h3s, m) && ..`
  to `qs_ensures_settle` (through tools/sc_rel/qs.json). `quictls::api::sat_qs_receive` is `receive_step`'s
  non-vacuity witness, and its settle step is the identity, so it no longer proved. From 52f3ac55 to 7e42453a every
  commit on phase-sc-qsg left quictls failing whole-crate verification. The branch was not merged in that window.
- **Escape**: the dev loop ran `quick.sh quictls/qsg::<module>` on the modules being filled. The witness lives in
  `quictls::api`, which consumes the relation but was not one of them. Each sc_rel edit regenerates qs_ensures.rs,
  and every module that uses the changed relation must verify again. Nothing tied that edit to those modules.
- **Class**: C28 VACUOUS SATISFIABILITY WITNESS. Here the witness worked: once the relation was strengthened, it
  checked whether the relation could still be satisfied, and its failure was the signal. The defect is that the
  dev loop ran no gate between the edit and the push.
- **Fix** (7e42453a): the witness calls `sat_h3s_pump(c1)` (h3's pump on an unstarted h3 is the identity) and requires
  what that needs: `h3s_conn_refl(c1)` and no 1-RTT-live Open `c1`. Where the connection is Open with 1-RTT live,
  settle's pump would start h3, so the identity is no witness there. No ensures changed.
- **Catch**: `~/.cache/vgate/vcache quick quictls` (whole crate) caught it before any merge, and verify.sh runs the
  same on merge. Both fail on a red witness, so the class needs no new gate. The process rule: after any
  `tools/sc_rel/*.json` edit, run `quick.sh <crate>/api` (the witness module) alongside the module being filled.
