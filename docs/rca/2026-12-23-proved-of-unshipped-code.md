# A quarter of the `proved:` items named code the server does not run (C4)

- **Defect**: 124 of the 526 `proved:` items in `docs/requirements.md` named an exec fn that `os::main` never reaches: `parse_client_hello`,
  `negotiate`, `parse_frame`, `open_datagram`, `parse_transport_params`, h3's whole-buffer decoders and others. A ticked row said "proved" of code nobody runs.
- **Escape**: the rows were true when written. The shipped path then moved, fn by fn, to budgeted and byte-wise forms, and the old fn
  stayed with its proof, so `tools/requirements.py`, which asks only that the name is a verified fn with an ensures, kept passing.
  `proof_callers.py` knew which exec fns ship but asked it of proof fns alone.
- **Class**: C4, a gate that does not ask what the claim says.
- **Catch**: `tools/proof_callers.py` (`scripts/proof-callers.sh`) fails when a `proved:` item names an exec fn that does not ship, a trait's fn
  shipping with any impl of it. The 17 names left are in `tools/proved-unshipped.txt`, which only shrinks (carryover cl-proved-unshipped). Four demos.
- **Fix**: 60 rows name the shipped fn. For each of the 17 fns they named, its ensures was read beside the shipped one's: the shipped one
  states the same RFC predicate (`rfc_frame_body` and `allowed_frame_body_err`, `rfc_transport_params` and `allowed_tp_err`, `rfc_negotiate`,
  `rfc_open_datagram`, `route_spec`, ..), so no row was false. ClientHello rows name `ServerHandshake::on_crypto_cv_b`, whose
  `spec_on_crypto` reads the message with `rfc_client_hello`.
- **Limits**: the gate asks that the fn ships, not that its ensures says what the row says: that is still read by people. A theorem (a proof fn)
  that a row names is not asked for a shipped fn that uses it.
