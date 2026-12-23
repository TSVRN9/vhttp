# A std call replaced by our own generic fn lost its constant-time label (2026-12-23)

- **Defect**: `quic::pkt_ct::seal_ct` was refused by the constant-time check (`ArgLabel`): it hands secret-derived bytes to
  `byteq::paid::Room::push`, put there in place of `Vec::push` so that each byte is ticked. The std fn's secret arguments are known
  to the checker (`ctmir::sem`); ours has a body, whose parameters are public unless `#[ct::secret]` says otherwise. The code was as
  constant-time as before; the proof of it was gone.
- **Escape**: Verus, the tests and `prepush.sh` do not run `scripts/ct-check.sh`, and the change was offered without it. The check
  did refuse, at its first run after.
- **Class**: a change made for one check (cost) takes a construct out of what another check (constant time) covers. Its variant:
  a `#[ct::secret]` on a method of a generic type is matched by plain name and finds nothing (`Room::<T>::push`), so it looks
  labelled and is not.
- **Fix**: `byteq::paid::{push_ct, bytes}`, plain fns with labelled parameters; `seal_ct` calls these.
- **Catch**: the claim stage of `ct-check.sh` compares every root's verdict with `expected-*.txt`, so a refused root stops it: it is
  what found this. An offer that touches a labelled crate needs that run, and the area's plan lists it beside `prepush.sh`.
- **Peers**: BoringSSL and AWS-LC mark secrets for valgrind at run time, so a new helper on the path is covered only if a test
  drives it; here every root is proved, and the cost is that a helper must carry its label.
