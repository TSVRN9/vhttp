# The rfc-quantity digest stopped covering a pinned predicate's body when the predicate was split into parts (phase sc, Task 12)

Status: fixed in tools/rfc_quantity.py (`Gate.digest`). Demo "rfc-quantity: a pinned spec fn's part edited". C4.

- **Defect**:
  - A root's digest hashes its walk and the text of its `pin` fns. Before the fix, it hashed a pinned fn's text
    only, not the fns that text calls.
  - Task 12 split `QuicServer::core_ok`, pinned by `superseded_allowed_err` and `key_changes_allowed_err`, into seven
    opaque parts. `core_ok`'s text became `wf_h3(..) && .. && wf_stash(..)`.
  - The facts the §4.1.3 vouches rest on, such as `init_end == fed_i` in `wf_init`, moved into the parts' bodies,
    outside both digests. An edit to `parts.rs` would ask for no re-review.
- **Escape**:
  - The pin rule was written for monolithic predicates.
  - The split was a sanctioned refactor (design §8.1, form C). No check related a pinned fn's text to the text it
    stands for.
  - The integrator found it while checking whether the root digests' change was a pure move.
- **Class**: C4 GATE-FAIL-OPEN, in the form "coverage keyed on a text whose meaning lives elsewhere".
- **Catch**:
  - `digest()` now follows a pinned spec or proof fn's free-fn callees transitively and hashes them too.
  - Limits:
    - method calls in a pinned fn (`self.h3.wf()`) do not resolve by name and are not followed;
    - a pinned exec fn is hashed alone, as before.
  - The demo splits the fixture's pinned `recv_inv` into a part, re-pins, edits the part, and the gate fails.
- **Also in this change (owner, 2026-12-03).** The allowlist, the open ratchet and the digests use path-independent
  keys (`crate::Type::fn`, or `crate::fn` for a free fn unique in its crate; tools/acceptance.py `pinned_keys`), so a
  fn moved between modules keeps its lines and its digest.
