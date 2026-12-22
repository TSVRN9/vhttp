# Area cl-taintsem: secrets never reach what an attacker sees

**End state.** One noninterference theorem over the MIR semantics for the shipped server: two runs that differ only in
secrets leak the same trace, up to the values the policy releases, and the policy's only input is what the RFCs make public.
No reviewed `exclude`, `public`, `length` or `verdict` line.

## The decision (2026-12-22): labels instead of taint tables

Today's check (`taint*.rs`) keeps one bit per local, joined over all callers, and adds tables for tags, addresses, accept
bits and pointer origins to win some precision back. Two things follow. Its rules need a frame lemma, a dependency lemma and
an argument that a dropped place is dead before `drop_rule` or `call_rule` can hold (docs/rca/2026-12-22-taint-drop-back.md:
without its `dfree` case the drop rule fails 11 shipped fns, with it the rule rests on that argument). And it cannot follow
a secret held in a struct: with the handshake secret as a source it reached 1,617 fns and failed on 531 (sc-ct-taint-sources).

The replacement is a **label typing with a certificate**. Every location of a run has one label, a tree over its value: public,
secret, or the labels of its parts. Copies go up in the labels, a `&mut`'s label is exactly its pointee's, and no secret may
decide a branch, an index, a division, a shift amount or a size. So both runs take one path, and lengths, variants and
pointers are always equal: no tag, address, length or origin table. A fn is checked once per labelling it is called with
(an *instance*), so a callee leaves its caller's labels as they are: no frame lemma, no dependency lemma, no drop case. The
labelling is found by untrusted code and checked by verified code.

**Evidence** (a Python prototype, not a gate, over one dump of `os-bin` built with every crate's MIR encoded: 17,373 bodies,
no body missing but panics, intrinsics and the OS's own calls). Sources: the key file and the ECDHE secret, so every key derived
from it. Releases: the crypto roots' public outputs (signatures, public keys, ciphertext, opened plaintext, the key file's
shapes and accept bits). It finds the PEM label compare, the RSA modulus's bit length, the Finished check's accept bit,
`KeyPhase::select`, and std's byte copies, which it has no rule for. With the key file alone, no std fn, drop glue or `tls::config` fn is left of
the 28 `exclude` lines.

## Order

1. `lab*.rs`: labels, the typing rules, and the theorem over `taint_nr::nrun`: an accepted instance is noninterferent.
2. The verified exec checker of a certificate, and the search for one.
3. One whole-program dump for the check: a body missing outside a fixed list of panics, intrinsics and OS calls fails.
4. Sources where the bytes enter (`Io::random` split by what is sent in clear, the key file) and releases by proof: the
   released value is the RFC's function of what was opened or sealed (COORD-CT174; bind-retry's token key as a source).
5. ct-check runs it in place of the taint tables; `taint.txt`, its ratchet and `taint*.rs`'s tables go.
6. The runs outside the subset (raw pointers, `Box`, closures: row sc-ct-taint-sem point (a)): the semantics grows until
   every block the server reaches is covered; until then the check counts the blocks that are not, and the count only falls.
7. The link from the observed runs to `sem::mir_run` (points (b), (c), (f)).

What stays from the first design: `taint_nr` (runs with one memory), `taint_lp`/`taint_lk` (their link to `mir_run`).
`taint_ni`/`taint_ind` state the theorem for the old tables; they go with the tables, unproved rules and all.
