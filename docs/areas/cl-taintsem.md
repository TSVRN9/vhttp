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

## The second decision (2026-12-22): the theorem moves to `sem_eff`

The label theorem is proved over `sem`'s runs (`taint_ind::theorem_ni`, `taint_er::theorem_leak`; `taint_lk::theorem_leak_sem` says it of `mir_run`). A review of it found what it cannot
say: `main` never returns, reads its secrets by system calls and runs raw pointers, and `sem` gives such a run no meaning.
`ctmir::sem_eff` (phase-x86-mir) does: a step relation over bytes, objects and system calls, trusted already, under which each of the
14,348 fns the static server reaches has a meaning. Over it the theorem needs no link lemma, no `run_sol` and no `entry_apart`,
and speaks of every prefix of a run:

> Two runs of `rt_start` whose environments differ only in what the secret calls deliver make the same system calls with the same
> bytes, and take the same steps, up to the first released value that differs, or until one of them is undefined.

- **Labels are per byte of an object**, fixed for its life: a number equal in both runs, a secret number, a byte of a pointer
  to a place with given labels, or a byte of the *public world* (equal, and pointers in it stay in it). Everything out of reach of a
  secret is the public world, which needs no shape: 592 of the 5,752 fns reached touch a secret.
- **No aliasing premise.** A pointer that is moved by an unknown amount may go anywhere in its object, so an object holds one kind of
  element, or no secret beside what is sliced. So a secret array is not stored inline beside public fields that are sliced, and an enum's
  variants do not lay a secret over a number that is read. This is a rule on the source, checked; the alternative, pointers that
  carry a range (Stacked Borrows), would add an assumption about std that nothing proves.
- **Two halves.** What evaluation does to the bytes of two runs needs three classes of byte and nothing about where pointers go: a number that
  is equal, a number that may differ, a byte that is equal and may be a pointer's. Where a pointer goes concerns one run, as pointers are
  equal in both. So each rule has a lemma on two runs over the classes, and one on a single run over the labels.
- **A release is a scalar** returned by a named fn (`crypto::ct::declassify*`), so no memory changes its label.

## The policy

`tools/leak-policy.txt` is all the theorem is told of the server.

- **Two sources**: what the kernel gives while `shell::host::read_key` or `shell::host::draw_secret` runs. The draws that are sent in
  clear (the ServerHello random, connection IDs, PATH_CHALLENGE data, the server's reset tokens) are drawn apart, by a fn that is no
  source. The server's reset tokens are thus public to the theorem; RFC 9000 section 10.3 keeps them from others until the connection ends.
- **A release for each rule**: `byteq::release::release::<R>` and `value::<R>` take a proof that the value is what rule `R` states, a spec
  fn of the protocol. The rules are in `crates/*/src/rules.rs`, each with the RFC text that makes its value public. An unlisted rule is
  not released, so a new one needs a line here. `crypto::ct::declassify` is the same with its rules in `ct.rs`.
- **The attacker** is the client: a packet it made is public once opened, and what the server seals is public once sealed.

## Order

1. **Done.** The label theorem over `sem`: the rules, and the proof method (one labelling per fn instance, control never on a secret).
2. A search for the byte labels over the static dump, to settle the rules on the real program; the source changes it asks for.
3. **Done.** The rules and the theorem over `sem_eff`, rule by rule.
4. **Done** (`leak_xd::x_secrets`)**.** The verified exec check of a certificate, with the entry's labels, the sources and the releases fixed by its statement.
5. **Done.** Sources where the bytes enter and releases by proof (COORD-CT174): the policy above. bind-retry's token key is one of
   `draw_secret`'s bytes.
6. ct-check runs it in place of the taint tables; `taint.txt`, its ratchet, `taint*.rs`'s tables and the theorem over `sem` go.
