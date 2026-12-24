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

Measured with a prototype (not a gate) on the static dump, key file and ECDHE secret as sources: two sinks are left, the Finished check's accept bit and
`flight_kx_b`'s; three enums (`TlsEvent`, two `Result`s) and four structs (`HsSecrets`, `KeyPair`, `ServerHandshake`, `QuicServerG`) mix secrets with public data.

## Order

1. **Done.** The label theorem over `sem`: the rules, and the proof method (one labelling per fn instance, control never on a secret).
2. A search for the byte labels over the static dump, to settle the rules on the real program; the source changes it asks for.
3. The rules and the theorem over `sem_eff`, rule by rule. The half on two runs is proved (`leak_ni::theorem_quiet`, on the branch
   `claude/http3-taint-semantics-kcnua5` until `sem_eff` lands): two runs show the same up to the first release that differs, if one run
   meets the rules at some byte classes. The half on one run, that a checked certificate gives those classes, is open.
4. The verified exec check of a certificate, with the entry's labels, the sources and the releases fixed by its statement.
5. Sources where the bytes enter (`Io::random` split by what is sent in clear, the key file) and releases by proof: the
   released value is the RFC's function of what was opened or sealed (COORD-CT174; bind-retry's token key as a source).
6. ct-check runs it in place of the taint tables; `taint.txt`, its ratchet, `taint*.rs`'s tables and the theorem over `sem` go.
