# RFC-quantity resolver gaps found by the VIR shadow (2026-11-16, phase 9b4 Task 3)

9b4 Task 3 built `tools/vir.py`, which reads Verus's resolved VIR, and `tools/rfcq_shadow.py`. The shadow compares,
for each root of `tools/rfc-quantity-allow.txt`, the item set that 9b2's text resolver hashes into the root's digest
(`tools/rfc_quantity.py` at phase-9b2 40d3b46) with VIR's item set. In each gap below, an edit to text that a root's
vouches rest on moves no digest, so the edit would not force a re-review. Gaps 1 and 2 are 9b2's. Gap 3 is shared by
both resolvers.

## 1. A method call resolved by name to the wrong fn (9b2)

- **Defect**:
  - `QuicServer::conn_spec`'s body `self.h3.conn_spec()` (quictls/src/server.rs:423) calls `H3Server::conn_spec`
    (quic/src/h3_server.rs:326).
  - 9b2's `callees_any` resolves a method by its name: it keeps the candidates from the caller's crate (`cand = same-crate
    or cand`), then takes `cand[:1]`. Here that is `QuicServer::conn_spec` itself.
  - So the digests of `superseded_allowed_err` and `key_changes_allowed_err` never hash `H3Server::conn_spec`. Yet the
    vouches at quictls/src/server.rs:86 and :317 say "QuicServer::conn_spec is h3.conn_spec()".
- **Escape**:
  - 9b2 fails closed on an ambiguity only within one crate. A same-named method of another crate's type is shadowed
    silently.
  - No demo had a method name shared across crates.
  - This is the defect family of `2026-11-13-gate-scan-scope.md` on phase-9b2: text resolution standing in for the
    compiler's.
- **Class**: C8, the gate's own name resolution (cat-rfcq-resolve).
- **Catch**:
  - The VIR switch (9b4 Task 4) resolves a method by its receiver's type. VIR's `CallTargetKind DynamicResolved
    :resolved` and static targets give the fn that actually runs.
  - Until the switch, `scripts/rfcq-shadow.sh` fails on any unexplained difference. Its `9b2-miss:` class is checked:
    9b2's `callees_any`, replayed on every 9b2-walked VIR caller, must not name the item.
- **Evidence**:
  - `tools/vir.py --selftest`: "a method call resolves by its receiver's type", where `W::conn_spec`'s
    `self.u.conn_spec()` reaches `U::conn_spec`.
  - `tools/gate-demos/vir/diff-explained.txt`, the two `9b2-miss:` lines.
  - Task 4 adds the two-crate demo, which shows 9b2's wrong resolution.

## 2. The View impl behind an implicit `@` is never hashed (9b2)

- **Defect**:
  - `@` on a workspace type calls that type's `View::view` impl, and its text names no call. 9b2's `chain()` records a
    `view` accessor, and `digest()` never follows it.
  - Unhashed: `HandshakeIds::view` (under `quictls::server::tp_allowed_err`, through `client_scid_spec`'s `self.ids@`),
    plus `ServerHandshake::view`, `HsReader::view`, `ClientHello::view` and `KeyShareEntry::view` (under
    `key_changes_allowed_err`).
- **Escape**: the text resolver reads only written names. An implicit call has none, so no text-side rule can be
  missing it.
- **Class**: C8 (cat-rfcq-resolve).
- **Catch**:
  - VIR names the impl, whether statically resolved (`:resolved`) or named in `:impl_paths` (gap 3). `vir.py`'s
    `reach` follows it.
  - The shadow's `view:` class is checked: the item must implement `vstd::view::View::view`.
  - D4's text/VIR cross-check must leave these calls out of the comparison, keyed by `implements`, but keep them in the
    digest set.
- **Evidence**: `tools/vir.py --selftest`: "`@` on a workspace type reaches its View impl", plus the `view:` lines of
  diff-explained.txt.

## 3. A workspace impl run inside a vstd generic is named only in `:impl_paths` (both resolvers)

- **Defect**:
  - `ClientHello::view` (tls/src/client_hello.rs:195) does `self.key_shares.deep_view()`. VIR resolves that call to
    vstd's `impl<T: DeepView> DeepView for Option<T>` (`vstd::view::impl&%15::deep_view`, an external path).
  - The code that runs for the elements is `KeyShareEntry`'s DeepView impl (tls/src/ch_ext.rs:28), whose `self@` runs
    `KeyShareEntry::view`. VIR names that impl only as an atom: `:impl_paths ((ImplPath TraitImplPath
    tls::ch_ext::impl&%5) ..)`.
  - `vir.py` at d358354 classified only `(Fun ..)` nodes, so it never saw the atom and nothing failed. 9b2 misses it too
    (gap 2), so the shadow showed no difference.
  - An edit to `KeyShareEntry::deep_view` or `KeyShareEntry::view` would have moved no digest under either resolver,
    although `key_changes_allowed_err`'s vouched value rests on both.
  - Found by the Task 3 review, not by the shadow.
- **Escape**:
  - The reader's fail-closed whitelist covered the contexts of `(Fun ..)` nodes, and the survey behind it looked only at
    those. An item can also be named by an atom: an impl path.
  - The shadow compares two resolvers, so it cannot see what both miss. "Every difference explained" is not
    completeness.
  - Neither the report nor the shadow's doc said so. The first RCA draft claimed the VIR switch closes gap 2 "by
    construction", which is false for impls reached through vstd generics.
- **Class**: C8 (cat-rfcq-resolve), and a fail-open reader (C4 family: a gate whose input classification was not
  exhaustive).
- **Catch**:
  - **Impl paths now count.** `refs` records every `ImplPath TraitImplPath P` whose first segment is a workspace crate.
    `reach` pulls every fn of that impl into the set when the record is followed; over-inclusion is safe for a digest.
    An impl with no fn in any log fails.
  - **Every workspace atom is classified.** Every atom that names a workspace path now needs a known context, or the
    load fails. The known contexts are a datatype `Dt Path`, a module (`:owning_module`, `:restricted_to`,
    `module_id`), a record's own `:impl_path`, a `trait_impl` declaration, and `ImplPath TraitImplPath`. All
    workspace-path atoms in the quic, quictls, h3 and tls logs were surveyed.
  - **The shadow's doc states its limit**, and the `impl-path:` class is checked.
- **Evidence**:
  - `tools/vir.py --selftest`: "a workspace impl run inside a vstd generic (`Option<Vec<Z>>.deep_view()` ...)". The
    reader at d358354 gives `{deep_allowed_err}` on that fixture root, and the fixed reader gives the root plus
    `Z::deep_view`, `Z::view` and `a::X`.
  - The selftest also has "an atom naming a workspace path in an unknown context fails closed" and "a workspace impl run
    through with no fn in any log fails closed".
  - In diff-explained.txt, the `impl-path:` line for `KeyShareEntry::deep_view` and the `view:` line for
    `KeyShareEntry::view`.

## Closed (cl-rfcq, 2026-12-22)

- `tools/rfcq_types.py` types a receiver from the text (parameters, fields, returns, `let`s, patterns, constants); the gate
  uses the type only to narrow, so an untyped receiver hashes every method of the name. Gaps 1-3 each have a demo in
  `scripts/gate-demos.sh` ("the hidden body changes") that the former gate passes.
- Three more gaps of the same class, found while closing these: crypto's spec fns were never hashed
  (`scan()` skips the crate, and an unresolved name was taken for vstd's); a pinned spec fn's method calls were not
  followed; `..f()` was read as a method call and dropped. Seven roots' digests changed, all by added text.
- Checked once against Verus's VIR logs of quic, quictls, h3 and tls (no log of crypto, loader or shell): for every hashed
  body, each spec fn VIR says it runs is hashed too, but for `decreases` and `via` clauses. Not a standing check:
  `tools/vir.py` refuses today's logs (an associated-type projection, `Typ Projection :trait_path`).

## Not a defect of either resolver: constants in type positions

- **What VIR loses.** A constant used as an array length (`rand: &[u8; RAND_LEN]` in `Connection::accept`) or as a
  const-generic argument is evaluated before VIR. It appears only as `Typ ConstInt N`, which looks the same as a
  literal.
- **Consequence.** `vir.py` cannot see it, and its module doc says so. The selftest pins it: `[u8; c::N]` puts `c::N`
  in no item's constants. So D4's text-side cross-check of each fn's constants carries the weight here, and Task 4
  cannot drop it unnoticed.
