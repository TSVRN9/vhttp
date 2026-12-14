# Gaps written into comments as tagless "limits" (found 2026-12-07 by the comment audit; closed by COMMENT-FIX)

- **Defect**:
  - 69 `ponytail:` / `shortcut:` comments in crates/ (1 more in scripts/gen_tables.py) stated a limit and the condition for
    raising it ("raise if", "if profiling shows it", "before production"); 6 cited a tracker.
  - About 40 of them were plain performance notes. The rest recorded a gap against a rule with no row:
    - rule 7: `Vec::remove(0)`, `insert(0, ..)` and `split_off` on exec queues (path.rs, cid.rs, h3_server.rs,
      server/src/lib.rs), and an O(inflight x 65) scan per ACK frame (sent.rs);
    - conformance: unknown transport-parameter duplicates (tp.rs, RFC 9000 §7.4), a changed unknown extension in the
      second ClientHello (server.rs, RFC 8446 §4.1.2), no Stateless Reset sender (stateless.rs);
    - limits chosen by observation: the 64 KiB handshake body and 16 KiB CRYPTO buffer
      (docs/rca/2026-12-08-clienthello-size.md), ACK range caps, paths never evicted;
    - proof gaps: the ECDSA-only iff of `build_flight` (rlimit), the HKDF salt equality "checked by test";
    - probability escapes (flight.rs, server.rs, conn/tls.rs).
  - Other text said the opposite of the trust list: tools/cost_charge.py "a sanity check accepted until this script is
    retired" against TRUSTED.md's "Open work, not accepted"; route/mod.rs and server/src/lib.rs "a random-keyed SipHash
    index before production" after the index was built (route/table.rs); duvet exception reasons resting on the shell and
    kernel (server/src/lib.rs) or on a TRUSTED.md row that does not exist (conn/tx_build.rs).
- **Escape**:
  - The `shortcut: <the limit>, <when to upgrade>` form (the ponytail hook's template) names a limit and an upgrade
    trigger, and nothing checks that the limit breaks no rule or that a row owns the upgrade. The 2026-11-13 RCA
    (docs/rca/2026-11-13-byte-buffers.md) found the same comments as the escape of class C15 and closed it for byte
    buffers by a proof; the template itself stayed, and grew back from 3 to 69.
  - `scripts/carryovers.sh` checked a cited id, never that a gap cites one. A comment citing no row passed every gate.
  - Exception reasons and tool headers were free text, so "Phase 6 closes it" and "accepted until retired" needed no row.
- **Class**: C29 (a gap, deferral or weakened claim recorded in prose with no tracker; the prose itself is the escape).
- **Catch**:
  - `tools/comment_gate.py`, run by `scripts/carryovers.sh` (so by quick.sh, verify.sh and cheapgates), fails on:
    - `ponytail:`, `shortcut:`, `raise if`, `if profiling`, `accepted until`, `sanity check accepted` in a crates, tools or
      scripts comment that cites no open `carryover <id>` (a comment citing only closed rows fails too);
    - a duvet exception reason naming Phase, TRUSTED, until or kernel that cites neither an open row nor
      `TRUSTED.md "<text>"` found in TRUSTED.md;
    - `.remove(0)`, `.insert(0, ..)`, `.split_off(` and `.drain(..k)` on exec statements of quic, h3, tls, quictls and
      server, unless `tools/comment-allow.txt` lists the line against an open row (an entry that matches nothing fails);
    - `not proved`, `checked by test`, `by review` in a comment with neither `TRUSTED.md` nor an open row;
    - `accepted` in a tools or scripts .py/.sh comment about a file TRUSTED.md lists on an `Open work` line.
  - tools/carryovers.py already fails a crates/*/src comment that cites a closed or missing row after `carryover`.
  - Verus is not the catch: these are statements about prose. The gate is an unproved text check and carries no
    guarantee (rule 10); the gaps it stops hiding are the open rows `sc-cf-*` it points at.
- **Evidence**: the gate demos in scripts/gate-demos.sh ("comment gate: ..."), each phrase, the closed-row, exception,
  shift, not-proved and accepted cases failing on a bad fixture and passing on its repaired twin. The same gate fails on
  the tree before COMMENT-FIX (ban findings for the 69 comments, 5 exception, 10 shift, 3 not-proved and 1 accepted finding).
- **Not covered**: a gap stated in other words ("for now", "only", "interim") passes; the gate lists known phrases. The
  tools allowlists' reasons (taint.txt, wallclock-allow.txt) and the 175 rfc-quantity vouches are reviewer-asserted claims
  the gate does not read; TRUSTED.md names them (row 72, row 103). Findings inside crates/quic/src/conn/** wait on
  QC6-CUT2 and H34F2 (`sc-cf-conn-comments`).
