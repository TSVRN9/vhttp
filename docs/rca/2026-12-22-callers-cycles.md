# The uncalled-lemma gate asked for a caller, not for a path from something that matters (phase cl-callgraph; 2026-12-22)

Status: fixed on phase-cl-callgraph; what the new check found is open as `cl-proof-unshipped`. Class C30 (its REMAINING GAP "a caller that is
itself uncalled counts"). The shape: a gate that checks a local property (one edge in) where the claim is a global one (used).

- **Defect.** `tools/proof_callers.py` passed a proof fn when anything outside its own body called it. On phase-cl-taintsem `lemma_ni_run`,
  `lemma_ni_block` and `lemma_ni_term` call each other and nothing else calls them: each had a caller, and the gate passed. Such a group is
  checked by Verus only against itself, so a premise gone unsatisfiable elsewhere shows nowhere (C30's own harm).
- **Extent.** On phase-cl-taintsem (7bbe6d80) 101 proof fns are in or under closed groups: all of `ctmir::taint_ind` and `ctmir::taint_lk`, not
  the three reported. On phase-cl-base10 (0e1ea4e8) there are none. There the wider form of the gap is the finding: 238 proof fns
  hang only on exec fns that nothing shipped reaches (below), because any exec fn counted as a caller.
- **Escape.** The gate's own doc named the limit ("a caller that is itself uncalled counts") and the catalog repeated it as a
  remaining gap, with no demo of the wrong pass and no measure of its size. A self-recursive lemma was caught
  (2026-12-22-callers-bare-names.md), which read as cycles being covered; a cycle of two was never tried.
- **Fix.** The gate builds the call graph and asks for a path from a root. Roots: exec fns that ship (reached from the `main` of `os`, of its
  `textgate` example or of `tools/ct-front`), proof fns cited as closing evidence (TRUSTED.md, `proved:` in requirements.md, a closed carryover's `fn:`),
  a trait's obligations, `via` lemmas, `*_rejects` witnesses, and the lines of tools/proof-uncalled.txt. Having a caller is still asked too, so nothing
  that failed before passes now. A closed group fails whole, by name, and no list excuses it.
- **What it found.** No proof in a closed group on this tree. The 238 under unshipped exec fns are named in tools/proof-unshipped.txt, reported and
  not failing; a new one fails, so does a line whose proof ships now, and so does a list longer than MAX_UNSHIPPED (237: `lemma_fields_size_prefix`
  went with its unused holder). `python3 -I tools/proof_callers.py . --unshipped` groups them by holder:

| holder | proofs | what it is |
|---|---|---|
| `ctmir::sem_sanity::sanity_*` | 119 | witnesses that the MIR semantics means what it says, written as exec fns that nothing calls. As proof fns they would need a line and a reason in proof-uncalled.txt, as ctcore's `sanity_*` have |
| `quic` `sat_*` | 43 | satisfiability witnesses of ConnApi and of a recorded step, exec fns for the same reason |
| others | 76 | whole-buffer or budget-less twins only tests call (`tls::flight`, `quic::pipeline::*_b`, `h3::frame::parse_settings`), and API steps the shell never takes (`shutdown`, `send_body`, `refeed`, Retry tokens) |

  The API steps are the ones to read first: a proof there is about behaviour the server does not have. No GOAWAY is ever sent
  (`H3Conn::shutdown_into_b`, `H3ServerG::goaway`: 12 proofs), and no Retry token is made or checked (`RetryKey::check`: 7; `bind-retry`).
- **Evidence.** `scripts/gate-demos.sh`: a cycle of two and one of three with a leaf fail; the same cycle passes when a listed proof, an exec fn, TRUSTED.md,
  a requirement or a closed carryover names it, and fails when only an open carryover does; a proof under an exec fn no `main` reaches fails unless named, and a list one line over the cap fails.
  "Does not ship" was compared with the linker: of the exec fns the script calls unshipped, none is a symbol of the debug builds of
  `os`, `textgate` and `ct-front` (`nm`), two same-named methods of other types aside.
- **Limits.** The gate stays an unproved script over text and carries no guarantee. An unsettled call counts an exec fn as shipped, so it may
  miss, and a citation counts whatever its sentence says. `#[cfg]` is not read.
