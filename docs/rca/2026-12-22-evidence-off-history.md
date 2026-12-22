# Closed carryover rows citing a commit outside the history

- **Defect**: rows aud-F6, mem-tls-close, r9a2-p5 and r9a2-sup-body of docs/carryovers.tsv were closed with
  `commit:5f75f2f5`, a commit of the local branch phase-sc-qt2 only. The work was merged as a squash (2d1ca401), so the
  commit is not an ancestor of HEAD and is not on origin. Behind that evidence two rows were no longer true: the CUTOVER
  (56f10630) deleted `quictls::server` with its allowed predicates' witnesses and mutant QT2-M1, and its replacement
  `QuicServerG` states its closes over `v_phase_spec()` and `v_*_refusal`, which the acceptance gate does not match.
- **Escape**: `tools/carryovers.py` asked only that the object exists (`git cat-file -e`), true in the clone that made
  the branch and false in a fresh one. A row's text was never re-read when the code its evidence stood for was deleted.
- **Class**: C3 (carryover in prose or on evidence nobody else can check), as F19's citations of untracked files.
- **Catch**: `tools/carryovers.py` requires a `commit:` evidence to be an ancestor of HEAD, the rule merged roadmap
  phases already had. It is a script because it checks git history, which no proof sees. Limit: an ancestor commit
  whose work is deleted later still passes; `fn:`, `test:` and `doc:` evidence fails then, so prefer those.
- **Rows**: mem-tls-close now cites `fn:feed_tls_post` (with the five `lemma_v_*_refusal_rejects` witnesses restored),
  r9a2-p5 `fn:complete_close_ok`, r9a2-sup-body the restored `tools/mutants/QT2-M1.patch`. aud-F6 is open again; its
  text says what is missing. No other row failed the new check.
- **Evidence**: the changed gate on the old tsv failed with "aud-F6: evidence commit:5f75f2f5 is not a commit in HEAD's
  history"; gate demo "carryovers: a closed row whose commit: is on another branch only" in scripts/gate-demos.sh.
