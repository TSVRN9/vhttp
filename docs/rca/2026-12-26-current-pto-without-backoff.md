# The current PTO without its backoff (MM-180, cl-wake, 2026-12-26)

**Withdrawn (cl-falsify, 2026-12-27)**: the statement was right and the server wrong. With the backoff the end of the idle timeout moves past each next probe, and a client that is gone is kept for ever; quinn, quiche and ngtcp2 count no backoff there. `kept_for`, `idle_end` and the
connection's `pto_max` have none now, and the critics named below are replaced by `critic::acts::lemma_idle_with_backoff_rejects` and `lemma_end_with_backoff_rejects`: see 2026-12-26-idle-timeout-that-never-comes.md. What follows is as it was written.

- **Defect**: `master::kept_for` had three times the PTO of the base period. RFC 9000 §10.1 and §10.2 say "the current" PTO, and RFC 9002 §6.2.1 doubles that with each PTO that expired. So `due_at` (Duty::Wake) refused a lawful server, ours: idle after a
  PTO, with a short idle timeout, it sleeps until `3 * PTO << pto_count`; and the same when it closes after a PTO, as its closing period has the backoff, too. `gone_ok` accepted the reverse, a server that drops an idle connection after three PTOs
  without the backoff, which breaks the MUST of §10.1.
- **Escape**: the two bounds were written by one formula, and the backoff was thought of where a PTO is scheduled only (`pto_at`). The row that found it (mm-wake-backoff) said that the closing period has no backoff; nobody had read `pto_spec` for it.
- **Class**: C6, a statement that leaves out what the RFC's own word refers to ("current").
- **Fix**: `kept_for` multiplies by `pow2(pto_count(..))`, in both bounds. `idle_end` (proved of the lives) lies between them.
- **Catch**: `critic::acts::lemma_idle_without_backoff_rejects` and `lemma_end_without_backoff_rejects` (what the old upper bound refused); `critic::gone::lemma_idle_up` now has every idle ground of `gone_ok` as one of `waited_at`, with no "if no PTO expired".
- **Evidence**: with the old `kept_for` the two critic lemmas are false for every `pto_count > 0` and `lemma_idle_up` needs its old premise back.
- **Sweep**: the other readers of a PTO in crates/shell/src/master: `pto_at` and `idle_end` have the backoff, and persistent congestion has none by RFC 9002 §7.6.1. `waits_until` (how long the answer to a challenge is waited for, RFC 9000 §8.2.4: "the
  current PTO") lacks it, too, and `current_path` follows it: open, row mm-path-backoff.
- **Again, in a merge (2026-12-27)**: cl-redteam mended the same clause in `idle_at` (MM-170), this branch in `kept_for`, which `idle_at` calls. The two merged clean, with the backoff twice in the upper bound, and every proof would have passed: a looser bound breaks none. Now it is in `kept_for` alone, and `critic::acts::lemma_idle_backoff_twice_rejects` holds the bound from above.
