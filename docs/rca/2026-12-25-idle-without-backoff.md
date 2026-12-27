# The idle end left out the PTO backoff, and bytes past a stream's end were owed a reading (MM-170, MM-151, cl-owes3, 2026-12-25)

Found by cl-owes3, reading `due_at` against r7's `idled::idle_end` (MM-170) and from cl-r8's findings (MM-151).

**MM-150 is withdrawn** (2026-12-27): the refusal was right and the server at fault, docs/rca/2026-12-26-idle-timeout-that-never-comes.md. `kept_for` has no backoff now, and `lemma_backed_off_idle_rejects` is gone. MM-151 stands.

- **Defect**, by clause, with the history it judged wrong:
  1. `kept_for` with `long` (MM-170) was three times the longest PTO of the paths, with no backoff. RFC 9000 §10.1 has the idle period be at least three times the *current* PTO, and RFC 9002 §6.2.1 doubles the PTO at each
     timeout. A client falls silent, the server's probes time out, and three of the doubled PTO pass the idle timeout of the parameters: our server waits until then, and `due_at` had it wake sooner.
  2. `Duty::Read` (MM-151) owed a reading of bytes that came past the end of a stream already read to its end. RFC 9000 §4.5 does not make an endpoint close for them.
- **Escape**: `asleep_ok` is an open clause, so no proof of ours met it. The good runs of the critics have no probe timeout and no byte past an end.
- **Class**: C6, a clause of the statement stricter than the RFC.
- **Fix**: the `long` bound of `idle_at` is multiplied by `pow2(pto_count(..))` (at first in `kept_for`, so of a closing connection too, which has no backoff; cl-redteam found the same as MM-170). It bounds `due_at` alone, from above; the lower bound of `gone_ok` (`long` false) is as it was. `debt` of `Duty::Read` asks `!h3_read(a, id).1`.
- **Catch**: `critic/held.rs`. `lemma_backed_off_idle_rejects` and `lemma_past_end_owed_rejects` accept the two histories; `lemma_idle_overslept_rejects` still refuses a server that sleeps past the longer end.
- **Not proved**: that our own lives keep the `Wake` duty (row owes-lift).
