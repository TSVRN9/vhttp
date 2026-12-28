# The theorem was about a server with any transport parameters (C6)

**Defect.** `host::served_by` had `exists cfg`, and tied `cfg.chains` alone to the operator's files. `cfg.params` was free, so the statement held of a server for some parameters nobody named: where `master` measures against
`cfg.params` (the idle timeout, the stream and data limits), a run with an idle timeout of a year or without a data limit had its witness.

**Escape.** `local_tp` proves what the parameters must be able to do (`own_tp_ok`, `params_ok`, `params_wide`: lower bounds), and those reached `Server::boot`. That the values are the shipped ones was nowhere said.

**Class.** C6, a free witness: a field of a configuration under an `exists`. The fields of `SpecConfig`: `chains` is the files' (`config_of`), `params` is now `shipped_tp`, `retry_key` and `reset_key` are the first draw's
(`master::key_drawn`), `tp` is read by no clause.

**Fix.** `tp_ids::shipped_tp` writes every parameter out in numbers; `local_tp`, `Units::boot` and `Server::boot` ensure it, and `course::course_of`, which `served_by` has and every wait
requires, has `cfg.params@ == shipped_tp()`.

**Catch.** The conjunct: a constant changed in `quic` fails `local_tp` until `shipped_tp` says the same. `host::lemma_served_by_rejects`: another idle timeout, or a larger window, is refused.

**Evidence.** Before the fix `served_by` did not mention `params`, so that lemma could not be proved.
