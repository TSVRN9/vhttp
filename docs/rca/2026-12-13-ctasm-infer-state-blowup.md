# ctasm `infer` states grow as 2^k: ct-front asm= took ~20 GB and the session's machine

Defect: the first `ct-front asm=` runs on the shipped build (CT-ASM C1, 2026-12-13 16:16 and 16:21) reached ~20 GB RSS
and were OOM-killed with the session. Cause (measured with a temporary per-step print in `infer::run`, root
`crypto::p256::p256_ecdh`): a store's abstract post is `judge_mem::store`, which cuts `[lo, h)` out of every interval of
the region (`taint_ops::cut_ivs`: each interval becomes two, empty pieces kept) and appends one interval per byte stored.
`infer` recorded and re-queued those states as they came, so along a path of k stores a state held about 2^k intervals:
5, 18, 44, 96, 200 at steps 1-5, 1.7 M at step 35 (some 80 MB per state, cloned into the entry table and the worklist).
Not a retention bug: the size of one state, per root, along one path.

Fix: `infer_norm::norm_x` puts every state `infer` records (and every join) in normal form: per region, the public claims
as sorted, disjoint, non-adjacent, non-empty intervals. `pub_at` is unchanged (a secret or empty interval claims nothing;
`taint_ops::le` reads memory only through `pub_at`), so the entries are equivalent, and `judge::check_cert` validates them
as before: no spec changed. The same run now peaks at 0.84 GB (the dumps' parse).

How it escaped: `infer` is unproved beyond termination and memory safety by design (check_cert decides), so nothing
bounded its working set, and no ct-front run had a memory cap (ct-check's `hang` caps CPU only); the stub-stage tests
ran on hex fixtures of a few stores.

Class: an unverified analyser stage whose working set is unbounded in its input, run with no memory cap. Catch:
ct-check runs every ct-front invocation through `fhang` (RLIMIT_AS, `CT_FRONT_KIB`, default 6 GiB, under vrun's 7G
scope), so an oversized run fails its allocation and the gate fails, whoever calls it; agents run ct-front and ct-check
only through `~/.cache/vgate/vrun`.
