# WIP snapshot (cl-acts-paths), 05:24 UTC: unverified, not for merge

Subagents' work as of now, one patch each (apply with `git apply --3way` on the base named in heads.txt).
- ack-path.patch: row dq-ack-path. First commit (time threshold on the active path, step relation says which) committed by its agent; the rest is mid-edit.
- path-id.patch: row mm-path-act (1): the server answers a client back with an ID of ours with that address's DCID. Committed; checks as its agent reports, not yet reviewed.
- path-critic.patch: holes in the path clauses: a critic (no Act::Path to an unusable address), an RCA and five open rows. Committed; not yet reviewed.
- chal-lost.patch: row mm-chal-lost, server resends a lost PATH_CHALLENGE and keeps several data. Mid-edit, not verified.
Verified and handed over without these: 0b442cf32 (Ready: d4415ab1a).

Update 05:27 UTC: chal-lost.patch is now the agent's WIP commit (base 081d1b3f8). A path keeps up to 3 earlier challenges, any answer is taken, a leave a PTO or
more after the last one asks anew. Left: no PTO timer; a loss recovery declares never reaches the path table (so mm-chal-lost stays open); a further challenge
restarts the three PTOs; whole quic not verified (out of memory), new test never run, quictls and shell not run, PATH_BYTES 152 -> 184.
