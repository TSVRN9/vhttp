# A client whose address changes often is shut out for good (C6)

**Defect.** A connection keeps the first MAX_PATHS client addresses for its whole life. A datagram from one more address is dropped, and so is every later one: the client
stalls until its idle timeout. With MAX_PATHS = 4 the fourth change of address did it. Reproduced with quic-go behind a NAT that takes a new port every
400 ms, and with aioquic migrating on purpose, with and without a new connection ID. A phone, or a NAT with a short UDP timeout, does this within a normal session.
RFC 9000 §9.3 has the server follow the client to the address of its newest non-probing packet; it knows no number of moves after which that ends.

**How the theorem missed it.** It allows the drop. `theorem::path_of` says "one it already has, or a free one", `paths_full` names the case where there is none, and
`master::progress::takes_from` owes an answer only while `addrs.len() < MAX_PATHS`. The clause was written from the code's limit (row aud-s6), and the row described
the limit as an attack: somebody on the path who forwards packets from false addresses. Read that way it asks for an eviction of paths *not validated*, and
that is what was built (`first_evictable`, `conn_evicts`, `rec_step_validated`, `drop_ok`; row sc-cf-path-evict, not wired). But a client that really moves answers each
PATH_CHALLENGE. All its old paths are validated, none is evictable by that rule, and wiring it as designed would have closed the row and left the client dead.

**Class.** C6 (a statement that a server failing its client meets): a limit of the implementation stated as if the RFC gave it; and a row whose text gave one cause of the symptom and hid the commoner one.

**Fix.** MAX_PATHS is 16: a connection follows its client over fifteen changes of address, and the sixteenth is still shut out. The table, the recovery's slots and
the shell's addresses grew with it; `sat_conn_evicts` has its full table of sixteen; costs that were written as numbers (`find_slot`, `pump_front`, `assign_owed`,
`rewrite_stale`, `Paths::drop_work`) are now MAX_PATHS's. In the shell the scan of a slot's addresses is charged 40 for each path
(`PATH_SCAN`), which one unit's table work holds (`SHELL_OPS`, 0x300, 0x100 before; no share of a turn grew). No contract got weaker: `takes_from`, `path_of` and `paths_full` say MAX_PATHS, so each promises more than before.
A connection may hold 3 kB more (`small_mem`), within `conn_mem_cap` as it was.

**Catch.** `takes_from` is the clause: with it a server that keeps fewer than sixteen addresses does not verify. The behaviour is a
test too: `rebound_client` (crates/shell/tests/respond_g.rs), sixteen requests from sixteen ports, each PATH_CHALLENGE answered; with the old table it fails at the fifth.

**Left.** The class is not closed: a bound of sixteen is a bound still. Row sc-cf-path-evict now says so, with the rule put right: the victim must be the oldest path that is
neither active nor the last one validated (the one §9.3.2 falls back to), *validated or not*, or a moving client is not helped at all; `drop_ok`, `evict_ok` and
`first_evictable` refuse a validated victim today and must change first.
