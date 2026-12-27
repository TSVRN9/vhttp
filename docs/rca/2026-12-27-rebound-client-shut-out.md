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
