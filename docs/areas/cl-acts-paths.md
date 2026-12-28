# cl-acts-paths: what recovery's acts still lack of several paths

## mm-left-outlived: closed
The statement, not the server: a challenge that went to a path no longer ago than three of the longest PTOs before the client left it is a
validation underway (RFC 9000 §8.2.4, §9.3): `master::underway`, asked by `owes_left` at the act that left.
`critic::debt::lemma_left_outlived_rejects` refuses the old rule; `lemma_left_path_unasked_rejects` still refuses a server that left a path
with none underway.

## mm-dropped-act: closed, its premise was false
No running server evicts a path. `Paths::evict_for_new` and `replace_path` have no caller in a connection or in the shell:
a step of a connection keeps every path it held (`conn_paths_kept`, and `conn_paths_within` of a datagram, in quic's `conn_step` relations),
and a slot's address of a path only goes in, never changes (`theorem::path_of`). So recovery never starts a path's round trip or window a
second time for an address it had, and there is no `Act::Dropped` to write. The act is owed by the change that wires the eviction
(row sc-cf-path-evict).
