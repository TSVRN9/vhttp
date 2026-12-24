# Area cl-taintjoin: the memory layout of cl-taintsem, on integration

**Done.** One join: secrets lie apart from public bytes in the shipped server's memory (docs/areas/cl-taintsem.md), under integration's
structure. Integration's side stands everywhere but in where a secret is kept and who wipes it.

| Secret | Object | Wiped by |
|---|---|---|
| key file | its own `Vec`, read by `host::read_key` | `load::pem::forget`, in `host::program`; in `host::start` and `host::read_file` when they refuse |
| ECDHE scalar, PSS salt; at boot the route, Retry and reset keys | `Pool::sec`, filled by `host::draw_secret` | `Pool::wipe`; `Rand`'s `Drop`; `Server::boot` |
| traffic secrets of a `TlsEvent` | `Traffic`, behind a pointer | `Traffic`'s `Drop` |

What the join had to decide:

- **Two pools a draw.** Integration draws a timer's pool and a work pool at once. The public parts of both come from one run of calls and the
  secret parts of both from one more, so a draw is 6 `getrandom` calls (5 before); one pool after the other would be 8. `wire::draw_of` says which
  byte goes where.
- **A Stateless Reset.** Its unpredictable bits were cut from the pool's 96 TLS bytes, 64 of which are now secret. The builder is given the
  ServerHello random alone; `unmatched_ok` is unchanged, as a reset has none of the bytes past the 27th (`theorem::lemma_reset_open`).
- **`accept` in quictls** keeps integration's split.

Left, in docs/carryovers.tsv sc-ct-taint-sources: the reset-token key is still written beside public bytes at `accept` (`Rand::conn`).
