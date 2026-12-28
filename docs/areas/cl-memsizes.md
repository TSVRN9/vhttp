# Bytes of the fns that take no Budget (cl-memsizes, 2026-12-28)

Rows: mem-crypto-sizes, mem-crypto-table (closed); mem-ask-sites, mem-with-cap (open). Base: `phase-srv-int`.

ct-check pins the signatures of crypto, the key schedule, packet protection and the parsers, so they took no `Budget` and their callers counted their
bytes from tables. Two ghost types of `byteq::budget` tie those tables to the code, with no change to what is compiled.

- **`Room`**: leave to ask for some bytes once. Only `Budget::room(k)` (and `Live::lend` for start-up) makes one, and counts it. A fn that takes one
  requires enough of it, ensures how much it left, and makes its buffers with `byteq::room::zeros_in`, `zeros64_in`, `to_vec_in` or
  `CapVec::new_in`. Used by: hkdf, rsa, gcm, gcm_sel; tls's labels, schedule, signature and ClientHello parsers; quictls's Initial keys; quic's
  header and packet protection and the Retry tag.
- **`Meter`**: the Budget's count, lent (`Budget::lend_meter`). A fn that copies counts what it copies (`copy_counted`). Used by quic's parsers of a header
  and of one frame, and the Version Negotiation answer.

## Choices

- **Parsers count, crypto draws.** A parser's bytes depend on the input, so a bound asked for ahead would be the datagram's length at every call; it
  counts as it copies instead, and ensures at most `header_used` or `taken`.
- **Found**: the start-up meter counted `rsasp1` short (docs/rca/2026-12-28-table-short-of-its-fn.md). `lemma_boot_below`'s term for it went from
  2,064 to 2,562.

## What stays

- **`CapVec::new`** is a byteq constructor that takes neither `Budget` nor `Room`, so the ask check does not list its callers (row mem-ask-sites).
- **mem-with-cap, not done.** `Connection.events` is filled through some 30 fns of streams that take `&mut Vec<StreamEvent>`. As a `CapVec` each push
  needs a proof that there is room, and the bound of `EV_CAP` is proved of the state after a call (`lemma_ev_bound`, from `ev_match`), not carried to
  the push. Building the `Vec` with `vec!` and truncating it would fix the request's size and leave the memory bound resting on a push below capacity
  not reallocating, which TRUSTED.md says it does not trust.

## Handover (at 430fc47c8)

Ran: `scripts/quick.sh` whole on seed 0 for byteq, crypto, tls, quic, quictls and loader; the cheap gates; `cargo test --workspace`; the whole
`ct-check.sh` at 4f35bce40 (the commits after it change proof code).
Not run: shell's whole-crate run (not finished), seeds 1 to 4, `prepush.sh`, `ct-check.sh` after 4f35bce40.
