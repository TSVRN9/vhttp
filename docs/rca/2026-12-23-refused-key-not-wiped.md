# A configuration refused at start-up freed its private key unwiped (2026-12-23)

- **Defect**: `loader::load` built the `ServerConfig` and then refused it when a certificate had no name the server can match
  (`CertName`), or `tls::config::build_config` refused a chain by its size (`ChainSize`). The chains, with the private key in them,
  were dropped: freed, not wiped (tr-43 and TRUSTED.md said that the loader wipes a refused key). The process ends right after, so
  what was exposed is the memory of a process about to print why it stops.
- **Escape**: no contract speaks of a drop. The loader's other refusals call `key_drop` by hand; these two had given the key to
  `tls`, whose `build_config` returned `None` and kept nothing.
- **Class**: a fn that takes ownership of a secret and can fail must give it back or wipe it.
- **Fix**: `build_config` returns the chains when it refuses (`Err(v)`, `v@ == chains@`), `ServerConfig::into_chains` gives back what
  `held()` says it holds, and `loader::load::chains_drop` wipes each key and frees each list on the Budget.
- **Catch**: `ctmir::cost_ctl` from `Server::boot` with no `open` row: a dropped `CertChain` or `ServerConfig` is a free of a list
  that no tick pays, so the drop that hid this is refused by name. Only `byteq::drops::emptied`, which takes an empty list, is let be.
- **Peers**: quinn (rustls, `zeroize` on ring's side only in part) and quiche (BoringSSL cleanses `EVP_PKEY` on free) leave it to the
  library's drop; verified code has no `Drop` that may touch a `Vec`.
