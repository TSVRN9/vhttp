Unfinished work, kept in history only. Neither patch is part of the branch's claims.

1. `1-halfrtt-merge.patch`: the merge of `81d164d74` (this branch) with `b3769a626` (phase-cl-halfrtt) left as git leaves it, conflict markers
   included (tree 0dac370ee), then this patch. It resolves the conflicts. Checked: quic and shell whole pass (shell before
   `lemma_transmit_done` was deleted and `seal` split); quictls whole has one fn over 8,000,000,
   `talked::lemma_answered_quiet`, which phase-cl-live fixes since.
2. `2-received-side.patch`, on top: what a connection opened, by connection ID, key generation and packet number, tied to the
   log (`qs_link`, `qs_gen`, `qs_taken`, `logrx`, shell/heard.rs). Those quictls modules pass; quic whole fails at five places
   (conn_vocab/trans.rs `lemma_keeps_later_crypto_kept`, sat.rs `lemma_sat_took` and its caller, timers.rs twice on
   `crypto_kept`); quictls and shell whole not run.
