# cl-premises9: batches 9 and 10 of the master theorem's premises

## Batch 9 (2026-12-28)

recpaths 57bbc6020, quits 84ec63945, gone 8a3cd3ef1, goneshut 660335fd8, pathact 2c104ee84, resent 2f976fb97, on batch 8 as landed
(phase-srv-int 355da8165).

- Seed 0, whole: quic, quictls; shell with one fn over the cap (`gone_stop::lemma_part_hears_nothing`), split since and its module
  checked, and `issued` (merged after) by its module.
- Seeds 1-4: quictls and h3 pass whole. quic's two over the cap (`ack_track::lemma_ack_range_is`, `recv_stream::lemma_data_step`) have a
  Z3 process of their own now and pass by module; quic whole was not run again. shell's were still running at the handover; what they
  find is fixed in batch 10.
