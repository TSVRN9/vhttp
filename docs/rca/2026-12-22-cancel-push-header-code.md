# CANCEL_PUSH refused from its header with the wrong code (cl-accept-h3, 2026-12-22)

- **Defect**: `rfc_control_header_error` and its exec twin `control_header_error` answered every CANCEL_PUSH of at most 8
  bytes with H3_ID_ERROR from the frame header. RFC 9114 §7.1 says a payload that is not exactly the frame's fields MUST be
  H3_FRAME_ERROR, so a CANCEL_PUSH whose payload is no single varint (length 1, payload 0x40) closed with the wrong code.
- **Escape**: the row was in the machine's own transcription. The acceptance clause (`control_header_allowed_err`) is
  equality with that transcription, so it proves the code follows the spec and cannot see a wrong row in the spec.
  `h3_must.rs`, written from the RFC's sentences, did see it, and its first version (594a76fb) excused the case in
  `ctrl_ours` instead of failing; review rejected the exception.
- **Class**: C7 (required close missing), here a required code.
- **Catch**: `h3_must_close`, ensured by `H3Api::on_stream_data`. `ctrl_must` gives §7.1's H3_FRAME_ERROR to every complete
  CANCEL_PUSH, GOAWAY and MAX_PUSH_ID that is not one varint, and `ctrl_ours` keeps only our SETTINGS limit and the
  duplicate-setting MAY, so a wrong row for a frame `ctrl_must` names fails `lemma_ctrl_must`.
- **Fix**: CANCEL_PUSH waits for its payload (at most 8 bytes) as GOAWAY and MAX_PUSH_ID do; `rfc_control_frame` and both
  machines refuse a well-formed one with H3_ID_ERROR (§7.2.3). Buffer caps and cost bounds are unchanged.
- **Evidence**: mutant C7-M1 puts the header row back in the spec and the machine: `lemma_ctrl_must` fails, and so does the
  test `control_rules`. `sat_h3_must` holds the two CANCEL_PUSH streams (0x40 and 0x00).
