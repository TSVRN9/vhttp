# The quic, tls and wire refusal roots of cat-C5: proposed rfc-quantity lines

Status: a proposal for the reviewer. `tools/rfc-quantity-allow.txt` and `ALLOW_DIGEST` are unchanged, so
`scripts/rfc-quantity.sh` fails from the commit that adds these predicates until the lines below are reviewed and written:
no `root` line for the 15 predicates here. One reviewed root changes digest
too, `quic::recv_allowed_err` (step 2).

Each predicate's body is one RFC function applied to the bytes or values received, so most need one `call` line. Method
reads take no line; they carry `// rfc-quantity:` comments in the source.

## How to apply

1. Append the lines below (tab-separated, in this order) to `tools/rfc-quantity-allow.txt`.
2. Re-pin `quic::recv_allowed_err` to `1dd889ee90451e5ea57908bb8d4a15e149d4a247363f594cf626c974d81ddf6a`: the proof fn
   `recv_stream::lemma_step`, whose text it pins, moved its last match arm into `lemma_flag_step` (it ran out of rlimit under
   seed 2). No spec fn it reads changed.
3. Set `ALLOW_DIGEST` from `python3 -I tools/rfc_quantity.py --print-digest allowlist`; with exactly these changes to
   today's list it is `5b813028cbbabe48f881829b84e6b6a4662c32b2edec5d68622f91e414054c9e`.
4. A `root` digest covers the text of every fn the predicate reaches. If a merge changed any, re-review and recompute it with
   `--print-digest ROOT`.

Tried with `--allow` and `--allow-digest` on a scratch copy of the list: `rfc-quantity: ok (63 allowed predicates, 91 spec fns read, 328 allowlist lines, 0 open reads in 0 lines)`, exit 0.

## Lines

```
call	quic::allowed_frame_parse_err	quic::allowed_frame_parse_err	quic::rfc_frame	one frame from the front of b: its type, a varint in its shortest encoding (RFC 9000 §12.4), then the body rfc_frame_body reads (RFC 9000 §19), or the code of the first failing check, each cited there
name	quic::allowed_frame_parse_err	quic::allowed_frame_parse_err	e	the connection error code returned, a transport error code of RFC 9000 §20.1
root	quic::allowed_frame_parse_err	fe779261555bccad15b362ea1f360322ee525b345c70311de9ba979b040006e1
call	quic::allowed_frame_body_err	quic::allowed_frame_body_err	quic::rfc_frame_body	the fields of a frame of type ty from the front of b (RFC 9000 §19), PROTOCOL_VIOLATION for a frame only a server sends (RFC 9000 §19.7, §19.20), FRAME_ENCODING_ERROR for one badly formatted (RFC 9000 §20.1)
name	quic::allowed_frame_body_err	quic::allowed_frame_body_err	e	the connection error code returned, a transport error code of RFC 9000 §20.1
root	quic::allowed_frame_body_err	0290263400886e3ea173cdb253c2e14e6a650a46de366bb15c26efe70adcec8a
call	quic::allowed_payload_err	quic::allowed_payload_err	quic::rfc_payload	the frames of a packet payload in order (RFC 9000 §12.4): none, or one not permitted in k, is PROTOCOL_VIOLATION, else a frame's own error (RFC 9000 §12.4, §20.1)
name	quic::allowed_payload_err	quic::allowed_payload_err	e	the connection error code returned, a transport error code of RFC 9000 §20.1
root	quic::allowed_payload_err	5fd17cec542e492f4f53e4df951cfa31e74827629df1b8544612a91378fce3b1
call	quic::allowed_open_err	quic::allowed_open_err	quic::rfc_open	the packet with header and packet protection removed under k (RFC 9001 §5.3, §5.4), None when AEAD fails, its reserved bits checked after both (RFC 9000 §17.2, §17.3.1), then rfc_payload
name	quic::allowed_open_err	quic::allowed_open_err	c	the connection error code returned, a transport error code of RFC 9000 §20.1
name	quic::allowed_open_err	quic::allowed_open_err	e	the code rfc_open gives the packet, compared with c (RFC 9000 §20.1)
root	quic::allowed_open_err	b87e8a9421c724b9e2822f268f74588e535926dba798d592fafad80047f85d2a
call	quic::allowed_unprotect_err	quic::allowed_unprotect_err	quic::rfc_unprotect	the packet at the front of b as a server receives it: its header parsed (RFC 9000 §17), dropped with no keys or no full sample (RFC 9001 §5.4.2, §5.7), else rfc_open
name	quic::allowed_unprotect_err	quic::allowed_unprotect_err	c	the connection error code returned, a transport error code of RFC 9000 §20.1
name	quic::allowed_unprotect_err	quic::allowed_unprotect_err	e	the code rfc_unprotect gives the packet, compared with c (RFC 9000 §20.1)
root	quic::allowed_unprotect_err	d22e0dedccde5297ffdb92283ee3db0dd90ae5214f216ae38f1418756b020903
call	quic::allowed_retire_cid_err	quic::allowed_retire_cid_err	quic::rfc_retire_cid_bad	a RETIRE_CONNECTION_ID whose sequence number is above every one we sent, or names the Destination Connection ID of its own packet (RFC 9000 §19.16); on_retire passes max_sent, the largest sequence number sent, and the CIDs we issued and the peer has not retired
name	quic::allowed_retire_cid_err	quic::allowed_retire_cid_err	e	the connection error code returned, a transport error code of RFC 9000 §20.1
root	quic::allowed_retire_cid_err	4114fba0ef94b3151dfb8592434166596832f3b5dd828e786f68ef69af333415
call	quic::allowed_new_cid_err	quic::allowed_new_cid_err	quic::peer_clash	the frame reuses a sequence number with another CID or token, or a CID or token under another sequence number, among the active CIDs (RFC 9000 §19.15, §10.3.2)
call	quic::allowed_new_cid_err	quic::allowed_new_cid_err	quic::peer_same	the frame repeats an active CID exactly: same sequence number, CID and token (RFC 9000 §19.15)
name	quic::allowed_new_cid_err	quic::allowed_new_cid_err	e	the connection error code returned, a transport error code of RFC 9000 §20.1
name	quic::allowed_new_cid_err	quic::allowed_new_cid_err	seq	the Sequence Number (RFC 9000 §19.15)
name	quic::allowed_new_cid_err	quic::allowed_new_cid_err	rpt	the Retire Prior To field (RFC 9000 §19.15)
name	quic::allowed_new_cid_err	quic::allowed_new_cid_err	limit	the active_connection_id_limit we advertised, which on_new_cid is passed (RFC 9000 §18.2)
root	quic::allowed_new_cid_err	99ea85f96971be6119724932b2994ed80f2374a82a1894885f0802b0b7259f83
name	quic::allowed_peer_scid_err	quic::allowed_peer_scid_err	e	the connection error code returned, a transport error code of RFC 9000 §20.1
name	quic::allowed_peer_scid_err	quic::allowed_peer_scid_err	iscid	the client's initial_source_connection_id transport parameter, None when absent (RFC 9000 §18.2)
name	quic::allowed_peer_scid_err	quic::allowed_peer_scid_err	client_scid	the Source Connection ID of the client's first Initial packet (RFC 9000 §7.3)
root	quic::allowed_peer_scid_err	d654861804821be0f02e1c0a5ed10efcf53e3665d374bb89bade1bcf674e5f20
name	quic::allowed_alpn_err	quic::allowed_alpn_err	e	the connection error code returned: CRYPTO_ERROR plus the alert no_application_protocol (RFC 9001 §4.8, §8.1)
name	quic::allowed_alpn_err	quic::allowed_alpn_err	alpn	the application protocol TLS negotiated (RFC 9001 §8.1), compared with HTTP/3's "h3" (RFC 9114 §3.1)
root	quic::allowed_alpn_err	e5e5e22a4caa7fb70c2008ca3fd1a8ef3289915a83b3cd340f39d6cd5ec82e40
call	tls::allowed_ch_ext_err	tls::allowed_ch_ext_err	tls::rfc_ch_ext_check	the ClientHello extension-block rules: no two of one type (RFC 8446 §4.2), pre_shared_key last (RFC 8446 §4.2.11), none specified only for another message (RFC 8446 §4.2)
name	tls::allowed_ch_ext_err	tls::allowed_ch_ext_err	e	the alert the ClientHello is rejected with, an alert code of RFC 8446 §6.2 (0x100 plus the AlertDescription)
root	tls::allowed_ch_ext_err	0562a8f10f2fcbb0256b33f5f4904b0a7ab826be51def4cb434012b9216329d0
call	tls::allowed_sign_err	tls::allowed_sign_err	tls::spec_cv_signature	the server's CertificateVerify signature over the transcript hash (RFC 8446 §4.4.3), None when the ECDSA key or its nonces give none
name	tls::allowed_sign_err	tls::allowed_sign_err	e	the alert the handshake fails with, an alert code of RFC 8446 §6.2 (0x100 plus the AlertDescription)
root	tls::allowed_sign_err	7f27a0e066b4874bc9ea1abeddbf759e07147cad36383803c089d387e666092a
call	wire::allowed_varint_err	wire::allowed_varint_err	wire::rfc_varint_decode	the variable-length integer at the front of b with the bytes it takes, None when b ends first (RFC 9000 §16, Appendix A.1)
call	wire::allowed_varint_err	wire::allowed_varint_err	wire::rfc_varint_min_len	the shortest encoding length of a value (RFC 9000 §16, Table 4)
name	wire::allowed_varint_err	wire::allowed_varint_err	minimal	whether the shortest encoding is required, as for the Frame Type field (RFC 9000 §12.4)
name	wire::allowed_varint_err	wire::allowed_varint_err	n	the bytes the varint at the front of b takes (RFC 9000 §16)
name	wire::allowed_varint_err	wire::allowed_varint_err	e.kind	the parser's reason, no wire quantity: input ended (RFC 9000 §16) or not the shortest encoding (RFC 9000 §12.4)
root	wire::allowed_varint_err	6ddf51fc25c8adbc25c825bb7ddc47d568309c4bc6e20ea790263b239cb22848
name	wire::allowed_varint_value_err	wire::allowed_varint_value_err	v	the value to encode, against the largest a varint holds, 2^62 - 1 (RFC 9000 §16)
name	wire::allowed_varint_value_err	wire::allowed_varint_value_err	e.kind	the serializer's reason, no wire quantity: the value has no encoding (RFC 9000 §16)
root	wire::allowed_varint_value_err	5a5b8d3b5f291e30f91ec3342a4e5d042b9d0741192179a6c4300024d5d26921
call	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	quic::allowed_ack_largest_err	an ACK whose Largest Acknowledged is no packet sent in its space, its own root (RFC 9000 §13.1)
call	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	quic::crypto_allowed_err	CRYPTO data past the buffer, its own root (RFC 9000 §7.5)
call	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	quic::allowed_new_cid_err	the NEW_CONNECTION_ID rules, its own root (RFC 9000 §5.1.1, §19.15)
call	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	quic::allowed_retire_cid_err	the RETIRE_CONNECTION_ID rules, its own root (RFC 9000 §19.16)
call	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	quic::allowed_conn_stream_err	the stream-layer rules, its own root (RFC 9000 §4, §19)
call	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	quic::is_stream_layer_frame	whether the frame is one of the stream or flow-control frames (RFC 9000 §19.4, §19.5, §19.8-§19.14)
name	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	c	the connection error code returned, a transport error code of RFC 9000 §20.1
name	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	f	the frame received (RFC 9000 §19)
name	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	offset	the CRYPTO frame Offset field (RFC 9000 §19.6)
name	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	data	the CRYPTO frame Crypto Data field (RFC 9000 §19.6)
name	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	seq	the Sequence Number field of the CID frame (RFC 9000 §19.15, §19.16)
name	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	retire_prior_to	the Retire Prior To field (RFC 9000 §19.15)
name	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	cid	the Connection ID field (RFC 9000 §19.15)
name	quic::allowed_conn_frame_err	quic::allowed_conn_frame_err	reset_token	the Stateless Reset Token field (RFC 9000 §19.15)
root	quic::allowed_conn_frame_err	e2c9e4f9cd7078951115c227040c9a00cd639a5003d24a1dddbddf4c9b37c0e4
call	quic::allowed_conn_stream_err	quic::allowed_conn_stream_err	quic::stream_check_allowed_err	the direction, creation and limit table, its own root (RFC 9000 §4.6, §19.4-§19.13)
call	quic::allowed_conn_stream_err	quic::allowed_conn_stream_err	quic::recv_allowed_err	the flow-control and final-size rules, its own root (RFC 9000 §4.1, §4.5)
call	quic::allowed_conn_stream_err	quic::allowed_conn_stream_err	quic::frame_stream_id	the Stream ID field of a frame that has one (RFC 9000 §19.4-§19.13)
call	quic::allowed_conn_stream_err	quic::allowed_conn_stream_err	quic::frame_recv_in	whether the frame reaches a receiving part: STREAM or RESET_STREAM (RFC 9000 §3.2)
call	quic::allowed_conn_stream_err	quic::allowed_conn_stream_err	quic::frame_end	a STREAM frame's Offset plus Length, a RESET_STREAM's Final Size (RFC 9000 §4.5, §19.4, §19.8)
call	quic::allowed_conn_stream_err	quic::allowed_conn_stream_err	quic::frame_final	whether the frame gives the final size: the FIN bit, or RESET_STREAM (RFC 9000 §4.5)
name	quic::allowed_conn_stream_err	quic::allowed_conn_stream_err	id	the frame's Stream ID (RFC 9000 §19.4-§19.13)
root	quic::allowed_conn_stream_err	1c2f54347faec05a1598550e27f5a0ce04244e3f7fccaee82648b29d5895cc42
```
