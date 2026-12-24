//! HTTP/3 (RFC 9114) and QPACK (RFC 9204): error codes, the frame codec, the QPACK codecs, the
//! verified stream machines and the server connection (`conn`).
//! Every `Err(code)` from the 2a codecs is a connection-level code; the HTTP/3 layer classifies it.
pub mod codes;
pub mod api;
pub mod api_spec;
pub mod ask;
pub mod conn;
pub mod frame;
pub mod head;
pub mod head_dec;
pub mod limits;
pub mod message;
pub mod qpack;
pub mod req_fold;
pub mod req_head;
pub mod req_spec;
pub mod req_steps;
pub mod req_stream;
pub mod req_machine;
pub mod request;
pub mod settings_machine;
pub mod uni;
pub mod uni_tok;
pub mod uri;

// The MUSTs of RFC 9114 that do not bind this server (docs/conventions.md, "RFC annotations").
//= https://www.rfc-editor.org/rfc/rfc9114#section-3.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Upon receiving a server certificate in the TLS handshake, the client MUST verify that the certificate is an
//# acceptable match for the URI's origin server using the process described in Section 4.3.4 of [HTTP].
//= https://www.rfc-editor.org/rfc/rfc9114#section-3.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the certificate cannot be verified with respect to the URI's origin server, the client MUST NOT consider the
//# server authoritative for that origin.
//= https://www.rfc-editor.org/rfc/rfc9114#section-3.1.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Prior to making requests for an origin whose scheme is not "https", the client MUST ensure the server is willing
//# to serve that scheme.
//= https://www.rfc-editor.org/rfc/rfc9114#section-3.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# HTTP/3 clients MUST support a mechanism to indicate the target host to the server during the TLS handshake.
//= https://www.rfc-editor.org/rfc/rfc9114#section-3.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the server is identified by a domain name ([DNS-TERMS]), clients MUST send the Server Name Indication (SNI;
//# [RFC6066]) TLS extension unless an alternative mechanism to indicate the target host is used.
//= https://www.rfc-editor.org/rfc/rfc9114#section-3.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# To use an existing connection for a new origin, clients MUST validate the certificate presented by the server
//# for the new origin server using the process described in Section 4.3.4 of [HTTP].
//= https://www.rfc-editor.org/rfc/rfc9114#section-3.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the certificate is not acceptable with regard to the new origin for any reason, the connection MUST NOT be
//# reused and a new connection SHOULD be established for the new origin.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST send only a single request on a given stream.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# After sending a request, a client MUST close the stream for sending.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Unless using the CONNECT method (see Section 4.4), clients MUST NOT make stream closure dependent on receiving a
//# response to their request.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST NOT discard complete responses as a result of having their request terminated abruptly, though
//# clients can always discard responses at their discretion for other reasons.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST NOT use the H3_REQUEST_REJECTED error code, except when a server has requested closure of the
//# request stream with this error code.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST NOT accept a malformed response.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A CONNECT request MUST be constructed as follows:
//= https://www.rfc-editor.org/rfc/rfc9114#section-5.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If a connection terminates without a GOAWAY frame, clients MUST assume that any request that was sent, whether
//# in whole or in part, might have been processed.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST treat receipt of a server-initiated bidirectional stream as a connection error of type
//# H3_STREAM_CREATION_ERROR unless such an extension has been negotiated.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST comply with stored settings -- or default values if no values are stored -- when attempting 0-RTT.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Once a server has provided new settings, clients MUST comply with those values.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.5
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT send a PUSH_PROMISE frame.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.6
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST treat receipt of a GOAWAY frame containing a stream ID of any other type as a connection error of
//# type H3_ID_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.6
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST treat a GOAWAY frame on a stream other than the control stream as a connection error of type
//# H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.7
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST treat the receipt of a MAX_PUSH_ID frame as a connection error of type H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# PUSH_PROMISE frames are not permitted on push streams; a pushed response that includes PUSH_PROMISE frames MUST
//# be treated as a connection error of type H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.6
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# A client MUST treat receipt of a push stream as a connection error of type H3_ID_ERROR when no MAX_PUSH_ID frame
//# has been sent or when the stream references a push ID that is greater than the maximum push ID.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.6
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# When the same push ID is promised on multiple request streams, the decompressed request field sections MUST
//# contain the same fields in the same order, and both the name and the value in each field MUST be identical.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.6
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# The server MUST include a value in the :authority pseudo-header field for which the server is authoritative.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.6
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# If the client has not yet validated the connection for the origin indicated by the pushed request, it MUST
//# perform the same verification process it would do before sending a request for that origin on the connection;
//# see Section 3.3.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.6
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# If this verification fails, the client MUST NOT consider the server authoritative for that origin.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.6
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# Any corresponding responses MUST NOT be used or cached.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.6
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# Pushed responses that are not cacheable MUST NOT be stored by any HTTP cache.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.2
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# Each push ID MUST only be used once in a push stream header.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.2
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# If a client detects that a push stream header includes a push ID that was used in another push stream header,
//# the client MUST treat this as a connection error of type H3_ID_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.5
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# A server MUST NOT use a push ID that is larger than the client has provided in a MAX_PUSH_ID frame (Section
//# 7.2.7).
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.5
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# A client MUST treat receipt of a PUSH_PROMISE frame that contains a larger push ID than the client has
//# advertised as a connection error of H3_ID_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.5
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# If so, the decompressed request header sets MUST contain the same fields in the same order, and both the name
//# and the value in each field MUST be exact matches.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.5
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# If a client receives a push ID that has already been promised and detects a mismatch, it MUST respond with a
//# connection error of type H3_GENERAL_PROTOCOL_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-10.4
//= type=exception
//= reason=Declined (server push): we send no PUSH_PROMISE and open no push stream, so no push ID, promise or pushed response exists.
//# Where multiple tenants share space on the same server, that server MUST ensure that tenants are not able to push
//# representations of resources that they do not have authority over.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.4
//= type=exception
//= reason=Declined (CONNECT): every CONNECT is refused, so there is no tunnel and no TCP connection.
//# Receipt of any other known frame type MUST be treated as a connection error of type H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.4
//= type=exception
//= reason=Declined (CONNECT): every CONNECT is refused, so there is no tunnel and no TCP connection.
//# Correspondingly, if a proxy detects an error with the stream or the QUIC connection, it MUST close the TCP
//# connection.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.4
//= type=exception
//= reason=Declined (CONNECT): every CONNECT is refused, so there is no tunnel and no TCP connection.
//# If the proxy detects that the client has reset the stream or aborted reading from the stream, it MUST close the
//# TCP connection.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2
//= type=exception
//= reason=Intermediary-only: we are an origin server and translate no message to or from HTTP/1.1.
//# An intermediary transforming an HTTP/1.x message to HTTP/3 MUST remove connection-specific header fields as
//# discussed in Section 7.6.1 of [HTTP], or their messages will be treated by other HTTP/3 endpoints as malformed.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.2
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# Intermediaries that process HTTP requests or responses (i.e., any
//# intermediary not acting as a tunnel) MUST NOT forward a malformed
//# request or response.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//= type=exception
//= reason=Intermediary-only: we are an origin server and translate no message to or from HTTP/1.1.
//# To ensure that the HTTP/1.1 request line can be reproduced accurately, this pseudo-header field MUST be omitted
//# when translating from an HTTP/1.1 request that has a request target in a method-specific form; see Section 7.1
//# of [HTTP].
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//= type=exception
//= reason=Intermediary-only: we are an origin server and translate no message to or from HTTP/1.1.
//# An intermediary that converts an HTTP/3 request to HTTP/1.1 MUST create a Host field if one is not present in a
//# request by copying the value of the :authority pseudo-header field.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
//= type=exception
//= reason=Declined (0-RTT): no 0-RTT is accepted, so its settings and replay rules have no case.
//# If the
//# server cannot determine that the settings remembered by a client are
//# compatible with its current settings, it MUST NOT accept 0-RTT data.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
//= type=exception
//= reason=Declined (0-RTT): no 0-RTT is accepted, so its settings and replay rules have no case.
//# If 0-RTT data is accepted by the server, its SETTINGS frame MUST NOT reduce any limits or alter any values that
//# might be violated by the client with its 0-RTT data.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
//= type=exception
//= reason=Declined (0-RTT): no 0-RTT is accepted, so its settings and replay rules have no case.
//# The server MUST include all settings that differ from their default values.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
//= type=exception
//= reason=Declined (0-RTT): no 0-RTT is accepted, so its settings and replay rules have no case.
//# If a server accepts 0-RTT but then sends settings that are not compatible with the previously specified
//# settings, this MUST be treated as a connection error of type H3_SETTINGS_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4.2
//= type=exception
//= reason=Declined (0-RTT): no 0-RTT is accepted, so its settings and replay rules have no case.
//# If a server accepts 0-RTT but then sends a SETTINGS frame that omits a setting value that the client understands
//# (apart from reserved setting identifiers) that was previously specified to have a non-default value, this MUST
//# be treated as a connection error of type H3_SETTINGS_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9114#section-10.9
//= type=exception
//= reason=Declined (0-RTT): no 0-RTT is accepted, so its settings and replay rules have no case.
//# The anti-replay mitigations in [HTTP-REPLAY] MUST be applied when using HTTP/3 with 0-RTT.
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# In addition to common fields as described in Section 11.2, permanent registrations in this registry MUST include
//# the following field:
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Specifications of frame types MUST include a description of the frame layout and its semantics, including any
//# parts of the frame that are conditionally present.
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Each code of the format 0x1f * N + 0x21 for non-negative integer values of N (that is, 0x21, 0x40, ..., through
//# 0x3ffffffffffffffe) MUST NOT be assigned by IANA and MUST NOT appear in the listing of assigned values.
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.2
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# In addition to common fields as described in Section 11.2, permanent registrations in this registry MUST include
//# the following fields:
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.2
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Each code of the format 0x1f * N + 0x21 for non-negative integer values of N (that is, 0x21, 0x40, ..., through
//# 0x3ffffffffffffffe) MUST NOT be assigned by IANA and MUST NOT appear in the listing of assigned values.
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.3
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Permanent registrations in this registry MUST include the following field:
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.3
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Each code of the format 0x1f * N + 0x21 for non-negative integer values of N (that is, 0x21, 0x40, ..., through
//# 0x3ffffffffffffffe) MUST NOT be assigned by IANA and MUST NOT appear in the listing of assigned values.
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.4
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# In addition to common fields as described in Section 11.2, permanent registrations in this registry MUST include
//# the following fields:
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.4
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Specifications for permanent registrations MUST include a description of the stream type, including the layout
//# and semantics of the stream contents.
//= https://www.rfc-editor.org/rfc/rfc9114#section-11.2.4
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Each code of the format 0x1f * N + 0x21 for non-negative integer values of N (that is, 0x21, 0x40, ..., through
//# 0x3ffffffffffffffe) MUST NOT be assigned by IANA and MUST NOT appear in the listing of assigned values.
//= https://www.rfc-editor.org/rfc/rfc9114#section-9
//= type=exception
//= reason=Binds the authors of extensions: we define and use none.
//# Extensions that could change the semantics of existing protocol components MUST be negotiated before being used.
//= https://www.rfc-editor.org/rfc/rfc9114#section-9
//= type=exception
//= reason=Binds the authors of extensions: we define and use none.
//# If a setting is used for extension negotiation, the default value MUST be defined in such a fashion that the
//# extension is disabled if the setting is omitted.
//= https://www.rfc-editor.org/rfc/rfc9114#section-10.6
//= type=exception
//= reason=Vacuous: content is never compressed (`body_frames` sends it unchanged), and our QPACK encoder has no dynamic table, so no compression context holds data of any source.
//# Implementations communicating on a secure channel MUST NOT compress content that includes both confidential
//# and attacker-controlled data unless separate compression contexts are used for each source of data.
//= https://www.rfc-editor.org/rfc/rfc9114#section-10.6
//= type=exception
//= reason=Vacuous: content is never compressed (`body_frames` sends it unchanged), and our QPACK encoder has no dynamic table, so no compression context holds data of any source.
//# Compression MUST NOT be used if the source of data cannot be reliably determined.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.3.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the scheme does not have a mandatory authority component and none is provided in the request target, the
//# request MUST NOT contain the :authority pseudo-header or Host header fields.
//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.5
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If a PUSH_PROMISE frame is received on the control stream, the client MUST respond with a connection error
//# of type H3_FRAME_UNEXPECTED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//= type=exception
//= reason=Vacuous: a server initiates no request, and server push is declined: h3 writes only on its control stream and on streams the client opened.
//# Endpoints MUST NOT initiate new requests or promise new pushes on the connection after receipt of a GOAWAY
//# frame from the peer.
//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2
//= type=exception
//= reason=Vacuous: the one unidirectional stream we open is the control stream (`h3_writes_only`, stream 3); no QPACK or extension stream is opened.
//# However, stream types that could modify the state or semantics of existing protocol components, including
//# QPACK or other extensions, MUST NOT be sent until the peer is known to support them.
