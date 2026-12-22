//! The MUSTs of RFC 9110 that do not bind this server (docs/conventions.md, "RFC annotations"): an origin server over HTTP/3
//! whose handler is `StaticHandler` (handler.rs). A handler of the user's own answers for the ones about its responses.
//!
//! When another handler ships, every exception that names `StaticHandler` must be looked at again, and so must those that rest
//! on it without the name: "the handler", `RESPONSE_BODY`, Range, the modification date. Those on dates hold only while the
//! server has no clock: carryover row httpgap-date-source lists the sections to replace when it gets one.

// Another role.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# * A client MUST NOT generate a 100-continue expectation in a request that does not include content.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# * A client that will wait for a 100 (Continue) response before sending the request content MUST send an
//# Expect header field containing a 100-continue expectation.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A user agent MUST NOT include the fragment and userinfo components of the URI reference [URI], if any, when
//# generating the Referer field value.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the target URI was obtained from a source that does not have its own URI (e.g., input from the user
//# keyboard, or an entry within the user's bookmarks/favorites), the user agent MUST either exclude the Referer
//# header field or send it with a value of "about:blank".
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A user agent MUST NOT send a Referer header field in an unsecured HTTP request if the referring resource was
//# accessed with a secure protocol.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.2.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the Location value provided in a 3xx (Redirection) response does not have a fragment component, a user
//# agent MUST process the redirection as if the value inherits the fragment component of the URI reference used
//# to generate the target URI (i.e., the redirection inherits the original reference's fragment, if any).
//= https://www.rfc-editor.org/rfc/rfc9110#section-12.5.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A user agent that does not provide such control to the user MUST NOT send an Accept- Language header field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT generate an If-Range header field in a request that does not contain a Range header field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT generate an If-Range header field containing an entity tag that is marked as weak.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT generate an If- Range header field containing an HTTP-date unless the client has no entity
//# tag for the corresponding representation and the date is a strong validator in the sense defined by Section
//# 8.8.2.2.
//= https://www.rfc-editor.org/rfc/rfc9110#section-14.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Conversely, a client MUST NOT assume that receiving an Accept-Ranges field means that future range requests
//# will return partial responses.
//= https://www.rfc-editor.org/rfc/rfc9110#section-14.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If a 206 (Partial Content) response contains a Content-Range header field with a range unit (Section 14.1)
//# that the recipient does not understand, the recipient MUST NOT attempt to recombine it with a stored
//# representation.
//= https://www.rfc-editor.org/rfc/rfc9110#section-14.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# The recipient of an invalid Content-Range MUST NOT attempt to recombine the received content with a stored
//# representation.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# However, a client MUST understand the class of any status code, as indicated by the first digit, and treat
//# an unrecognized status code as being equivalent to the x00 status code of that class.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST be able to parse one or more 1xx responses received prior to a final response, even if the
//# client does not expect one.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST inspect a 206 response's Content-Type and Content-Range field(s) to determine what parts are
//# enclosed and whether additional requests are needed.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client that cannot process a "multipart/byteranges" response MUST NOT generate a request that asks for
//# multiple ranges.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client that receives a multipart response MUST inspect the Content-Range header field present in each body
//# part in order to determine which range is contained in that body part; a client cannot rely on receiving the
//# same ranges that it requested, nor the same order that it requested.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If all of the matching stored responses are 206 responses, then the stored response with the most recent
//# header fields is used as the source of header fields for the combined response, except that the client MUST
//# use other header fields provided in the new response, aside from Content-Range, to replace all instances of
//# the corresponding header fields in the stored response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the union consists of the entire range of the representation, then the client MUST process the combined
//# response as if it were a complete 200 (OK) response, including a Content-Length header field that reflects
//# the complete length.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Otherwise, the client MUST process the set of continuous ranges as one of the following: an incomplete 200
//# (OK) response if the combined response is a prefix of the representation, a single 206 (Partial Content)
//# response containing "multipart/byteranges" content, or multiple 206 (Partial Content) responses, each with
//# one continuous range that is indicated by a Content-Range header field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.4.8
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# The 307 (Temporary Redirect) status code indicates that the target resource resides temporarily under a
//# different URI and the user agent MUST NOT change the request method if it performs an automatic redirection
//# to that URI.
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.2.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST ensure that its HTTP requests for an "https" resource are secured, prior to being
//# communicated, and that it only accepts secured responses to those requests.
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.3.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# To establish a secured connection to dereference a URI, a client MUST verify that the service's identity is
//# an acceptable match for the URI's origin server.
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.3.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# In general, a client MUST verify the service identity using the verification process defined in Section 6 of
//# [RFC6125].
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.3.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# The client MUST construct a reference identity from the service's host: if the host is a literal IP address
//# (Section 4.3.5), the reference identity is an IP-ID, otherwise the host is a name and the reference identity
//# is a DNS-ID.
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.3.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A reference identity of type CN-ID MUST NOT be used by clients.
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.3.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the certificate is not valid for the target URI's origin, a user agent MUST either obtain confirmation
//# from the user before proceeding (see Section 3.5) or terminate the connection with a bad certificate error.
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.3.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Automated clients MUST log the error to an appropriate audit log (if available) and SHOULD terminate the
//# connection (with a bad certificate error).
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.3.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Automated clients MAY provide a configuration setting that disables this check, but MUST provide a setting
//# which enables it.
//= https://www.rfc-editor.org/rfc/rfc9110#section-6
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# However, a client MUST retain knowledge of the request when parsing, interpreting, or caching a
//# corresponding response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-6.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT send a version to which it is not conformant.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A user agent MUST generate a Host header field in a request unless it sends that information as an
//# ":authority" pseudo-header field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.6
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# There is no default port; a client MUST send the port number even if the CONNECT request is based on a URI
//# reference that contains an authority component with an elided port (Section 4.1).
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.6
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST ignore any Content-Length or Transfer-Encoding header fields received in a successful response
//# to CONNECT.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.7
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client that generates an OPTIONS request containing content MUST send a valid Content-Type header field
//# describing the representation media type.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.8
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT generate fields in a TRACE request containing sensitive data that might be disclosed by
//# the response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.8
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client MUST NOT send content in a TRACE request.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.1
//= type=exception
//= reason=Client-only: it says which method a client may send with an authority-form or asterisk-form target; a server only receives them.
//# These forms MUST NOT be used with other methods.
//= https://www.rfc-editor.org/rfc/rfc9110#section-6.6.1
//= type=exception
//= reason=Vacuous: a clock here is one that gives UTC (section 5.6.7), and this server has none: its one time source, `Io::clock`, counts microseconds from the adapter's start and `Io` gives no date, so the rule for a server without a clock binds it instead (cited at `StaticHandler::respond`; carryover httpgap-date-source).
//# An origin server with a clock (as defined in Section 5.6.7) MUST generate a Date header field in all 2xx
//# (Successful), 3xx (Redirection), and 4xx (Client Error) responses, and MAY generate a Date header field in 1xx
//# (Informational) and 5xx (Server Error) responses.
//= https://www.rfc-editor.org/rfc/rfc9110#section-6.6.1
//= type=exception
//= reason=Binds the recipient of a response: this endpoint is a server and receives none.
//# A recipient with a clock that receives a response message without a Date header field MUST record the time
//# it was received and append a corresponding Date header field to the message's header section if it is cached
//# or forwarded downstream.
//= https://www.rfc-editor.org/rfc/rfc9110#section-12.5.5
//= type=exception
//= reason=Binds the recipient of a response: this endpoint is a server and receives none.
//# To inform cache recipients that they MUST NOT use this response to satisfy a later request unless the later
//# request has the same values for the listed header fields as the original request (Section 4.1 of [CACHING])
//# or reuse of the response has been validated by the origin server.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.1
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# Upon receiving an HTTP/1.1 (or later) request that has a method, target URI, and complete header section
//# that contains a 100-continue expectation and indicates a request content will follow, a proxy MUST either:
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.2.1
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST NOT modify the Allow header field -- it does not need to understand all of the indicated
//# methods in order to handle them according to the generic message handling rules.
//= https://www.rfc-editor.org/rfc/rfc9110#section-11.6.1
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy forwarding a response MUST NOT modify any WWW-Authenticate header fields in that response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-11.6.2
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy forwarding a request MUST NOT modify any Authorization header fields in that request.
//= https://www.rfc-editor.org/rfc/rfc9110#section-11.7.1
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST send at least one Proxy-Authenticate header field in each 407 (Proxy Authentication Required)
//# response that it generates.
//= https://www.rfc-editor.org/rfc/rfc9110#section-12.5.5
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST NOT generate "*" in a Vary field value.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.2.1
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A server that is not the origin server for the target resource and cannot act as a cache for requests on the
//# target resource MUST NOT evaluate the conditional request header fields defined by this specification, and
//# it MUST forward them if the request is forwarded, since the generating client intends that they be evaluated
//# by a server that can provide a current representation.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.2
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST forward 1xx responses unless the proxy itself requested the generation of the 1xx response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.5.20
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST NOT generate a 421 response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.5.8
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# The proxy MUST send a Proxy-Authenticate header field (Section 11.7.1) containing a challenge applicable to
//# that proxy for the request.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.1
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST forward unrecognized header fields unless the field name is listed in the Connection header
//# field (Section 7.6.1) or the proxy is specifically configured to block, or otherwise transform, such fields.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.3
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# The order in which field lines with the same name are received is therefore significant to the
//# interpretation of the field value; a proxy MUST NOT change the order of these field line values when
//# forwarding a message.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# An intermediary not acting as a tunnel MUST implement the Connection header field, as specified in Section
//# 7.6.1, and exclude fields from being forwarded that are only intended for the incoming connection.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# An intermediary MUST NOT forward a message to itself unless it is protected from an infinite request loop.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6.1
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# Intermediaries MUST parse a received Connection header field before a message is forwarded and, for each
//# connection-option in this field, remove any header or trailer field(s) from the message with the same name
//# as the connection-option, and then remove the Connection header field itself (or replace it with the
//# intermediary's own control options for the forwarded message).
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6.2
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# Each intermediary that receives a TRACE or OPTIONS request containing a Max-Forwards header field MUST check
//# and update its value prior to forwarding the request.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6.2
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# If the received value is zero (0), the intermediary MUST NOT forward the request; instead, the intermediary
//# MUST respond as the final recipient.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6.2
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# If the received Max-Forwards value is greater than zero, the intermediary MUST generate an updated
//# Max-Forwards field in the forwarded message with a field value that is the lesser of a) the received value
//# decremented by one (1) or b) the recipient's maximum supported value for Max-Forwards.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6.3
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST send an appropriate Via header field, as described below, in each message that it forwards.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6.3
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# An HTTP-to-HTTP gateway MUST send an appropriate Via header field in each inbound request message and MAY
//# send a Via header field in forwarded response messages.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6.3
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A sender MUST NOT combine members that have different received-protocol values.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.7
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST NOT change the host name if the target URI contains a fully qualified domain name.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.7
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST NOT modify the "absolute-path" and "query" parts of the received target URI when forwarding it
//# to the next inbound server except as required by that forwarding protocol.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.7
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST NOT transform the content (Section 6.4) of a response message that contains a no-transform
//# cache directive (Section 5.2.2.6 of [CACHING]).
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.6
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# As a result, a sender MUST NOT forward a message with a Content- Length header field value that is known to
//# be incorrect.
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.6
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# Likewise, a sender MUST NOT forward a message with a Content-Length header field value that does not match
//# the ABNF above, with one exception: a recipient of a Content-Length header field value consisting of the
//# same decimal value repeated as a comma-separated list (e.g, "Content-Length: 42, 42") MAY either reject the
//# message as invalid or replace that invalid field value with a single instance of the decimal value, since
//# this likely indicates that a duplicate was generated or combined by an upstream message processor.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.2.2
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST NOT automatically retry non-idempotent requests.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.6
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A tunnel is closed when a tunnel intermediary detects that either side has closed its connection: the
//# intermediary MUST attempt to send any outstanding data that came from the closed side to the other side,
//# close both connections, and then discard any remaining data left undelivered.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.7
//= type=exception
//= reason=Intermediary-only: we are an origin server and forward no message.
//# A proxy MUST NOT generate a Max-Forwards header field while forwarding a request unless that request was
//# received with a Max-Forwards field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.1.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# HTTP method registrations MUST include the following fields:
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.2.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# A registration MUST include the following fields:
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.3.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# It MUST conform to the field-name syntax defined in Section 5.1, and it SHOULD be restricted to just
//# letters, digits, and hyphen ('-') characters, with the first character being a letter.
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.4.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Registrations MUST include the following fields:
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.5.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Registration of an HTTP Range Unit MUST include the following fields:
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.6.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Content coding registrations MUST include the following fields:
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.6.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Names of content codings MUST NOT overlap with names of transfer codings (per the "HTTP Transfer Coding
//# Registry" located at <https://www.iana.org/assignments/http-parameters/>) unless the encoding transformation
//# is identical (as is the case for the compression codings defined in Section 8.4.1).
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.6.1
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# Values to be added to this namespace require IETF Review (see Section 4.8 of [RFC8126]) and MUST conform to
//# the purpose of content coding defined in Section 8.4.1.
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.7
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# The registration MUST name a responsible party for the registration.
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.7
//= type=exception
//= reason=Binds IANA and the authors of registrations, not an endpoint.
//# The registration MUST name a point of contact.
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.4.2
//= type=exception
//= reason=Binds the authors of specifications: we define no field and no authentication scheme.
//# * HTTP authentication is presumed to be stateless: all of the information necessary to authenticate a
//# request MUST be provided in the request, rather than be dependent on the server remembering prior requests.
//= https://www.rfc-editor.org/rfc/rfc9110#section-16.4.2
//= type=exception
//= reason=Binds the authors of specifications: we define no field and no authentication scheme.
//# New schemes MUST NOT use it in a way incompatible with that definition.
//= https://www.rfc-editor.org/rfc/rfc9110#section-6.5.2
//= type=exception
//= reason=Binds the authors of specifications: we define no field and no authentication scheme.
//# Trailer fields that might be generated more than once during a message MUST be defined as a list-based field
//# even if each member value is only processed once per field line received.

// Premises that never hold here.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.1
//= type=exception
//= reason=Vacuous: only HTTP/3 requests reach this server; an HTTP/1.0 message has no QUIC stream to arrive on.
//# * A server that receives a 100-continue expectation in an HTTP/1.0 request MUST ignore that expectation.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.2
//= type=exception
//= reason=Vacuous: only HTTP/3 requests reach this server; an HTTP/1.0 message has no QUIC stream to arrive on.
//# Since HTTP/1.0 did not define any 1xx status codes, a server MUST NOT send a 1xx response to an HTTP/1.0
//# client.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.8
//= type=exception
//= reason=Vacuous: only HTTP/3 requests reach this server; an HTTP/1.0 message has no QUIC stream to arrive on.
//# A server that receives an Upgrade header field in an HTTP/1.0 request MUST ignore that Upgrade field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.1
//= type=exception
//= reason=Vacuous: no 100 is ever sent: h3 sends an application response only with a status of 200 to 599 (`valid_response_f`) and its own are 421, 431 and 501 (`req_outs`).
//# * A server that sends a 100 (Continue) response MUST ultimately send a final status code, once it receives
//# and processes the request content, unless the connection is closed prematurely.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.1
//= type=exception
//= reason=Vacuous: no 100 is ever sent: h3 sends an application response only with a status of 200 to 599 (`valid_response_f`) and its own are 421, 431 and 501 (`req_outs`).
//# The origin server MUST NOT wait for the content before sending the 100 (Continue) response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.2.2
//= type=exception
//= reason=Vacuous: HTTP/3 has no Upgrade: `valid_response_f` refuses a status below 200 and `resp_header_ok` a response field `upgrade` or `connection`; `StaticHandler` answers 200, 304, 405, 412 or 501, the shell 421, h3 itself 421, 431 or 501.
//# The server MUST generate an Upgrade header field in the response that indicates which protocol(s) will be in
//# effect after this response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.5.22
//= type=exception
//= reason=Vacuous: HTTP/3 has no Upgrade: `valid_response_f` refuses a status below 200 and `resp_header_ok` a response field `upgrade` or `connection`; `StaticHandler` answers 200, 304, 405, 412 or 501, the shell 421, h3 itself 421, 431 or 501.
//# The server MUST send an Upgrade header field in a 426 response to indicate the required protocol(s) (Section
//# 7.8).
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.8
//= type=exception
//= reason=Vacuous: HTTP/3 has no Upgrade: `valid_response_f` refuses a status below 200 and `resp_header_ok` a response field `upgrade` or `connection`; `StaticHandler` answers 200, 304, 405, 412 or 501, the shell 421, h3 itself 421, 431 or 501.
//# A server that sends a 101 (Switching Protocols) response MUST send an Upgrade header field to indicate the
//# new protocol(s) to which the connection is being switched; if multiple protocol layers are being switched,
//# the sender MUST list the protocols in layer-ascending order.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.8
//= type=exception
//= reason=Vacuous: HTTP/3 has no Upgrade: `valid_response_f` refuses a status below 200 and `resp_header_ok` a response field `upgrade` or `connection`; `StaticHandler` answers 200, 304, 405, 412 or 501, the shell 421, h3 itself 421, 431 or 501.
//# A server MUST NOT switch to a protocol that was not indicated by the client in the corresponding request's
//# Upgrade header field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.8
//= type=exception
//= reason=Vacuous: HTTP/3 has no Upgrade: `valid_response_f` refuses a status below 200 and `resp_header_ok` a response field `upgrade` or `connection`; `StaticHandler` answers 200, 304, 405, 412 or 501, the shell 421, h3 itself 421, 431 or 501.
//# A server that sends a 426 (Upgrade Required) response MUST send an Upgrade header field to indicate the
//# acceptable protocols, in order of descending preference.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.8
//= type=exception
//= reason=Vacuous: HTTP/3 has no Upgrade: `valid_response_f` refuses a status below 200 and `resp_header_ok` a response field `upgrade` or `connection`; `StaticHandler` answers 200, 304, 405, 412 or 501, the shell 421, h3 itself 421, 431 or 501.
//# A server MUST NOT switch protocols unless the received message semantics can be honored by the new protocol;
//# an OPTIONS request can be honored by any protocol.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.8
//= type=exception
//= reason=Vacuous: HTTP/3 has no Upgrade: `valid_response_f` refuses a status below 200 and `resp_header_ok` a response field `upgrade` or `connection`; `StaticHandler` answers 200, 304, 405, 412 or 501, the shell 421, h3 itself 421, 431 or 501.
//# A sender of Upgrade MUST also send an "Upgrade" connection option in the Connection header field (Section
//# 7.6.1) to inform intermediaries not to forward this field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.8
//= type=exception
//= reason=Vacuous: HTTP/3 has no Upgrade: `valid_response_f` refuses a status below 200 and `resp_header_ok` a response field `upgrade` or `connection`; `StaticHandler` answers 200, 304, 405, 412 or 501, the shell 421, h3 itself 421, 431 or 501.
//# If a server receives both an Upgrade and an Expect header field with the "100-continue" expectation (Section
//# 10.1.1), the server MUST send a 100 (Continue) response before sending a 101 (Switching Protocols) response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.4
//= type=exception
//= reason=Vacuous: no response carries TE or a connection-specific field (`resp_header_ok`), and RFC 9114 section 4.2 forbids Connection in HTTP/3.
//# A sender of TE MUST also send a "TE" connection option within the Connection header field (Section 7.6.1) to
//# inform intermediaries not to forward this field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6.1
//= type=exception
//= reason=Vacuous: no response carries TE or a connection-specific field (`resp_header_ok`), and RFC 9114 section 4.2 forbids Connection in HTTP/3.
//# When a field aside from Connection is used to supply control information for or about the current
//# connection, the sender MUST list the corresponding field name within the Connection header field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-7.6.1
//= type=exception
//= reason=Vacuous: no response carries TE or a connection-specific field (`resp_header_ok`), and RFC 9114 section 4.2 forbids Connection in HTTP/3.
//# A sender MUST NOT send a connection option corresponding to a field that is intended for all recipients of
//# the content.
//= https://www.rfc-editor.org/rfc/rfc9110#section-10.1.5
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no product identifier.
//# A sender SHOULD limit generated product identifiers to what is necessary to identify the product; a sender
//# MUST NOT generate advertising or other nonessential information within the product identifier.
//= https://www.rfc-editor.org/rfc/rfc9110#section-11.2
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no authentication parameter.
//# Authentication parameters are name/value pairs, where the name token is matched case-insensitively and each
//# parameter name MUST only occur once per challenge.
//= https://www.rfc-editor.org/rfc/rfc9110#section-11.5
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no authentication parameter.
//# For historical reasons, a sender MUST only generate the quoted-string syntax.
//= https://www.rfc-editor.org/rfc/rfc9110#section-12.4.2
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no qvalue.
//# A sender of qvalue MUST NOT generate more than three digits after the decimal point.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.3
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no optional whitespace of any kind.
//# A sender MUST NOT generate BWS in messages.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.7
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no timestamp.
//# When a sender generates a field that contains one or more timestamps defined as HTTP-date, the sender MUST
//# generate those timestamps in the IMF-fixdate format.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.7
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no timestamp.
//# A sender MUST NOT generate additional whitespace in an HTTP-date beyond that specifically included as SP in
//# the grammar.
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.8.2.1
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no timestamp.
//# An origin server with a clock (as defined in Section 5.6.7) MUST NOT generate a Last-Modified date that is
//# later than the server's time of message origination (Date, Section 6.6.1).
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.8.2.1
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no timestamp.
//# If the last modification time is derived from implementation-specific metadata that evaluates to some time
//# in the future, according to the origin server's clock, then the origin server MUST replace that value with
//# the message origination date.
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.8.3
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no entity tag.
//# If an origin server provides an entity tag for a representation and the generation of that entity tag does
//# not satisfy all of the characteristics of a strong validator (Section 8.8.1), then the origin server MUST
//# mark the entity tag as weak by prefixing its opaque value with "W/" (case-sensitive).
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.2.1
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no URI.
//# A sender MUST NOT generate an "http" URI with an empty host identifier.
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.2.2
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no URI.
//# A sender MUST NOT generate an "https" URI with an empty host identifier.
//= https://www.rfc-editor.org/rfc/rfc9110#section-4.2.4
//= type=exception
//= reason=Vacuous: a response carries at most `:status` and one of `content-type: text/plain` and `allow: GET, HEAD` (`static_response`; `spec_answer`'s 421 and h3's own 421, 431 and 501 carry `:status` alone), so it has no URI.
//# A sender MUST NOT generate the userinfo subcomponent (and its "@" delimiter) when an "http" or "https" URI
//# reference is generated within a message as a target URI or field value.
//= https://www.rfc-editor.org/rfc/rfc9110#section-11.6.1
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 401 is sent.
//# A server generating a 401 (Unauthorized) response MUST send a WWW- Authenticate header field containing at
//# least one challenge.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.5.2
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 401 is sent.
//# The server generating a 401 response MUST send a WWW-Authenticate header field (Section 11.6.1) containing
//# at least one challenge applicable to the target resource.
//= https://www.rfc-editor.org/rfc/rfc9110#section-12.5.3
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 415 is sent.
//# In order to avoid confusion with issues related to media types, servers that fail a request with a 415
//# status for reasons unrelated to content codings MUST NOT include the Accept- Encoding header field.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 206 is sent.
//# A server that generates a 206 response MUST generate the following header fields, in addition to those
//# required in the subsections below, if the field would have been sent in a 200 (OK) response to the same
//# request: Date, Cache-Control, ETag, Expires, Content-Location, and Vary.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 206 is sent.
//# Otherwise, a sender MUST generate all of the representation header fields that would have been sent in a 200
//# (OK) response to the same request.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.1
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 206 is sent.
//# If a single part is being transferred, the server generating the 206 response MUST generate a Content-Range
//# header field, describing what range of the selected representation is enclosed, and a content consisting of
//# the range.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.2
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 206 is sent.
//# If multiple parts are being transferred, the server generating the 206 response MUST generate
//# "multipart/byteranges" content, as defined in Section 14.6, and a Content-Type header field containing the
//# "multipart/byteranges" media type and its required boundary parameter.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.2
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 206 is sent.
//# To avoid confusion with single-part responses, a server MUST NOT generate a Content-Range header field in
//# the HTTP header section of a multiple part response (this field will be sent in each part instead).
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.2
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 206 is sent.
//# Within the header area of each body part in the multipart content, the server MUST generate a Content-Range
//# header field corresponding to the range being enclosed in that body part.
//= https://www.rfc-editor.org/rfc/rfc9110#section-15.3.7.2
//= type=exception
//= reason=Vacuous: the only statuses sent are `static_response`'s 200, 304, 405, 412 and 501, `spec_answer`'s 421 and h3's own 421, 431 and 501 (`req_outs`), so no 206 is sent.
//# A server MUST NOT generate a multipart response to a request for a single range, since a client that does
//# not request multiple parts might not support multipart responses.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.4
//= type=exception
//= reason=Vacuous: `StaticHandler` keeps no state, so it has no other resource it wishes a PUT applied to.
//# If the origin server will not make the requested PUT state change to the target resource and instead wishes
//# to have it applied to a different resource, such as when the resource has been moved to a different URI,
//# then the origin server MUST send an appropriate 3xx (Redirection) response; the user agent MAY then make its
//# own decision regarding whether or not to redirect the request.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.4
//= type=exception
//= reason=Vacuous: `StaticHandler` keeps no state (a unit struct), so a PUT neither creates nor modifies a representation.
//# If the target resource does not have a current representation and the PUT successfully creates one, then the
//# origin server MUST inform the user agent by sending a 201 (Created) response.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.4
//= type=exception
//= reason=Vacuous: `StaticHandler` keeps no state (a unit struct), so a PUT neither creates nor modifies a representation.
//# If the target resource does have a current representation and that representation is successfully modified
//# in accordance with the state of the enclosed representation, then the origin server MUST send either a 200
//# (OK) or a 204 (No Content) response to indicate successful completion of the request.
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.2.1
//= type=exception
//= reason=Vacuous: `StaticHandler` keeps no state (a unit struct), so no method performs an unsafe action.
//# If the purpose of such a resource is to perform an unsafe action, then the resource owner MUST disable or
//# disallow that action when it is accessed using a safe request method.
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.6
//= type=exception
//= reason=Vacuous: every CONNECT is answered 501 (`req_outs`), so none gets a 2xx.
//# A server MUST NOT send a Content-Length header field in any 2xx (Successful) response to a CONNECT request
//# (Section 9.3.6).
//= https://www.rfc-editor.org/rfc/rfc9110#section-9.3.6
//= type=exception
//= reason=Vacuous: every CONNECT is answered 501 (`req_outs`), so none gets a 2xx.
//# A server MUST NOT send any Transfer-Encoding or Content-Length header fields in a 2xx (Successful) response
//# to CONNECT.
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.3.3
//= type=exception
//= reason=Vacuous: the one content sent is `RESPONSE_BODY`, not a multipart body.
//# The message body is itself a protocol element; a sender MUST generate only CRLF to represent line breaks
//# between body parts.
//= https://www.rfc-editor.org/rfc/rfc9110#section-8.4
//= type=exception
//= reason=Vacuous: no content coding is applied: `StaticHandler` returns `RESPONSE_BODY` and `response_wire` sends it unchanged.
//# If one or more encodings have been applied to a representation, the sender that applied the encodings MUST
//# generate a Content-Encoding header field that lists the content codings in the order in which they were
//# applied.
//= https://www.rfc-editor.org/rfc/rfc9110#section-6.5.1
//= type=exception
//= reason=Vacuous: h3 sends no trailer section: a response is one HEADERS frame, then DATA (`response_wire`, `body_piece_outs`).
//# A sender MUST NOT generate a trailer field unless the sender knows the corresponding header field name's
//# definition permits the field to be sent in trailers.
//= https://www.rfc-editor.org/rfc/rfc9110#section-6.2
//= type=exception
//= reason=Vacuous: an HTTP/3 message has no version field; the version is fixed by the ALPN `h3`.
//# A server MUST NOT send a version to which it is not conformant.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.5
//= type=exception
//= reason=Vacuous: HTTP/3 allows no such whitespace: RFC 9114 section 10.3 makes the message malformed, and `valid_field_value` refuses it.
//# When a specific version of HTTP allows such whitespace to appear in a message, a field parsing
//# implementation MUST exclude such whitespace prior to evaluating the field value.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.1.2
//= type=exception
//= reason=Vacuous: the server parses no list-based field and refuses none for its members: h3 reads content-length, host, cookie and TE (whose one value RFC 9114 section 4.2 fixes), the handler the method, and If-Match and If-None-Match only to compare them with `*`.
//# A recipient MUST parse and ignore a reasonable number of empty list elements: enough to handle common
//# mistakes by senders that merge values, but not so much that they could be used as a denial-of- service
//# mechanism.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.1.2
//= type=exception
//= reason=Vacuous: the server parses no list-based field and refuses none for its members: h3 reads content-length, host, cookie and TE (whose one value RFC 9114 section 4.2 fixes), the handler the method, and If-Match and If-None-Match only to compare them with `*`.
//# In other words, a recipient MUST accept lists that satisfy the following syntax:
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.3
//= type=exception
//= reason=Vacuous: the server parses no field whose grammar has bad whitespace: h3 reads content-length, host, cookie and TE, the handler the method, and If-Match and If-None-Match only to compare them with `*`.
//# A recipient MUST parse for such bad whitespace and remove it before interpreting the protocol element.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.4
//= type=exception
//= reason=Vacuous: the server parses no quoted-string: h3 reads content-length, host, cookie and TE, the handler the method, and If-Match and If-None-Match only to compare them with `*`.
//# Recipients that process the value of a quoted-string MUST handle a quoted-pair as if it were replaced by the
//# octet following the backslash.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.7
//= type=exception
//= reason=Vacuous: the server parses no timestamp: its representation has no modification date, so section 13.1.3 and 13.1.4 have it ignore the date conditions.
//# A recipient that parses a timestamp value in an HTTP field MUST accept all three HTTP-date formats.
//= https://www.rfc-editor.org/rfc/rfc9110#section-5.6.7
//= type=exception
//= reason=Vacuous: the server parses no timestamp: its representation has no modification date, so section 13.1.3 and 13.1.4 have it ignore the date conditions.
//# Recipients of a timestamp value in rfc850-date format, which uses a two-digit year, MUST interpret a
//# timestamp that appears to be more than 50 years in the future as representing the most recent year in the
//# past that had the same last two digits.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.3
//= type=exception
//= reason=Vacuous: the server parses no timestamp: its representation has no modification date, so section 13.1.3 and 13.1.4 have it ignore the date conditions.
//# A recipient MUST interpret an If-Modified-Since field value's timestamp in terms of the origin server's
//# clock.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.4
//= type=exception
//= reason=Vacuous: the server parses no timestamp: its representation has no modification date, so section 13.1.3 and 13.1.4 have it ignore the date conditions.
//# A recipient MUST interpret an If-Unmodified-Since field value's timestamp in terms of the origin server's
//# clock.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.4
//= type=exception
//= reason=Vacuous: the representation has no modification date, so the rule above has the field ignored and the condition is never evaluated.
//# When an origin server receives a request that selects a representation and that request includes an
//# If-Unmodified-Since header field without an If-Match header field, the origin server MUST evaluate the
//# If-Unmodified-Since condition per Section 13.2 prior to performing the method.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.4
//= type=exception
//= reason=Vacuous: the representation has no modification date, so the rule above has the field ignored and the condition is never evaluated.
//# An origin server that evaluates an If-Unmodified-Since condition MUST NOT perform the requested method if
//# the condition evaluates to false.
//= https://www.rfc-editor.org/rfc/rfc9110#section-13.1.5
//= type=exception
//= reason=Vacuous: Range is not supported, so the origin-server rule above has If-Range ignored and the condition is never evaluated.
//# A server that receives an If-Range header field on a Range request MUST evaluate the condition per Section
//# 13.2 prior to performing the method.
//= https://www.rfc-editor.org/rfc/rfc9110#section-14.1.2
//= type=exception
//= reason=Vacuous: Range is not supported and is ignored unparsed (section 14.2), so no range numeral is converted.
//# Since there is no predefined limit to the length of content, recipients MUST anticipate potentially large
//# decimal numerals and prevent parsing errors due to integer conversion overflows.
