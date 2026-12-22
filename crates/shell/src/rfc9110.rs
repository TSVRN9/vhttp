//! The MUSTs of RFC 9110 that do not bind this server (docs/conventions.md, "RFC annotations"): an origin server over HTTP/3
//! whose handler is `StaticHandler` (handler.rs). A handler of the user's own answers for the ones about its responses.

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
