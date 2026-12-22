//! QPACK (RFC 9204).
pub mod int;
pub mod static_table;
pub mod static_find;
pub mod huffman_table;
pub mod huffman;
pub mod field_section;
pub mod instructions;
pub mod section;
pub mod section_thm;
pub mod section_dec;
pub mod static_sum;

// The MUSTs of RFC 9204 that do not bind this server (docs/conventions.md, "RFC annotations").
//= https://www.rfc-editor.org/rfc/rfc9204#section-2.1.1
//= type=exception
//= reason=Declined (QPACK dynamic table): our encoder inserts nothing, refers to no dynamic entry and sends no encoder instruction.
//# If the dynamic table does not contain enough room for a new entry without evicting other entries, and the
//# entries that would be evicted are not evictable, the encoder MUST NOT insert that entry into the dynamic table
//# (including duplicates of existing entries).
//= https://www.rfc-editor.org/rfc/rfc9204#section-2.1.2
//= type=exception
//= reason=Declined (QPACK dynamic table): our encoder inserts nothing, refers to no dynamic entry and sends no encoder instruction.
//# An encoder MUST limit the number of streams that could become blocked to the value of
//# SETTINGS_QPACK_BLOCKED_STREAMS at all times.
//= https://www.rfc-editor.org/rfc/rfc9204#section-3.2.2
//= type=exception
//= reason=Declined (QPACK dynamic table): our encoder inserts nothing, refers to no dynamic entry and sends no encoder instruction.
//# The encoder MUST NOT cause a dynamic table entry to be evicted unless that entry is evictable; see Section
//# 2.1.1.
//= https://www.rfc-editor.org/rfc/rfc9204#section-3.2.3
//= type=exception
//= reason=Declined (QPACK dynamic table): our encoder inserts nothing, refers to no dynamic entry and sends no encoder instruction.
//# The encoder MUST NOT set a dynamic table capacity that exceeds this maximum, but it can choose to use a lower
//# dynamic table capacity; see Section 4.3.1.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.3.1
//= type=exception
//= reason=Declined (QPACK dynamic table): our encoder inserts nothing, refers to no dynamic entry and sends no encoder instruction.
//# The new capacity MUST be lower than or equal to the limit described in Section 3.2.3.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.3.1
//= type=exception
//= reason=Declined (QPACK dynamic table): our encoder inserts nothing, refers to no dynamic entry and sends no encoder instruction.
//# This MUST NOT cause the eviction of entries that are not evictable; see Section 2.1.1.
//= https://www.rfc-editor.org/rfc/rfc9204#section-2.2.2.1
//= type=exception
//= reason=Declined (QPACK dynamic table): our capacity is 0, so an encoded section that refers to a dynamic entry is refused, and no entry exists to be duplicated.
//# After the decoder finishes decoding a field section encoded using representations containing dynamic table
//# references, it MUST emit a Section Acknowledgment instruction (Section 4.4.1).
//= https://www.rfc-editor.org/rfc/rfc9204#section-3.2
//= type=exception
//= reason=Declined (QPACK dynamic table): our capacity is 0, so an encoded section that refers to a dynamic entry is refused, and no entry exists to be duplicated.
//# Therefore, duplicate entries MUST NOT be treated as an error by the decoder.
//= https://www.rfc-editor.org/rfc/rfc9204#section-3.2.3
//= type=exception
//= reason=Declined (0-RTT): no 0-RTT is accepted, so no setting is remembered.
//# If the remembered value is non-zero, the server MUST send the same non-zero value in its SETTINGS frame.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.5.4
//= type=exception
//= reason=Intermediary-only: we are an origin server and never re-encode or forward a received field; our encoder never sets the 'N' bit.
//# When the 'N' bit is set, the encoded field line MUST always be encoded with a literal representation.
//= https://www.rfc-editor.org/rfc/rfc9204#section-4.5.4
//= type=exception
//= reason=Intermediary-only: we are an origin server and never re-encode or forward a received field; our encoder never sets the 'N' bit.
//# In particular, when a peer sends a field line that it received represented as a literal field line with the 'N'
//# bit set, it MUST use a literal representation to forward this field line.
//= https://www.rfc-editor.org/rfc/rfc9204#section-7.1.3
//= type=exception
//= reason=Intermediary-only: we are an origin server and never re-encode or forward a received field; our encoder never sets the 'N' bit.
//# An intermediary MUST NOT re-encode a value that uses a literal representation with the 'N' bit set with another
//# representation that would index it.
//= https://www.rfc-editor.org/rfc/rfc9204#section-7.1.3
//= type=exception
//= reason=Intermediary-only: we are an origin server and never re-encode or forward a received field; our encoder never sets the 'N' bit.
//# If QPACK is used for re-encoding, a literal representation with the 'N' bit set MUST be used.
//= https://www.rfc-editor.org/rfc/rfc9204#section-7.1.3
//= type=exception
//= reason=Intermediary-only: we are an origin server and never re-encode or forward a received field; our encoder never sets the 'N' bit.
//# If HPACK is used for re-encoding, the never-indexed literal representation (see Section 6.2.3 of [RFC7541]) MUST
//# be used.

// The MUSTs of RFC 7541 (HPACK) that QPACK does not take.
//= https://www.rfc-editor.org/rfc/rfc7541#section-2.1
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# An encoder MUST order header field representations in the header block according to their ordering in the
//# original header list.
//= https://www.rfc-editor.org/rfc/rfc7541#section-2.1
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# A decoder MUST order header fields in the decoded header list according to their ordering in the header block.
//= https://www.rfc-editor.org/rfc/rfc7541#section-2.3.2
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# Therefore, duplicate entries MUST NOT be treated as an error by a decoder.
//= https://www.rfc-editor.org/rfc/rfc7541#section-2.3.3
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# Indices strictly greater than the sum of the lengths of both tables MUST be treated as a decoding error.
//= https://www.rfc-editor.org/rfc/rfc7541#section-3.2
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# To ensure that the decoding will successfully produce a header list, a decoder MUST obey the following rules.
//= https://www.rfc-editor.org/rfc/rfc7541#section-4.2
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# An encoder can choose to use less capacity than this maximum size (see Section 6.3), but the chosen size MUST
//# stay lower than or equal to the maximum set by the protocol.
//= https://www.rfc-editor.org/rfc/rfc7541#section-4.2
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# This dynamic table size update MUST occur at the beginning of the first header block following the change to the
//# dynamic table size.
//= https://www.rfc-editor.org/rfc/rfc7541#section-4.2
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# In the case that this size is changed more than once in this interval, the smallest maximum table size that
//# occurs in that interval MUST be signaled in a dynamic table size update.
//= https://www.rfc-editor.org/rfc/rfc7541#section-6.1
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# It MUST be treated as a decoding error if found in an indexed header field representation.
//= https://www.rfc-editor.org/rfc/rfc7541#section-6.2.3
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# Intermediaries MUST use the same representation for encoding this header field.
//= https://www.rfc-editor.org/rfc/rfc7541#section-6.2.3
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# When a header field is represented as a literal header field never indexed, it MUST always be encoded with this
//# specific literal representation.
//= https://www.rfc-editor.org/rfc/rfc7541#section-6.2.3
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# In particular, when a peer sends a header field that it received represented as a literal header field never
//# indexed, it MUST use the same representation to forward this header field.
//= https://www.rfc-editor.org/rfc/rfc7541#section-6.3
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# The new maximum size MUST be lower than or equal to the limit determined by the protocol using HPACK.
//= https://www.rfc-editor.org/rfc/rfc7541#section-6.3
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# A value that exceeds this limit MUST be treated as a decoding error.
//= https://www.rfc-editor.org/rfc/rfc7541#section-7.1.3
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# An intermediary MUST NOT re-encode a value that uses the never- indexed literal representation with another
//# representation that would index it.
//= https://www.rfc-editor.org/rfc/rfc7541#section-7.1.3
//= type=exception
//= reason=HPACK's header block, tables and representations are not used: QPACK (RFC 9204) replaces them, and takes only the integers (§5.1) and string literals (§5.2).
//# If HPACK is used for re-encoding, the never-indexed literal representation MUST be used.
