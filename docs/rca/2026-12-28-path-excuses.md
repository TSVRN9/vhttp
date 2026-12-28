# Act::Path could flee to an address it cannot use (C6)

**Defect.** `master::path_ok` let `Act::Path` take the connection, where it could use neither the address of the packet just opened nor the one it
was on, to any validated address, one it could not send to either (no connection ID left for it, or too small), after which it owes nothing
there (RFC 9000 §9.3: "An endpoint only changes the address to which it sends packets in response to the highest-numbered non-probing packet";
§9.3.2 reverts to an address in order to use it).

**Escape.** `critic::lawful::lemma_goes_astray_rejects` refuses a third address while the old path can be used. None asked about the third address itself.

**Class.** C6 (a statement that a bad server meets): a permission bounded on the side left and not on the side taken.

**Fix.** `path_ok`'s second way asks `!unusable` of the address it goes to. `quic` takes only a usable path there (`Connection::other_home`,
`Paths::last_validated`); that the server's runs meet `path_ok` at all is row mm-path-act.

**Catch.** `critic::lawful::lemma_flees_to_useless_rejects`.

**Statement.** `master::path_ok`.

**Evidence.** The lemma does not follow from the old clause, whose second way asked only `validated` of the destination.

**Sweep.** Read: `path_ok`, `current_path`, `validated`, `cid_for`, `sent_allowed`, `may_reach`, `owes_wide`. Left open: rows path-lower-nonprobing,
path-id-set-aside, path-challenge-small, path-wide-waits; `sent_allowed` still sends data on a path too small (row rt4-small-path, known before).
The excuses of `owes_left`, `underway` and `challenge_out` are being changed beside this one (row path-challenge-out-wide).
