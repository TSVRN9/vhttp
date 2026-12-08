#!/usr/bin/env python3
"""sc_vrename.py: the view vocabularies' names (scaffold SC-3). Not a gate; it rewrites Verus source that Verus checks.

The view types (`SpecConn`, `SpecH3`, `SpecH3Server`, `SpecQuicServer`) carry today's accessor names prefixed `v_`
(`old.v_phase_spec()` for `Connection::phase_spec`), and the transcribed free fns likewise (`v_drained_kept`). The
rfc-quantity gate resolves names, not types (tools/rfc_quantity.py: an ambiguous method or fn name fails closed), so a
view method or fn may not share a name with any spec fn an `allowed_*err` predicate reaches. `vrename` renames, in
code only (comments keep their text):
  - definitions `spec fn N(` of the given names;
  - method calls `R.N(` whose receiver R is one of the given view-typed identifiers, or a call chain ending in a
    renamed accessor (`.v_conn_spec()`, `.v_h3_spec()`), and `T::N(` for a view type T;
  - free calls `N(` of the given fn names, and those names inside `use ..api_spec..` import lists.
With FILE arguments it applies that to hand-written files once (`--names` from the generators' lists below).
"""
import re
import sys

VIEW_TYPES = ('SpecConn', 'SpecH3', 'SpecH3Server', 'SpecQuicServer')
CHAINS = (r'\.v_conn_spec\(\)', r'\.v_h3_spec\(\)')


def code_part(ln):
    i = ln.find('//')
    return (ln, '') if i < 0 else (ln[:i], ln[i:])


def vrename(text, methods, frees, recvs):
    methods, frees = sorted(set(methods), key=len, reverse=True), sorted(set(frees), key=len, reverse=True)
    out = []
    ralt = '|'.join([r'\b%s\b' % re.escape(r) for r in sorted(recvs, key=len, reverse=True)] + list(CHAINS))
    mpat = re.compile(r'(%s)(\s*)\.(%s)\(' % (ralt, '|'.join(methods))) if methods else None
    tpat = re.compile(r'\b(%s)::(%s)\(' % ('|'.join(VIEW_TYPES), '|'.join(methods))) if methods else None
    dpat = re.compile(r'\bspec fn (%s)\b' % '|'.join(methods + frees)) if methods + frees else None
    fpat = re.compile(r'(?<![.\w:])(%s)\(' % '|'.join(frees)) if frees else None
    for ln in text.split('\n'):
        code, com = code_part(ln)
        if dpat:
            code = dpat.sub(lambda m: 'spec fn v_' + m.group(1), code)
        if mpat:
            prev = None
            while prev != code:
                prev = code
                code = mpat.sub(lambda m: m.group(1) + m.group(2) + '.v_' + m.group(3) + '(', code)
            code = tpat.sub(lambda m: m.group(1) + '::v_' + m.group(2) + '(', code)
        if fpat:
            code = fpat.sub(lambda m: 'v_' + m.group(1) + '(', code)
        if code.lstrip().startswith('use ') and ('api_spec' in code or 'super::' in code) and frees:
            code = re.sub(r'\b(%s)\b(?=\s*[,}])' % '|'.join(frees), lambda m: 'v_' + m.group(1), code)
        out.append(code + com)
    return '\n'.join(out)


# The names each view type and vocabulary file defines (kept here so generators and hand-written files agree).
H3_METHODS = ['closed', 'ctrl_bytes', 'goaways', 'highest_accepted', 'peer_max_field_section', 'req_state', 'req_known',
              'req_receiving', 'req_respondable', 'req_hist', 'buffered_of', 'uni_known', 'uni_hist', 'uni_seen']
H3_FREES = ['step', 'rejected_id', 'frame', 'state_before', 'req_fed', 'uni_fed', 'req_call', 'start_outs',
            'shutdown_outs']
H3S_METHODS = ['conn_spec', 'h3_spec', 'started_spec', 'idle_spec', 'emitted', 'written', 'dropped']
H3S_FREES = ['one_call', 'fed']
QS_METHODS = ['conn_spec', 'keys_spec', 'tls_log', 'level_spec', 'one_rtt_forgotten', 'has_backlog_spec',
              'crypto_pending_spec', 'backlog_measure', 'pending_unread', 'fed_spec']
QS_FREES = ['fed_kept', 'loads_ok', 'report_code', 'spec_key_events', 'past_received', 'tls_unconsumed',
            'key_changes_allowed_err', 'tp_allowed_err', 'complete_allowed_err', 'apply_allowed_err', 'feed_allowed_err']


def conn_names():
    """SpecConn's methods and the conn vocabulary's free fns, read from the generated conn_vocab.rs."""
    import os
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'crates', 'quic', 'src', 'api_spec',
                     'conn_vocab.rs')
    t = open(p).read()
    i = t.index('impl SpecConn {')
    j = t.index('\n}\n', i)
    ms = re.findall(r'spec fn v_(\w+)\(&self', t[i:j])
    fs = re.findall(r'^pub (?:open |closed )?spec fn v_(\w+)\(', t[j:], re.M)
    return ms, fs


ALL_RECVS = ['self', 'old', 'new', 'o', 'n', 'c', 'c0', 'c1', 'c2', 'c3', 'h0', 'h1', 'hm', 'hs', 'q', 's', 's1',
             's2', 's3', 'm', 'a', 'b', 'conn', 'chain', 'w']


def view_methods(rel):
    """The accessors a view file defines (`impl Spec..` blocks' `spec fn v_<name>(&self`), so a new accessor needs no
    edit here (req_answerable and req_body_open were missing from the lists above)."""
    import os
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', rel)
    return re.findall(r'spec fn v_(\w+)\(&self', open(p).read())


def all_names():
    cm, cf = conn_names()
    vm = (view_methods('crates/h3/src/api_spec/h3_view.rs') + view_methods('crates/quic/src/api_spec/h3s_view.rs')
          + view_methods('crates/quictls/src/api_spec/qs_view.rs'))
    return cm + H3_METHODS + H3S_METHODS + QS_METHODS + vm, cf + H3_FREES + H3S_FREES + QS_FREES


if __name__ == '__main__':
    ms, fs = all_names()
    for p in sys.argv[1:]:
        t = open(p).read()
        n = vrename(t, ms, fs, ALL_RECVS)
        if n != t:
            open(p, 'w').write(n)
            print('sc_vrename: %s' % p)
