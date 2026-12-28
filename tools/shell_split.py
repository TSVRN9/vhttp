#!/usr/bin/env python3
"""shell_split.py critic|model: the split of crates/shell (docs/design/gatespeed.md), as moves that can be replayed on a branch that has
not merged it. Run at the repository root of a tree that still has crates/shell whole. It moves files with `git mv`, moves single
items by name, and writes the new crates' roots from shell's own `mod` declarations, so modules a branch added go along.

critic: `critic` and `second_pass` become crates/shellcritic, which nothing depends on.
model: everything but the server and its units becomes crates/shellmodel, below crates/shell. Run it after critic.
Then, by hand: `cargo metadata` (Cargo.lock), `scripts/textgate.sh --pins`, and the rfc-quantity digests (`ALLOW_DIGEST` and the
`root` lines, --print-digest): they hash crate names, so a move changes them and a reviewer has to say the text did not."""
import hashlib
import importlib.util
import os
import re
import subprocess
import sys

spec = importlib.util.spec_from_file_location('affected', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'incr', 'affected.py'))
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)

SHELL = 'crates/shell/src'
MODEL = 'crates/shellmodel/src'
# the constants, specs and small lemmas of the top modules that modules below them read: model() moves them down by name
DOWN = {
    'sockaddr': 'v4_prefix no_link sockaddr_bytes sockaddr_addr pktinfo4 pktinfo6 ctl_local ctl_bytes'.split(),
    'host': 'MAX_FILE Strs joined micros random_calls'.split(),
    'io': 'OPEN_LEN SEC_LEN RAND_POOL RAND_DRAW rand_of first_of second_of'.split(),
    'units': ('units_inv work_due slots_inv slot_inv booted swept cids_fewer polled_on sent_polled lemma_sent_polled lemma_frame_join '
        'timer_due deadline_ok sent_since slot_due UnitOut tail_served torn request_met unit_served tail_ok').split(),
    'sys': 'RAND_CHUNK Call'.split(),
    'handler': ('RESPONSE_BODY CT_NAME CT_VALUE M_GET M_HEAD M_POST M_PUT M_DELETE M_CONNECT M_OPTIONS M_TRACE ALLOW_NAME ALLOW_VALUE '
        'IF_MATCH IF_NONE_MATCH STAR served_method lemma_methods rfc_method_known field_values is_star rfc_precondition '
        'static_status static_response spec_answer').split(),
    'units_g/tail_view': 'tail_chain drained tail_done met_at'.split(),
    'units_g/state': 'SLOT_BYTES'.split(),
    'units_g/needs': 'qlog no_adds issues_from'.split(),
    'units_g/routes': 'lemma_find_push lemma_member_push lemma_member_drop lemma_member_contains lemma_drop_nodup'.split(),
    'units_g/qsg_needs': 'lemma_qsg_paths lemma_qsg_paths_moved lemma_qsg_part'.split(),
}
# what stays in crates/shell: the exec code and the server's glue, which nothing below reads
TOP = 'server host units io turns backlog handler sockaddr sys timers units_g'.split()


def read(p):
    with open(p, encoding='utf-8') as f:
        return f.read()


def write(p, s):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f:
        f.write(s)


def git(*a):
    subprocess.run(['git'] + list(a), check=True)


def move(a, b):
    os.makedirs(os.path.dirname(b), exist_ok=True)
    git('mv', a, b)


def cut(src, name):
    """Take the item NAME (with its doc comments and attributes) out of file SRC and return its text."""
    s = read(src)
    lines = s.split('\n')
    head = re.compile(r'^\s*(pub(\([a-z]+\))? )?((open|closed|uninterp|broadcast|tracked|ghost) )*((spec|proof|exec) )?(const )?'
                      r'(fn|const|enum|struct|type|trait|mod) ' + re.escape(name) + r'\b')
    at = [i for i, l in enumerate(lines) if head.match(l)]
    if len(at) != 1:
        sys.exit('shell_split: %d items %s in %s' % (len(at), name, src))
    a = at[0]
    while a > 0 and re.match(r'\s*(///|//=|//#|//[^/!]|#\[)', lines[a - 1]):
        a -= 1
    # the item ends where the tokenizer says it does: try growing ends until the tokens from `a` hold one whole item
    b = at[0]
    while True:
        b += 1
        t = A.tokens('\n'.join(lines[a:b]) + '\n')
        t2 = A.tokens('\n'.join(lines[a:]))
        e = A.item(t2, 0)[0]
        if len(t) >= e:
            break
    item = '\n'.join(lines[a:b])
    rest = lines[:a] + lines[b:]
    if a < len(rest) and not rest[a].strip() and a > 0 and not rest[a - 1].strip():
        del rest[a]
    write(src, '\n'.join(rest))
    return item


def decls(lib):
    """lib.rs as (before the first `mod`, [(name, public, text)], after the last one); text holds the doc and cfg lines."""
    lines = lib.split('\n')
    out, first, last, i = [], None, 0, 0
    while i < len(lines):
        m = re.match(r'^(pub )?mod (\w+);', lines[i])
        if m:
            a = i
            while a > last and re.match(r'(///|#\[)', lines[a - 1]):
                a -= 1
            if first is None:
                first = a
            elif any(l.strip() for l in lines[last:a]):
                sys.exit('shell_split: lib.rs has other text among its mods at line %d' % (last + 1))
            out.append((m[2], bool(m[1]), '\n'.join(lines[a:i + 1])))
            last = i + 1
        i += 1
    return '\n'.join(lines[:first]), out, '\n'.join(lines[last:])


def files(root):
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith('.rs'):
                yield os.path.join(d, f)


def cfg_of(text):
    return ''.join(l + '\n' for l in text.split('\n') if l.startswith('#[cfg'))


def public(item):
    """ITEM with its head line `pub` (a private spec fn's body was its module's own: `open` keeps it readable there)"""
    lines = item.split('\n')
    i = next(i for i, l in enumerate(lines) if not re.match(r'\s*(//|#\[)', l))
    l = lines[i]
    if not re.match(r'\s*pub ', l):
        l = re.sub(r'^(\s*)pub\([a-z]+\) ', r'\1', l)
        l = re.sub(r'^(\s*)spec ', r'\1open spec ', l)
        lines[i] = re.sub(r'^(\s*)', r'\1pub ', l, count=1)
    return '\n'.join(lines)


USE = re.compile(r'^((?:#\[(?:cfg|allow)[^\n]*\n)*)(pub )?use ([^;]+);[^\n]*$', re.M)


def uses_for_model(s, here):
    """the `use`s of file S that the model has too: of a top module, only the items moved down"""
    out = []
    for m in USE.finditer(s):
        path = ''.join(m[3].split())
        attr = m[1]
        text = ' '.join(m[3].split())
        if path.startswith('super::'):
            path = '::'.join(['crate'] + here[:-1]) + path[len('super'):]
            text = path
        if not path.startswith('crate::') or path.split('::')[1].rstrip(';') not in TOP:
            out.append(attr + 'use %s;' % text)
            continue
        if '{' in path:
            head, last = path[:path.index('{') - 2], path[path.index('{'):]
        else:
            head, _, last = path.rpartition('::')
        mod = head[len('crate::'):].replace('::', '/')
        if mod not in DOWN:
            continue
        if last == '*':
            out.append(attr + 'use %s::*;' % head)
            continue
        names = [n for n in last.strip('{}').split(',') if n in DOWN[mod]]
        if names:
            out.append(attr + 'use %s::{%s};' % (head, ', '.join(names)))
    return out


def modname(path):
    p = path[len(SHELL) + 1:-3].split('/')
    return p[:-1] if p[-1] == 'mod' else p


def reexport(path, line):
    """put LINE after the last top-level `use` of file PATH"""
    s = read(path)
    ends = [m.end() for m in USE.finditer(s)]
    at = ends[-1] if ends else s.index('verus! {') - 1
    write(path, s[:at] + '\n' + line + s[at:])


def tracked_text():
    for p in subprocess.run(['git', 'ls-files', '-z'], stdout=subprocess.PIPE, check=True).stdout.decode().split('\0'):
        if p and not p.startswith(('docs/rca/', 'docs/design/', 'tools/shell_split.py', 'crates/')) and os.path.isfile(p):
            yield p


def model():
    heads = {}
    for mod, names in DOWN.items():
        src = '%s/%s.rs' % (SHELL, mod)
        uses = uses_for_model(read(src), mod.split('/'))
        items = [public(cut(src, n)) for n in names]
        heads[mod] = '//! The constants, specs and small lemmas of shell\'s `%s` that the modules below it read.\n#![allow(unused_imports)]\n' % (
            mod.replace('/', '::'))
        if 'use vstd::prelude::*;' not in uses:
            uses.insert(0, 'use vstd::prelude::*;')
        write('%s/%s.rs' % (MODEL, mod), heads[mod] + '\n'.join(uses) + '\n\nverus! {\n\n' + '\n\n'.join(items) + '\n\n} // verus!\n')
        reexport(src, 'pub use shellmodel::%s::*;' % mod.replace('/', '::'))

    moved = [f for f in files(SHELL) if f != SHELL + '/lib.rs' and modname(f)[0] not in TOP]
    for f in moved:
        move(f, MODEL + f[len(SHELL):])
        s = read(MODEL + f[len(SHELL):])
        if 'pub(crate) ' in s:
            write(MODEL + f[len(SHELL):], s.replace('pub(crate) ', 'pub '))

    head, ds, tail = decls(read(SHELL + '/lib.rs'))
    below = [(n, public_, t) for n, public_, t in ds if n not in TOP]
    split = sorted({m.split('/')[0] for m in DOWN})
    exports = {}
    for n, public_, t in below:
        if public_:
            exports.setdefault(cfg_of(t), []).append(n)
    lines = ''.join('%spub use shellmodel::{%s};\n' % (c, ', '.join(ns)) for c, ns in exports.items())
    write(SHELL + '/lib.rs', head + '\n' + '\n'.join(t for n, _, t in ds if n in TOP) + '\n\n' + lines + tail)

    root = """//! What `shell`'s statement and its proofs are made of, below the server itself: the specs of the history and the master theorem, and
//! the lemmas about them. `shell` re-exports every module here under the same path, so a change confined to the server or its units
//! re-verifies `shell` alone.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
"""
    root += '\n'.join(t for _, _, t in below) + '\n' + ''.join('pub mod %s;\n' % n for n in split if n not in [b[0] for b in below])
    write(MODEL + '/lib.rs', root)
    subs = [m.split('/')[1] for m in DOWN if m.startswith('units_g/')]
    write(MODEL + '/units_g/mod.rs', '//! The parts of shell\'s `units_g` that the modules below it read.\n' + ''.join('pub mod %s;\n' % n for n in subs))

    s = manifest('shellmodel', '')
    write('crates/shellmodel/Cargo.toml', s)
    for c, was in (('shell', None), ('shellcritic', 'shell = { path = "../shell" }\n')):
        p = 'crates/%s/Cargo.toml' % c
        s = read(p)
        new = 'shellmodel = { path = "../shellmodel" }\n'
        s = s.replace(was, new) if was else s.replace('h3 = { path = "../h3" }\n', 'h3 = { path = "../h3" }\n' + new, 1)
        write(p, s)
    p = 'crates/shellcritic/src/lib.rs'
    write(p, read(p).replace('use shell::', 'use shellmodel::'))
    git('add', 'crates')


def sub(p, old, new):
    s = read(p)
    if new not in s:
        if old not in s:
            sys.exit('shell_split: %s: no %r' % (p, old))
        write(p, s.replace(old, new))


def register(crate, before, after):
    """the gates' own lists of crates: CRATE goes into the dependency order (BEFORE -> AFTER) and under the rlimit cap"""
    for p in ('scripts/rlimit-gate.sh', 'scripts/gate-demos.sh'):
        sub(p, before, after)
    for p in ('scripts/rlimit-gate.sh', 'scripts/quick.sh'):
        sub(p, '|shell|', '|shell|%s|' % crate)
    deps = sorted(re.findall(r'^([\w-]+) = ', read('crates/%s/Cargo.toml' % crate).split('[dependencies]')[1].split('\n[')[0], re.M))
    deps = sorted('vstd@0.0.0-2026-10-04-0306' if d == 'vstd' else d for d in deps)
    p = 'tools/deps-allow.txt'
    s = read(p)
    if '\n%s: ' % crate not in s:
        write(p, s.replace('\nos: ', '\n%s: %s\nos: ' % (crate, ' '.join(sorted(deps))), 1))


def relist():
    """tools/proof-uncalled.txt and tools/rfc-quantity-allow.txt name a fn by its crate"""
    have = {c: ''.join(read(f) for f in files('crates/%s/src' % c)) for c in ('shell', 'shellmodel', 'shellcritic') if os.path.isdir('crates/' + c)}

    def crate(m):
        hit = [c for c, t in have.items() if re.search(r'\bfn %s\b' % m[1], t)]
        return '%s::%s' % (hit[0], m[1]) if len(hit) == 1 else m[0]
    for p in ('tools/proof-uncalled.txt', 'tools/rfc-quantity-allow.txt'):
        write(p, re.sub(r'\bshell(?:model|critic)?::(\w+)(?=\t)', crate, read(p)))


def redigest(mutant, was, now):
    """a moved mutant keeps its changed lines; its recorded digest names the crate (tools/mutants.py `changed`), so it goes with it"""
    def digest(text):
        out = []
        for l in text.split('\n'):
            if l.startswith('+++ '):
                m = re.match(r'(?:b/)?crates/([^/]+)/', l[4:])
                out.append('F ' + ('crates/' + m[1] if m else l[4:]))
            elif l[:1] in ('+', '-') and not l.startswith('--- '):
                out.append(l)
        return hashlib.sha256('\n'.join(out).encode()).hexdigest()[:16]
    p = 'tools/mutants-changes.txt'
    write(p, read(p).replace('%s %s\n' % (mutant, digest(was)), '%s %s\n' % (mutant, digest(now))))


def regen():
    """a mutant patch of a file an item was cut from applies only at an offset now: write it again from what it does"""
    git('add', '-A', 'crates')
    for p in sorted(os.listdir('tools/mutants')):
        p = 'tools/mutants/' + p
        if not p.endswith('.patch') or 'crates/shell' not in read(p):
            continue
        r = subprocess.run(['git', 'apply', '--check', '-v', p], stderr=subprocess.PIPE, check=True)
        if b'offset' not in r.stderr:
            continue
        git('apply', p)
        write(p, subprocess.run(['git', 'diff', '--', 'crates'], stdout=subprocess.PIPE, check=True).stdout.decode())
        git('checkout', '--', 'crates')


def repath():
    """point every tracked list and patch at a moved file's new path"""
    relist()
    new = {}
    for root in ('crates/shellmodel/src', 'crates/shellcritic/src'):
        for f in files(root):
            rel = f[len(root) + 1:]
            old = SHELL + '/' + rel
            if rel != 'lib.rs' and not os.path.exists(old):
                new[old] = f
    pat = re.compile(r'crates/shell/src/[\w/]+\.rs')
    for p in tracked_text():
        try:
            s = read(p)
        except UnicodeDecodeError:
            continue
        t = pat.sub(lambda m: new.get(m[0], m[0]), s)
        if t != s:
            write(p, t)
            if p.endswith('.patch'):
                redigest(os.path.basename(p)[:-len('.patch')], s, t)
    regen()


def manifest(name, extra):
    s = read('crates/shell/Cargo.toml')
    s = s.split('[dev-dependencies]')[0].rstrip('\n') + '\n'
    s = s.replace('name = "shell"', 'name = "%s"' % name)
    return s.replace('h3 = { path = "../h3" }\n', 'h3 = { path = "../h3" }\n' + extra)


def critic():
    moved = 'lemma_upto_bounds'
    item = cut(SHELL + '/critic/ended.rs', moved)
    s = read(SHELL + '/gone_first.rs')
    s = s.replace('use crate::critic::ended::%s;\n' % moved, '')
    end = s.rindex('\n} // verus!')
    write(SHELL + '/gone_first.rs', s[:end].rstrip("\n") + "\n\n" + item + "\n" + s[end:])
    s = read(SHELL + '/critic/ended.rs')
    write(SHELL + '/critic/ended.rs', s.replace('\nverus! {\n', '\n#[cfg(verus_keep_ghost)]\nuse crate::gone_first::%s;\n\nverus! {\n' % moved, 1))

    # only the critic reads `lasts`, and Verus gives a dependent no spec fn that its own crate never mentions
    item = cut(SHELL + '/master/recovery.rs', 'lasts')
    s = read(SHELL + '/critic/decided.rs')
    write(SHELL + '/critic/decided.rs', s.replace('\nverus! {\n', '\nverus! {\n\n' + item + '\n', 1))

    new = 'crates/shellcritic/src'
    move(SHELL + '/critic', new + '/critic')
    move(SHELL + '/second_pass.rs', new + '/second_pass.rs')
    head, ds, tail = decls(read(SHELL + '/lib.rs'))
    gone = ('critic', 'second_pass')
    write(SHELL + '/lib.rs', head + '\n' + '\n'.join(t for n, _, t in ds if n not in gone) + '\n' + tail)

    used = set()
    for f in files(new):
        s = read(f)
        used |= set(re.findall(r'\bcrate::(\w+)', s))
        for group in re.findall(r'\bcrate::\{([^}]*)\}', s):
            used |= set(re.findall(r'(?:^|,)\s*(\w+)', group))
    known = {n: t for n, _, t in ds}
    uses = ''.join('%suse shell::%s;\n' % (cfg_of(known.get(n, '')), n) for n in sorted(used - set(gone)))
    root = """//! The critic of the server's statement (`critic`, `second_pass`), a crate of its own: nothing depends on it, so a change of a proof
//! elsewhere leaves it as it was, and a change here re-verifies only it.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
#![allow(unused_imports)]
pub mod critic;
"""
    root += known['second_pass'] + '\n\n' + uses
    write(new + '/lib.rs', root)
    write('crates/shellcritic/Cargo.toml', manifest('shellcritic', 'shell = { path = "../shell" }\n'))


if __name__ == '__main__':
    if sys.argv[1:] == ['critic']:
        critic()
        git('add', 'crates')
        register('shellcritic', 'quictls shell textgate os', 'quictls shell shellcritic textgate os')
        repath()
    elif sys.argv[1:] == ['model']:
        model()
        register('shellmodel', 'quictls shell ', 'quictls shellmodel shell ')
        sub('scripts/ct-lib.sh', ',shell,', ',shell,shellmodel,')
        sub('tools/x86_inventory.py', "'shell', ", "'shell', 'shellmodel', ")
        sub('tools/deps-allow.txt', 'quic quictls shell tls', 'quic quictls shellmodel tls')
        sub('tools/deps-allow.txt', 'quictls tls vstd@0.0.0-2026-10-04-0306\nshell dev', 'quictls shellmodel tls vstd@0.0.0-2026-10-04-0306\nshell dev')
        repath()
    else:
        sys.exit(__doc__)
