#!/usr/bin/env python3
"""shell_split.py critic: the split of crates/shell (docs/design/gatespeed.md), as moves that can be replayed on a branch that has
not merged it. Run at the repository root of a tree that still has crates/shell whole. It moves files with `git mv`, moves single
items by name, and writes the new crates' roots from shell's own `mod` declarations, so modules a branch added go along.

critic: `critic` and `second_pass` become crates/shellcritic, which nothing depends on."""
import importlib.util
import os
import re
import subprocess
import sys

spec = importlib.util.spec_from_file_location('affected', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'incr', 'affected.py'))
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)

SHELL = 'crates/shell/src'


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
    write(SHELL + '/critic/ended.rs', s.replace('\nverus! {\n', '\nuse crate::gone_first::%s;\n\nverus! {\n' % moved, 1))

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
    else:
        sys.exit(__doc__)
