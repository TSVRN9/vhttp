"""ct_anon.py TEXT UNIT..: keys crypto's imports of anonymous constants by content (scripts/ct-binary.sh, its `I` lines).

Reads import names on stdin, one per line, and prints one line each, in order. A name that is not anonymous is printed as it
is. `anon.<hash>.<n>.llvm.<number>` is resolved to its one definition among the UNITs (crypto's .rcgu.o files) and printed as
`anon.<hash>.<n> <section> size=<bytes> sha256=<digest>`: only `.llvm.<number>` (the hash LLVM takes of the defining unit's
whole bitcode, panic line numbers included) is left out. The digest is over the text written to TEXT: the symbol's type,
binding and visibility, its section's name, type, flags, entry size and alignment, its size, its bytes, and its relocations
(offset, type, addend, target). A target that is data in the units is followed and written the same way, so a byte of a string
the constant points to counts; a function or a symbol of another crate is written by its name.
Fails on a name it cannot read, a constant with no definition or two, and an object it does not understand.
Reads ELF itself, so the lines do not depend on the binutils version. docs/rca/2026-12-22-llvm-suffix-digests.md."""
import hashlib, re, struct, sys

ANON = re.compile(r'(anon\.[0-9a-f]{32}\.[0-9]+)(\.llvm\.[0-9]+)?')
SUFFIX = re.compile(r'\.llvm\.[0-9]+$')
PROGBITS, RELA, NOBITS, REL = 1, 4, 8, 9
MERGE, STRINGS, EXEC = 0x10, 0x20, 0x4
# x86-64 relocation types by the bytes they patch (64, PC32, PLT32, GOTPCREL, 32, 32S, PC64, GOTPCRELX, REX_GOTPCRELX)
WIDTH = {1: 8, 2: 4, 4: 4, 9: 4, 10: 4, 11: 4, 24: 8, 41: 4, 42: 4}


def die(m):
    print('ct_anon: ' + m, file=sys.stderr)
    sys.exit(1)


def cstr(b, o):
    return b[o:b.index(b'\0', o)].decode()


class Unit:
    def __init__(self, path):
        self.path, self.d = path, open(path, 'rb').read()
        d = self.d
        # ELF64, little-endian, relocatable, x86-64
        if d[:6] != b'\x7fELF\x02\x01' or struct.unpack_from('<HH', d, 16) != (1, 62):
            die('%s is not an x86-64 ELF object' % path)
        off, = struct.unpack_from('<Q', d, 40)
        ent, num, stri = struct.unpack_from('<HHH', d, 58)
        if ent != 64 or not num or stri >= num:
            die('%s: section headers it cannot read' % path)
        # name, type, flags, addr, offset, size, link, info, align, entsize
        self.sh = [struct.unpack_from('<IIQQQQIIQQ', d, off + 64 * i) for i in range(num)]
        names = self.data(stri)
        self.names = [cstr(names, s[0]) for s in self.sh]
        tabs = [i for i, s in enumerate(self.sh) if s[1] == 2]
        if len(tabs) != 1:
            die('%s: %d symbol tables' % (path, len(tabs)))
        self.symtab, st = tabs[0], self.data(self.sh[tabs[0]][6])
        # name, info, other, section, value, size
        self.syms = [(cstr(st, s[0]),) + s[1:] for s in struct.iter_unpack('<IBBHQQ', self.data(self.symtab))]
        self.rel = {}
        for i, s in enumerate(self.sh):
            if s[1] == REL or (s[1] == RELA and s[6] != self.symtab):
                die('%s: relocation section %s it cannot read' % (path, self.names[i]))
            if s[1] == RELA:
                self.rel.setdefault(s[7], []).extend(struct.iter_unpack('<QQq', self.data(i)))

    def data(self, i):
        o, n = self.sh[i][4], self.sh[i][5]
        if o + n > len(self.d):
            die('%s: section %d runs past the file' % (self.path, i))
        return self.d[o:o + n]


def plain(name):
    return SUFFIX.sub('', name)


class Units:
    def __init__(self, units):
        self.defs = {}
        for u in units:
            for s in u.syms:
                if s[1] >> 4 and s[3]:  # not local, defined
                    self.defs.setdefault(s[0], []).append((u, s))

    def find(self, name):
        ds = self.defs.get(name, [])
        if len(ds) != 1:
            die('%s has %s in crypto\'s units: its content cannot be read' % (name, '%d definitions' % len(ds) if ds else 'no definition'))
        return ds[0]

    def const(self, u, sym, stack):
        """The lines that say what the data symbol SYM of unit U is."""
        name, info, other, sec, value, size = sym
        if not 0 < sec < len(u.sh):
            die('%s is in no section of %s' % (name, u.path))
        if not size:
            die('%s has size 0' % name)
        return ['symbol type=%d bind=%d other=%d' % (info & 15, info >> 4, other)] + self.span(u, sec, value, size, plain(name), stack)

    def span(self, u, sec, start, size, label, stack):
        """SIZE bytes at START of section SEC of unit U, with the relocations in them."""
        s, key = u.sh[sec], (u.path, sec, start, size)
        if s[1] != PROGBITS or start + size > s[5]:
            die('%s: %s is not %d stored bytes of section %s' % (u.path, label, size, u.names[sec]))
        if key in stack:
            die('%s: %s points back to itself' % (u.path, label))
        out = ['section %s type=%d flags=%#x entsize=%d align=%d' % (self.secname(u, sec), s[1], s[2], s[9], s[8]),
               'size %d' % size, 'bytes %s' % u.data(sec)[start:start + size].hex()]
        for off, inf, add in sorted(u.rel.get(sec, [])):
            w = WIDTH.get(inf & 0xffffffff)
            if w is None:
                die('%s: relocation type %d in %s' % (u.path, inf & 0xffffffff, u.names[sec]))
            if off + w <= start or off >= start + size:
                continue
            if off < start or off + w > start + size:
                die('%s: a relocation crosses the edge of %s' % (u.path, label))
            out.append('reloc +%d type=%d addend=%d' % (off - start, inf & 0xffffffff, add))
            out += ['  ' + l for l in self.target(u, u.syms[inf >> 32], add, stack | {key})]
        return out

    def secname(self, u, sec):
        """A constant's own section carries its symbol's name; an anonymous one is written without it."""
        return re.sub(r'\.(\.L)?anon\.[0-9a-f]{32}\.[0-9]+$', '.anon', plain(u.names[sec]))

    def target(self, u, sym, add, stack):
        name, info, _, sec, _, _ = sym
        if not sec:  # defined elsewhere: another unit of crypto, or another crate
            if not (ANON.fullmatch(name) or SUFFIX.search(name) or name in self.defs):
                return ['extern %s' % name]
            u, sym = self.find(name)
            name, info, _, sec, _, _ = sym
        if not 0 < sec < len(u.sh):
            die('%s: relocation against %s, which is in no section' % (u.path, name))
        if u.sh[sec][2] & EXEC:  # code: its own digest line covers it
            return ['code %s' % plain(name or u.names[sec])]
        if info & 15 != 3:
            return ([] if 'anon.' in name else ['data %s' % plain(name)]) + self.const(u, sym, stack)
        # a section symbol: the addend picks the string of a string section; else the whole section
        _, _, flags, _, _, n, _, _, _, ent = u.sh[sec]
        if flags & MERGE and flags & STRINGS:
            if ent != 1 or not 0 <= add < n:
                die('%s: a string reference into %s it cannot read' % (u.path, u.names[sec]))
            return self.span(u, sec, add, u.data(sec).index(b'\0', add) + 1 - add, 'a string', stack)
        return self.span(u, sec, 0, n, u.names[sec], stack)


def main(argv):
    if len(argv) < 3:
        die('usage: ct_anon.py TEXT UNIT.. < imports')
    units, seen = Units([Unit(p) for p in argv[2:]]), {}
    with open(argv[1], 'w') as text:
        for name in sys.stdin.read().splitlines():
            m = ANON.fullmatch(name)
            if not m:
                if 'anon.' in name:
                    die('%s looks anonymous but is not anon.<hash>.<n>.llvm.<number>' % name)
                print(name)
                continue
            label = m.group(1)
            if seen.setdefault(label, name) != name:
                die('%s and %s differ only in their suffix' % (seen[label], name))
            u, sym = units.find(name)
            t = '\n'.join(units.const(u, sym, frozenset())) + '\n'
            text.write('%s\n%s' % (label, t))
            print('%s %s size=%d sha256=%s' % (label, units.secname(u, sym[3]), sym[5], hashlib.sha256(t.encode()).hexdigest()))


if __name__ == '__main__':
    try:
        main(sys.argv)
    except (OSError, ValueError, IndexError, struct.error) as e:
        die('%s: %s' % (type(e).__name__, e))
