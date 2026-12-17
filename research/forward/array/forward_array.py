"""Replay the expanding Rule 30 array using local representatives.

One NOR/OR selector rides with each new pair. The representative for
one record is the actual 110-ray input window. Sparse visits restore
all earlier windows together. The local checks below avoid constructing
the astronomical gaps between those windows.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.dual import dual
from research.general.ring_scan.ring_scan import bits, direct, pack, passes

ROTATE = 0x9C
WINDOW = 110


def cell(word, index, v):
    if v not in (0, 1) or not 0 <= index < len(word):
        raise ValueError("Use one bit and an existing cell.")
    return word[:index] + (int(v),) + word[index+1:]


def command(s):
    return int(s != 3)


def decide(s, c):
    if c not in (0, 1) or s not in range(4):
        raise ValueError("Use two data bits and a selector.")
    return int(s != 0) if c else int(s == 0)


def compile_bits(s, targets):
    """Commands that write a prescribed finite string on the high rays."""
    result = []
    for v in targets:
        if v not in (0, 1):
            raise ValueError("Use a list of bits.")
        result.append(int(v == (s != 0)))
        s = dual.pair(v, v ^ (s >> 1))
    return result


def origin(s, width):
    if s not in range(4) or width < 0:
        raise ValueError("Invalid pair or width.")
    return (bits(dual.LABEL[s], min(width, 40)) +
            bits(dual.stream([], max(0, width-40), ROTATE), max(0, width-40)))


def gate_seed(s, script, width):
    """Literal prefix of Gate.initialRow, including its sparse layout.

    A finite prefix is closed under the forward and inverse ray maps.
    The first command after command zero lies beyond 2**110 rays.
    """
    x = origin(s, width)
    k = 0
    for c in script:
        base = dual.address(k)
        if base+14 >= width:
            break
        y = cell(passes(x, 6*k), base+14, c)
        x = bits(direct(pack(y), width, 6*k), width)
        if base+WINDOW >= width.bit_length():
            break
        k += 1 << (base+WINDOW)
    return x


@dataclass(frozen=True)
class Record:
    index: int
    pair: int
    selector: int
    high: int
    adjacent: int
    output: int
    computed: int


def record(k, x, y, z, i):
    return Record(k, dual.ports(x, i), x[i+14], y[i+32], y[i+34],
                  dual.ports(z, i+70), z[i+84])


def gates(s, script=(), extra=6):
    """One representative per sparse record, including automatic commands.

    In the ordinary orbit the compiler installs any explicit commands
    before tick zero. Each local input word is reconstructed from the
    previous physical output and the command list by Gate.launched.
    """
    if extra < 0:
        raise ValueError("Use a nonnegative extension.")
    n = len(script)+extra
    x = origin(s, WINDOW+dual.address(n))
    for k in range(n):
        assert pack(x[:40]) == dual.LABEL[s]
        assert x[14] == command(s)
        if k < len(script):
            x = cell(x, 14, script[k])
        first = passes(x, 1)
        y = passes(first, 1)
        z = passes(y, 4)
        result = record(k, x, y, z, 0)
        assert result.pair == s
        assert first[14] == result.high == decide(s, result.selector)
        assert direct(pack(first[:15]), 15, 1) >> 14 == result.selector
        assert result.adjacent == result.high ^ (s >> 1)
        assert result.output == dual.pair(result.high, result.adjacent)
        assert result.computed == command(result.output)
        assert pack(z[70:110]) == dual.LABEL[result.output]
        assert direct(pack(y[:35]), 35, 1) >> 32 & 1 == 1-(s >> 1)
        s, x = result.output, z[70:]
        yield result


def bank_seed(panels, width):
    """Exact prefix for a bank of adjacent panels and a final allocator.

    Each panel is (input pair, opcode). Pairs are packed a + 2*b.
    """
    if not panels or width < 0:
        raise ValueError("Use at least one panel and a nonnegative width.")
    prefix = []
    for s, f in panels[:-1]:
        prefix.extend(dual.seed([f], s, WINDOW))
    s, f = panels[-1]
    prefix.extend(dual.seed([f], s, max(0, width-len(prefix)), default=ROTATE))
    return tuple(prefix[:width])


def bank(panels, extra=6):
    """Check initial panels together and each fresh short representative."""
    if extra < 0:
        raise ValueError("Use a nonnegative extension.")
    x = bank_seed(panels, WINDOW*len(panels)+dual.address(extra))
    i = WINDOW*(len(panels)-1)
    for n in range(extra+1):
        y = passes(x, 2)
        z = passes(y, 4)
        if n == 0:
            active = enumerate(panels)
        else:
            active = [(len(panels)-1+n, (result.output, ROTATE))]
        for k, (s, f) in active:
            j = k*WINDOW if n == 0 else i+dual.address(n)
            result = record(k, x, y, z, j)
            assert result.pair == s
            assert result.high == (s & 1) ^ (s >> 1)
            assert result.adjacent == (s & 1)
            assert result.output == dual.action(f, s)
            assert pack(z[j+70:j+110]) == dual.LABEL[result.output]
            yield result
        x = z


def targets(panels, high):
    """Diagnostic high-port assignment, followed by two ordinary ticks."""
    if len(panels) != len(high):
        raise ValueError("Supply one high bit per panel.")
    width = WINDOW*len(panels)
    y = passes(bank_seed(panels, width), 2)
    for k, v in enumerate(high):
        y = cell(y, WINDOW*k+32, v)
    return tuple(bits(direct(pack(y), width, t), width) for t in range(3))


def clear_probe(width):
    """Compare one ordinary 10 transfer to clearing its computed high bit."""
    if width < WINDOW:
        raise ValueError("Use at least 110 rays.")
    x = origin(1, width)
    y = passes(x, 2)
    assert y[32] == 1
    changed = cell(y, 32, 0)
    return passes(y, 4), passes(changed, 4)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--start", default="10", help="Data pair in ray order.")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--commands", default="", help="0 selects NOR, 1 selects OR.")
    group.add_argument("--write", help="Compile the target bit string.")
    parser.add_argument("--more", default=6, type=int, help="Automatic records to show.")
    args = parser.parse_args()
    s = dual.digits(args.start)
    if args.more < 0 or any(b not in "01" for b in (args.write or args.commands)):
        parser.error("Use a bit string and a nonnegative extension.")
    ops = (compile_bits(s, map(int, args.write)) if args.write is not None
           else list(map(int, args.commands)))
    print("Installed selectors", "".join(map(str, ops)) or "(none)")
    print("Local records, in order of first allocation")
    print("Record  Pair  Gate      High  Output  Next NAND")
    for r in gates(s, ops, args.more):
        gate = "OR" if r.selector else "NOR"
        source = "input" if r.index < len(ops) else "computed"
        print(f"{r.index:6d}   {dual.shown(r.pair)}   {gate:3s}        {r.high}      "
              f"{dual.shown(r.output)}       {r.computed}       {source} selector")


if __name__ == "__main__":
    main()
