"""Read the updated pair at every old location in a single Rule 30 sweep.

One record has two literal data cells. Exactly one toggles. On the next
sweep the value just written controls the choice of cell in the next
record. Run earlier sweeps first with --all.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.ring_scan.ring_scan import bits, pack, push, scan, text

TEMPLATE = "0101100a010011100000100100011b10010000100000010011"
DEFAULT = (0, 1)
PORTS = (7, 29)


def pair(word):
    if len(word) != 2 or set(word) - {"0", "1"}:
        raise ValueError("Give each record as two bits, for example 10.")
    return tuple(map(int, word))


def header(h):
    a, b = h
    return (1, a, 0, 1, b, 1, 0, 1, 1)


def record(d):
    a, b = d
    return tuple(map(int, TEMPLATE.replace("a", str(a)).replace("b", str(b))))


def base(i):
    return 9 + 50*i


def phase(n):
    return 2*(n + 1)


def width(n):
    return base(n + 3)


def stamp(n):
    return (1 << width(n)) - phase(n)


def seed(h, script, size):
    """Construct the closed prefix without calculating any decisions."""
    if size < 0:
        raise ValueError("Prefix length must be nonnegative.")
    tail, length = 0, 0
    for i in reversed(range(max(0, size - 9 + 49) // 50)):
        d = script[i] if i < len(script) else DEFAULT
        tail = pack(record(d)) | ((push(push(tail)) & ((1 << length) - 1)) << 50)
        length += 50
    return bits(pack(header(h)) | (tail << 9), size)


def read(x, i):
    return tuple(x[base(i) + j] for j in PORTS)


def edit(x, i, d):
    y = list(x)
    for j, b in zip(PORTS, d):
        y[base(i) + j] = b
    return tuple(y)


def update(s, d):
    return d[0] ^ (1 - s), d[1] ^ s


def advance(x):
    """Two inverse scans recover the next physical sweep start on its prefix."""
    y, _ = scan(x)
    z, _ = scan(y)
    return z


def start(h, script, n):
    if n < 0:
        raise ValueError("Sweep number must be nonnegative.")
    x = seed(h, script, width(n))
    for _ in range(n + 1):
        x = advance(x)
    return x


@dataclass(frozen=True)
class Record:
    index: int
    offset: int
    selector: int
    old: tuple
    written: tuple
    received: int


def sweep(h, script, n):
    """After the start, every step here is one ordinary forward tick."""
    y = start(h, script, n)
    x = pack(y)
    mask = (1 << len(y)) - 1
    last = None
    for i in range(n, -1, -1):
        assert y[base(i) + 49] == 0
        s = y[base(i)]
        assert y[base(i) - 1] == s
        written = read(y, i)
        if last is not None:
            assert written[s] == last
        x = push(x) & mask
        old = read(bits(x, base(i + 1)), i)
        assert old == (script[i] if i < len(script) else DEFAULT)
        assert written == update(s, old)
        x = push(x) & mask
        y = bits(x, base(i + 1))
        assert y[base(i):base(i + 1)] == record(old)
        if i == 0:
            assert s == 1 - h[0]*h[1]
        last = s
        yield Record(i, 2*(n - i), s, old, written, written[s])
        if i:
            assert y[base(i) - 1] == 0
    assert x == pack(seed(h, script, width(n)))


def probe(h, script, i, e, n):
    """Diagnostic on the exact row at i. Each result is a later sweep's first write."""
    if not 0 <= i <= n:
        raise ValueError("The edited record must be in this sweep.")
    x = seed(h, script, width(n))
    for _ in range(i + 1):
        x = advance(x)
    choice = x[base(i)]
    x = edit(x, i, e)
    previous = e[choice]
    for k in range(i + 1, n + 1):
        old = read(x, k)
        x = advance(x)
        s = x[base(k)]
        written = read(x, k)
        assert x[base(k) - 1] == s == previous
        assert written == update(s, old)
        previous = written[s]
        yield Record(k, 0, s, old, written, previous)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--header", type=pair, default=(0, 0), help="Two initial NAND inputs")
    parser.add_argument("records", type=pair, nargs="*", help="Pairs in increasing ray order")
    parser.add_argument("--sweep", type=int, default=4)
    parser.add_argument("--all", action="store_true", help="Start with sweep 0")
    args = parser.parse_args()
    if args.sweep < 0:
        parser.error("The sweep number must be nonnegative.")
    for n in range(0 if args.all else args.sweep, args.sweep + 1):
        print(f"Sweep {n} at tick 2^{width(n)} - {phase(n)}")
        print("offset  record  choice  old  written  next choice")
        for r in sweep(args.header, args.records, n):
            print(f"{r.offset:6d}{r.index:8d}{r.selector:8d}   {text(r.old)}"
                  f"       {text(r.written)}{r.received:13d}")


if __name__ == "__main__":
    main()
