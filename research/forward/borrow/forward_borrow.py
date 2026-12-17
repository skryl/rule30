"""Two binary words and a physical zero flag on one Rule 30 orbit.

CLI words are ordinary binary strings with the high bit on the left.
Pairs and ray tapes in the code start with their low bit. The replay
uses the inverse scan to reach a proved sampling date. Each tick of
the displayed sweep thereafter is literal forward Rule 30.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.ring_scan.ring_scan import bits, pack, passes, push, text

TEMPLATE = "1010011001011101101011a0100111011101b000111111011000000010100010100110000101"
BLANK = (0, 1)
TRIGGER = (1, 0)
ENABLE = (0, 0)


def header(h):
    return (*h, 1, 0)


def packet(d):
    """The two physical cells initially contain complements."""
    a, b = d
    return tuple(map(int, TEMPLATE.replace("a", str(1 - a)).replace("b", str(1 - b))))


def prepare(x):
    """Four forward steps with prescribed incoming boundary states."""
    for q in (2, 1, 2, 1):
        x = push(x) ^ 1 ^ (2 if q == 2 and x & 1 == 0 else 0)
    return x


def seed(h, p, size):
    if size < 0:
        raise ValueError("Prefix length must be nonnegative.")
    body = 0
    for j in reversed(range((max(0, size - 4) + 75) // 76)):
        d = p[j] if j < len(p) else BLANK
        body = pack(packet(d)) | (prepare(body) << 76)
    return bits(pack(header(h)) | (body << 4), size)


def port(i):
    return 26 + 76*i


def read(x, i):
    a = port(i)
    return x[a], x[a + 14]


def write(x, i, e):
    y = list(x)
    a = port(i)
    y[a], y[a + 14] = e
    return tuple(y)


def width(n):
    return 259 + 100*n


def stamp(n, i):
    if not 0 <= i <= n:
        raise ValueError("The packet must be present on this sweep.")
    return (1 << width(n)) - (4*i + 6)


def dates(n, i):
    """Raw cells, first write, both writes, next raw cells, next first write."""
    j = n + 3*i
    return (stamp(j, i) + 6, stamp(j + 1, i) + 4, stamp(j + 2, i) + 3,
            stamp(j + 3, i) + 2, stamp(j + 4, i))


@dataclass(frozen=True)
class Visit:
    index: int
    selector: int
    raw: tuple
    first: tuple
    loaded: tuple
    middle: tuple
    result: tuple
    sent: int


def sweep(h, p, n):
    """Read one contiguous sweep, returning its records in logical order."""
    if n < 0:
        raise ValueError("Sweep index must be nonnegative.")
    size = width(n)
    start = seed(h, p, size)
    x = pack(passes(start, 4*n + 6))
    mask = (1 << size) - 1
    rows = []
    # Four ticks separate consecutive results in reverse order. We keep
    # seven rows to read the other stages, including the raw cells.
    visits = [None] * (n + 1)
    for d in range(4*n + 7):
        rows.append(bits(x, size))
        if d >= 6 and (d - 6) % 4 == 0:
            i = n - (d - 6) // 4
            y, _, m, z, u, _, raw = rows[-7:]
            j = port(i)
            s = y[j - 1]
            assert s == z[j + 1] == u[j + 2]
            t = y[j + 53]
            assert t == y[j + 42] == y[port(i + 1) + 2]
            visits[i] = Visit(i, s, read(raw, i), read(u, i), read(z, i),
                              read(m, i), read(y, i), t)
            rows = rows[-3:]
        x = push(x) & mask
    assert rows[-1] == start
    return tuple(visits)


def diagnostic(h, p, i, phase, replacement, last):
    """Change just one pair in a separate comparison at phase 3 or 4.

    The returned tuple gives every result from i through last. No
    further edits are made. The phase counts inverse scans within
    a packet, not physical ticks.
    """
    if phase not in (3, 4) or not 0 <= i <= last:
        raise ValueError("Use phase 3 or 4 and 0 <= index <= last.")
    x = seed(h, p, width(last))
    y = write(passes(x, 4*i + phase), i, replacement)
    z = passes(y, 6 - phase)
    results = []
    for k in range(i, last + 1):
        if k > i:
            z = passes(z, 4)
        results.append(read(z, k))
    return tuple(results)


def binary(word):
    if not word or set(word) - {"0", "1"}:
        raise ValueError("Use a nonempty binary word, such as 0100.")
    return tuple(map(int, reversed(word)))


def program(a, b):
    return tuple((d, 1) for d in a) + (TRIGGER,) + tuple((d, 1) for d in b)


def execute(a, b):
    """Replay all stages for low-first input bits and report both results."""
    if not b:
        raise ValueError("The target register needs at least one bit.")
    p = program(a, b)
    records = sweep(ENABLE, p, len(p) - 1)
    assert tuple(v.loaded for v in records) == p
    low = tuple(v.result[0] for v in records)
    flag = records[len(a)].result[1]
    return low[:len(a)], flag, low[len(a) + 1:], records


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", help="first binary word, for example 0100")
    parser.add_argument("b", help="second binary word, for example 0110")
    parser.add_argument("--trace", action="store_true", help="display the physical pairs")
    parser.add_argument("--flip", action="store_true",
                        help="also flip the intermediate trigger high bit in a diagnostic")
    args = parser.parse_args()
    try:
        a, b = binary(args.a), binary(args.b)
    except ValueError as e:
        parser.error(str(e))
    left, zero, right, records = execute(a, b)
    if args.trace:
        print("Pairs are printed low bit first.")
        print("word   i    s   raw  first  loaded  middle  result  sent")
        for v in records:
            name = "A" if v.index < len(a) else "flag" if v.index == len(a) else "B"
            print(f"{name:4} {v.index:3}    {v.selector}    {text(v.raw)}     "
                  f"{text(v.first)}      {text(v.loaded)}      {text(v.middle)}"
                  f"      {text(v.result)}     {v.sent}")
    print(f"A {args.a} -> {text(reversed(left))}   zero {zero}   "
          f"B {args.b} -> {text(reversed(right))}")
    if args.flip:
        p = program(a, b)
        alt = diagnostic(ENABLE, p, len(a), 4, (1, 0), len(p) - 1)
        altered = text(d[0] for d in reversed(alt[1:]))
        print(f"Diagnostic only, trigger high bit flipped    B -> {altered}")


if __name__ == "__main__":
    main()
