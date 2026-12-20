"""Rule 30 replay through the variable-length high pass of the eight-rule family."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.track.spool.spindle import MARK, STOCK, decode, depth, mode


def high(c, live, keep):
    """A header (None) or a program bit. No data bit enters the stock."""
    if not live:
        sender, gate, restore = 0x534, 0x536, 0xAC
    else:
        sender = 0x28FF if c == 1 else 0xE38
        if keep:
            gate = 0x18A if c == 1 else 0xD98
            restore = {None: 0xA3F, 0: 0x38E, 1: 0x4AC}[c]
        else:
            gate = {None: 0x93C, 0: 0x912, 1: 0xDF}[c]
            restore = 0x4AC if c == 1 else 0x1B1
    return (14, 7, sender), (13, 10, gate), (12, 7, restore)


def parts(payload, n, i):
    for k in range(n):
        yield 24, 14, STOCK[mode(i, k)]
    live, keep = not i % (1 << n), bool((i >> n) & 1)
    for c in [None, *map(int, payload)]:
        yield from high(c, live, keep)


@cache
def compile_parts(program):
    """Compute the western preimage by packed temporal columns.

    At a given site the OR of the two eastern columns gives all the
    flips of this site's trace. Suffix XOR from the prescribed last bit
    recovers the complete trace. At each stage boundary the first two
    western traces can be extended using the stock alone since the
    adjacent input sites are fixed zeros.
    """
    elapsed = a = b = 0
    out = []
    for width, ticks, state in program:
        mask = (1 << elapsed)-1
        for pos in reversed(range(width)):
            column = (a | b) | (((state >> pos) & 1) << elapsed)
            step = 1
            while step <= elapsed:
                column ^= column >> step
                step *= 2
            out.append(str(column & 1))
            a, b = column & mask, a
        for bit in range(elapsed, elapsed+ticks):
            a |= (state & 1) << bit
            b |= ((state >> 1) & 1) << bit
            state ^= (state >> 1) | (state >> 2)
        elapsed += ticks
    return "".join(reversed(out))


def span(payload, n):
    return 24*n+39*(len(payload)+1)


def origin(payload, n, i):
    size = span(payload, n)
    return size+(size+8)*i


def layout(word, payload):
    if not binary(word) or set(payload)-{"0", "1"}:
        raise ValueError("supply a nonempty binary word and a binary program")
    n = depth(len(word))
    raw = []
    for i, a in enumerate(word+"0"*((1 << (n-1))+1)):
        strip = compile_parts(tuple(parts(payload, n, i)))
        raw.append(strip+f"{MARK[int(a)]:08b}"[::-1])
    return Row("".join(raw), 0)


def windows(payload, n, count):
    """Ordinary coordinates. The final Z header needs the second pilot."""
    for k in range(n+1):
        for i in range(count+1):
            yield 14*k, origin(payload, n, i)-10*k, 8
        if k < n:
            for i in range(count+1):
                yield 14*k+7, origin(payload, n, i)-10*k-7, 12
    for r in range(len(payload)+1):
        t, d = 14*n+24*r, 10*n+15*r
        for i in range(count+1):
            yield t+7, origin(payload, n, i)-d-7, 12
        for i in range(count):
            yield t+17, origin(payload, n, i)-d-10, 8
        yield t+17, origin(payload, n, count+(1 << (n-1)))-d-10, 8


def intervention(payload, n, count, i):
    if not 0 <= i < count or i % (1 << n):
        raise ValueError("edit a surviving data lane")
    return 14*n+1, origin(payload, n, i)-10*n+5


def replay(word, payload, backend="auto", *, edit=None):
    """A single run. Optionally toggle one generated control cell."""
    if not EXE.is_file() and backend != "python":
        raise RuntimeError("build orbit_fast for full replay")
    row = layout(word, payload)
    count, n = len(word), depth(len(word))
    trial = None if edit is None else intervention(payload, n, count, edit)
    engine, raw = sample(row, windows(payload, n, count), backend, flip=trial)
    return engine, [raw[i:i+count+1] for i in range(0, len(raw), count+1)]


def epochs(n, rows):
    """Arrange sampled words by lane and part. All validity checks use raw sites."""
    for stage in rows[:2*n+1]:
        yield decode(stage)
    x = rows[2*n]
    ys, zs = rows[2*n+1::2], rows[2*n+2::2]
    y, z = [], []
    for i, slot in enumerate(x[:-1]):
        for stage in ys:
            a = stage[i]
            if a[8] != a[9]:
                y.append(a[4:12][::-1])
        if slot[6] != slot[7]:
            y.append(ys[0][i][:4][::-1])
        for stage in zs:
            a = stage[i]
            if a[6] != a[7]:
                z.append(a[::-1])
    yield 0 if ys[0][-1][9] == "1" else 4, "".join(y)
    yield 0 if zs[0][-1][7] == "1" else 4, "".join(z)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="nonempty binary input")
    parser.add_argument("payload", help="binary payload in rule 5")
    parser.add_argument("--edit", type=int, help="toggle one high-phase generated mark")
    args = parser.parse_args()
    engine, rows = replay(args.word, args.payload, edit=args.edit)
    print(engine, "width", len(layout(args.word, args.payload).data))
    for stage, (phase, tape) in enumerate(epochs(depth(len(args.word)), rows)):
        print(stage, "Y" if stage % 2 else "X", "phase", phase, tape)
