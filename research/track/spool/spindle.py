"""Literal X/Y byte transport and physical keep/drop lanes in Rule 30."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary

STOCK = {"keep": 0x563801, "drop": 0x563BC0, "vacant": 0x14D353}
MARK = {0: 128, 1: 64, None: 16}
RECORD = {0: 512, 1: 256, None: 0}
MASK = (1 << 28)-1


def advance(word, count):
    for _ in range(count):
        word ^= (word >> 1) | (word >> 2)
    return word


def depth(n):
    if n <= 0:
        raise ValueError("supply a nonempty word")
    return (n & -n).bit_length()


def mode(i, k):
    if i % (1 << k):
        return "vacant"
    return "drop" if (i >> k) & 1 else "keep"


@cache
def compile_stock(commands):
    """In descending coordinates, index zero is the nearest stocked site."""
    result = []
    for command in reversed(commands):
        state = STOCK[command]
        block = [(state >> r) & 1 for r in reversed(range(24))]
        for target in result:
            b = target ^ (advance(2*state, 14) & 1)
            block.append(b)
            state = (2*state+b) & MASK
        result = block
    return "".join(map(str, reversed(result)))


def steady(count):
    """A finite prefix of the infinite, self-restoring transport environment."""
    state = STOCK["keep"]
    block = f"{state:024b}"
    for _ in range(max(0, count-24)):
        b = (state >> 23 & 1) ^ (advance(2*state, 14) & 1)
        state = (2*state+b) & MASK
        block += str(b)
    return block[:count][::-1]


def letters(word):
    return "".join(f"{MARK[int(a)]:08b}" for a in word)


def records(word):
    return "".join(f"{RECORD[int(a)]:012b}" for a in word)


def layout(word, n=None):
    if not binary(word):
        raise ValueError("supply a nonempty binary word")
    n = depth(len(word)) if n is None else n
    if n < 1 or n > depth(len(word)):
        raise ValueError("requested turns cross the high-phase boundary")
    raw = []
    for i, a in enumerate(word+"0"):
        codes = tuple(mode(i, k) for k in range(n))
        raw.append(compile_stock(codes)+f"{MARK[int(a)]:08b}"[::-1])
    return Row("".join(raw), 0)


def origin(n, i):
    return (24*n+8)*i+24*n


def windows(n, count):
    for k in range(n+1):
        for i in range(count+1):
            yield 14*k, origin(n, i)-10*k, 8
        if k < n:
            for i in range(count+1):
                yield 14*k+7, origin(n, i)-10*k-7, 12


def intervention(n, i, k, y):
    if not 0 <= k < n or i < 0 or i % (1 << k):
        raise ValueError("the edited lane must still be live")
    return (14*k+(7 if y else 1), origin(n, i)-10*k+(1 if y else 5))


def decode(data):
    """Drop empty slots based only on the physical two-bit tags."""
    width = len(data[0])
    p = 6 if width == 8 else 8
    raw = [row[::-1] for row in data[:-1] if "1" in row[p:p+2]]
    phase = 0 if data[-1][p+1] == "1" else 4
    return phase, "".join(raw)


def replay(word, backend="auto", *, edit=None):
    """edit=(ordinal, turn, is_Y). The default orbit is unmodified."""
    if not EXE.is_file() and backend != "python":
        raise RuntimeError("build orbit_fast for full replay")
    n = depth(len(word))
    if edit is not None and edit[0] >= len(word):
        raise ValueError("the pilot is not an input letter")
    trial = None if edit is None else intervention(n, *edit)
    engine, rows = sample(layout(word), windows(n, len(word)), backend, flip=trial)
    return engine, [rows[i:i+len(word)+1] for i in range(0, len(rows), len(word)+1)]


def transport(a, count, backend="auto", *, edit=None):
    """All reported blocks agree with the infinite construction by locality."""
    if a not in (0, 1) or count < 1:
        raise ValueError("a literal bit and a positive cycle count are required")
    y = Row(steady(24*count)+f"{MARK[a]:08b}"[::-1], -24*count)
    points = [(t, j-24*count, w) for t, j, w in windows(count, 0)]
    trial = None
    if edit is not None:
        k, is_y = edit
        t, i = intervention(count, 0, k, is_y)
        trial = (t, i-24*count)
    engine, rows = sample(y, points, backend, flip=trial)
    return engine, [row[::-1] for row in rows]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="nonempty binary input")
    parser.add_argument("--edit", nargs=3, metavar=("ORDINAL", "TURN", "X_OR_Y"))
    parser.add_argument("--transport", type=int, help="repeat the first symbol this many turns")
    args = parser.parse_args()
    edit = None
    if args.edit:
        i, k, half = args.edit
        if half.upper() not in ("X", "Y"):
            parser.error("edit stage must be X or Y")
        edit = int(i), int(k), half.upper() == "Y"
    if args.transport:
        if edit and edit[0]:
            parser.error("the transport has one lane, at ordinal 0")
        engine, packets = transport(int(args.word[0]), args.transport,
                                    edit=edit[1:] if edit else None)
        print(engine, "cycles", args.transport)
        for stage, packet in enumerate(packets):
            print(7*stage, packet)
    else:
        engine, readings = replay(args.word, edit=edit)
        print(engine, "width", len(layout(args.word).data))
        for stage, slots in enumerate(readings):
            phase, raw = decode(slots)
            print(7*stage, "Y" if stage % 2 else "X", "phase", phase, raw)
