"""A one-bit program reader at a moving Rule 30 diagonal boundary.

Digits are 2*a+b. The arrays used here are finite prefixes of one-sided
infinite diagonals. No cyclic wraparound is used in their evolution.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward.overview.forward_gate import PACKETS

PERIOD = 12
BLOCK = 228
PASSES = 84
MASK = (1 << 456) - 1
RAW = tuple(int(bits[::-1], 2) for bits in PACKETS)


def hstep(row):
    """One Rule 30 tick, in coordinates moving right by one each tick."""
    return row ^ ((row >> 1) | (row >> 2))


def evolve(row, ticks):
    for _ in range(ticks):
        row = hstep(row)
    return row


def pair(row, right):
    return 2 * ((row >> (right-1)) & 1) + ((row >> right) & 1)


def make_word(code):
    phases = [evolve(RAW[code] | 1 << 456, t) for t in range(PERIOD)]
    return bytes(pair(phases[i % PERIOD], 456-2*i) for i in range(BLOCK))


WORDS = tuple(make_word(c) for c in range(4))
TABLE = ((0, 3, 2, 1), (1, 2, 3, 0), (3, 2, 1, 0), (3, 2, 1, 0))
INVERSE = tuple(tuple(row.index(i) for i in range(4)) for row in TABLE)


def turn(word):
    result = bytearray()
    carry = 0
    for digit in word:
        carry = TABLE[carry][digit]
        result.append(carry)
    return bytes(result)


def undo(word):
    result = bytearray()
    carry = 0
    for digit in word:
        result.append(INVERSE[carry][digit])
        carry = digit
    return bytes(result)


def passes(word, count=PASSES):
    for _ in range(count):
        word = turn(word)
    return word


def active(prefix):
    if not prefix:
        return False
    first = turn(prefix)
    return first[-1] == 0 and turn(first)[-1] >= 2


def cap(prefix):
    """Supply two digits to activate an arbitrary already chosen prefix."""
    a, b = turn(prefix), passes(prefix, 2)
    middle = INVERSE[b[-1] if b else 0][3]
    return bytes((INVERSE[a[-1] if a else 0][middle], INVERSE[middle][0]))


def marked(x, commands):
    if x not in (0, 1) or not commands or any(c not in range(4) for c in commands):
        raise ValueError("expected one bit and at least one command in 0..3")
    return bytes([2 + x]) + b"".join(WORDS[c] for c in commands)[1:]


def rewrite(prefix, x, c):
    """The finite-word recurrence on the growing consumed prefix."""
    return passes(prefix + marked(x, [c]))


def pop(archive):
    if len(archive) < BLOCK:
        raise ValueError("no archived block")
    for _ in range(PASSES):
        archive = undo(archive)
    word = archive[-BLOCK:]
    return archive[:-BLOCK], word[0] & 1, (word[125] & 1) + (word[70] & 2)


def seed(x, commands):
    """First site to the left of all stored bits has index −5−456*n.

    The low bit has index −4−456*n. All sites at index 0 or above
    are zero. No bits below the low bit enter these diagonal samples.
    """
    if x not in (0, 1) or not commands or any(c not in range(4) for c in commands):
        raise ValueError("expected one bit and at least one command in 0..3")
    row = 9 - x
    for i, code in enumerate(commands):
        raw = evolve(RAW[code] | RAW[0] << 456, 10) & MASK
        if i == 0 and x:
            raw ^= 0xb6c0 << 440
        row = (row << 456) | raw
    return row


def physical(x, commands, scan, flip=None):
    """The whole exact diagonal prefix at the given scan.

    Optional flip=k changes only the marker site at tick 2+312*k.
    The changed calculation is an independent diagnostic orbit.
    """
    if scan < 0 or (flip is not None and flip not in range(len(commands))):
        raise ValueError("expected nonnegative scan and a stored marker index")
    row = seed(x, commands)
    width = 4 + 456*len(commands)
    answer = bytearray()
    for t in range(scan + width//2):
        if flip is not None and t == 2 + 312*flip:
            row ^= 1 << (width-4-456*flip)
        if t >= scan:
            answer.append(pair(row, width-2*(t-scan)))
        row = hstep(row)
    return bytes(answer)


def mismatch(word, p):
    """Last observed mismatch at the given displacement."""
    if p <= 0:
        raise ValueError("expected positive period")
    return next((i for i in range(len(word)-p-1, -1, -1)
                 if word[i] != word[i+p]), None)


def decision(word, j):
    return (word[j+74] >> 1) if (word[j] & 1) else (word[j+125] & 1)


def move(word, j):
    return j + BLOCK + 4 * ((word[j] & 1) - decision(word, j))


class Event(NamedTuple):
    stage: int
    scan: int
    cut: int
    boundary: int | None
    register: int
    command: int
    output: int
    next_boundary: int


def replay(cycle, x=0, count=8):
    """Check physical and symbolic evolution, archive and measured front."""
    if count < 1 or not cycle:
        raise ValueError("expected nonempty cycle and positive count")
    commands = tuple(cycle[i % len(cycle)] for i in range(count + len(cycle) + 1))
    initial = x
    prefix = bytes((2, 3))
    word = prefix + marked(x, commands)
    for k in range(count+1):
        n, scan, code = len(prefix), k*PASSES, commands[k]
        assert active(prefix)
        assert word == physical(initial, commands, scan)
        assert word == prefix + marked(x, commands[k:])
        assert (word[n+125] & 1) == (code & 1)
        assert (word[n+70] >> 1) == (code >> 1)
        y = (code >> x) & 1
        j = mismatch(word, BLOCK*len(cycle))
        if k:
            assert j == n-4*x
            assert decision(word, j) == y
            assert move(word, j) == n+BLOCK-4*y
        if k == count:
            break
        yield Event(k, scan, n, j, x, code, y, n+BLOCK-4*y)
        following = rewrite(prefix, x, code)
        assert pop(following) == (prefix, x, code)
        prefix = following
        word = passes(word)
        x = y


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cycle", nargs="?", default="1", help="command digits, e.g. 1023")
    parser.add_argument("--count", type=int, default=8)
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    args = parser.parse_args()
    if not args.cycle or any(c not in "0123" for c in args.cycle) or args.count < 1:
        parser.error("supply a nonempty cycle over 0123 and a positive count")
    print("stage  scan    cut  boundary    x  cmd    y  next")
    for event in replay(tuple(map(int, args.cycle)), args.initial, args.count):
        k, s, n, j, x, c, y, e = event
        label = str(j) if k else "-"
        print(f"{k:5} {s:5} {n:6} {label:>9} {x:4} {c:4} {y:4} {e:5}")
