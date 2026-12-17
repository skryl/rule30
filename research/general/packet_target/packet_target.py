"""Stored Toffoli targets entering the next Rule 30 stage.

Each pair (b,d) contributes an independent operand and an old target.
The next operand is the freshly written target d XOR (x AND b).
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.packet_diagonal.packet_diagonal import INVERSE, TABLE, WORDS, hstep, pair, undo

PROFILE = tuple(map(int, "121202002120")) * 7
ROUTE = (2, 0, 2, 0, 0)
DRIVE = bytes(map(int, "331223233022"))
WIDTH, SCANS, TICKS, SHIFT = 241, 89, 330, -152


def reverse_keys(word, keys):
    """Invert successive scans, newest key first."""
    for key in reversed(keys):
        out = bytearray()
        carry = key
        for digit in word:
            out.append(INVERSE[carry][digit])
            carry = digit
        word = bytes(out)
    return word


def relay(first):
    out = bytearray([first])
    for digit in DRIVE:
        out.append(TABLE[out[-1]][digit])
    return bytes(out)


def encode(records, initial=0, commands=(1, 1)):
    """Prepare the initial diagonal using fixed inverse scans.

    No gate evaluations or intermediate register values are needed.
    """
    if initial not in (0, 1) or not commands or any(c not in range(4) for c in commands):
        raise ValueError("expected an initial bit and a nonempty command list")
    word = b"".join(WORDS[c] for c in commands)
    for b, d in reversed(records):
        if b not in (0, 1) or d not in (0, 1):
            raise ValueError("expected binary pairs")
        target = relay(2-d) + reverse_keys(word, ROUTE)
        word = WORDS[3-2*b] + reverse_keys(target, PROFILE)
    return bytes((2, 3, 2+initial)) + word[1:]


def realize(word):
    """Return the physical left prefix, site 0 in the highest bit."""
    row = 0
    while word:
        digit = word[0]
        row = (row << 2) | ((digit & 1) << 1) | (digit >> 1)
        word = undo(word)[1:]
    return row


def advance(row, ticks):
    for _ in range(ticks):
        row = hstep(row)
    return row


class Event(NamedTuple):
    stage: int
    tick: int
    site: int
    x: int
    b: int
    stored: int
    before: int
    computed: int
    written: int
    incoming: int


def replay(records, initial=0, commands=(1, 1), change=None):
    """Check one ordinary orbit or one diagnostic site substitution.

    change=(k, "before" or "after", z) replaces the specified site by z.
    Iteration through the generator also checks the continuation.
    """
    if change is not None:
        k, leg, z = change
        if k not in range(len(records)) or leg not in ("before", "after") or z not in (0, 1):
            raise ValueError("expected a stage, 'before' or 'after', and a bit")
    word = encode(records, initial, commands)
    origin = 2*len(word)-1
    row = advance(realize(word), 2)
    x = initial
    for i, (b, d) in enumerate(records):
        marker = origin-2*(2+WIDTH*i)
        target = marker-456
        assert pair(row, marker) == 2+x
        row = advance(row, 70)
        operand = 1 - (pair(row, marker-140) >> 1)
        assert operand == b
        row = advance(row, 158)
        stored = (row >> target) & 1
        assert stored == d
        row = advance(row, 83)
        assert pair(row, target) == 2+d
        if change is not None and (i, "before") == change[:2]:
            row ^= (d ^ change[2]) << target
        before = (row >> target) & 1
        row = hstep(row)
        computed = (row >> target) & 1
        assert computed == (before ^ (x & operand))
        if change is not None and (i, "after") == change[:2]:
            row ^= (computed ^ change[2]) << target
        written = (row >> target) & 1
        row = advance(row, 18)
        incoming = (row >> (marker-482)) & 1
        assert incoming == written
        yield Event(i, 2+TICKS*i, -2+SHIFT*i, x, operand, stored, before,
                    computed, written, incoming)
        x = incoming
    for i, c in enumerate(commands):
        pos = origin-2*(2+WIDTH*len(records)+228*i)
        assert pair(row, pos) == 2+x
        x = (c >> x) & 1
        row = advance(row, 312)


def program(data):
    if not data or len(data) % 2 or any(c not in "01" for c in data):
        raise ValueError("supply a nonempty sequence of binary pairs")
    return tuple((int(data[i]), int(data[i+1])) for i in range(0, len(data), 2))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="?", default="10110110")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=1)
    parser.add_argument("--change", nargs=3, metavar=("STAGE", "LEG", "BIT"))
    args = parser.parse_args()
    try:
        records = program(args.pairs)
        edit = None
        if args.change:
            a, b, c = args.change
            edit = (int(a), b, int(c))
        events = list(replay(records, args.initial, change=edit))
    except ValueError as error:
        parser.error(str(error))
    print("stage  tick   site   x   b   old   before   computed   written   next")
    for e in events:
        print("{:5} {:5} {:6} {:3} {:3} {:5} {:8} {:10} {:9} {:6}".format(*e))
