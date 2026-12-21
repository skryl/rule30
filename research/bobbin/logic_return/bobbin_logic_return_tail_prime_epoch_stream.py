"""Compile all 16-slot hold/flip programs on the first register ray.

A 28-cell controller returns after 384 ticks. A program occupies the
same row as the data and needs no edits. The 16 commands determine one
bit per beat. Other data rays evolve under ordinary Rule 30.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research import REPO_ROOT
from research.bobbin.logic_return.bobbin_logic_return_tail_prime import Q, _feed
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_turn import WIND
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WIDTH = 28
SLOTS = 16
COUNT = 4116
MASK = (1 << (24*SLOTS))-1
HOT = int("".join(str(int(c == "2")) for c in (Q*32)[::-1]), 2)
OPEN = int("".join(str(int(c != "0")) for c in (Q*32)[::-1]), 2)
LOW = sum(1 << (24*i) for i in range(SLOTS))
GATHER = sum(1 << (23*i) for i in range(SLOTS))


def rotate(value):
    return value//2 + (value % 2)*32768


def _advance(opened):
    """Prefix parity strictly before each tick, starting with zero."""
    raw = opened << 1
    for k in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        raw ^= raw << k
    return raw & MASK


def _flips(opened):
    """XOR within each 24-bit field. Gather the low bits by multiplication."""
    parity = opened ^ (opened >> 8) ^ (opened >> 16)
    for k in (1, 2, 4):
        parity ^= parity >> k
    return (((parity & LOW)*GATHER) >> (23*15)) & 65535


def _script(raw):
    hot, opened = HOT, OPEN
    for i in range(WIDTH):
        if opened.bit_count() % 2:
            raise AssertionError("controller fails to return")
        cell = _advance(opened) ^ (MASK if (raw >> i) & 1 else 0)
        hot, opened = cell, cell | hot
    return _flips(opened)


def enumerate_words():
    """Reproduce the representatives by traversing the finite profile tree.

    Each new ray toggles on the open trits. A prefix can return over 384
    ticks only if their number is even. The initial value of the new ray
    chooses one of the two complementary prefix parities.
    """
    words, known = {}, set()

    def walk(n, raw, hot, opened):
        if n == WIDTH:
            v = _flips(opened)
            if v not in known:
                words[v] = raw
                for _ in range(SLOTS):
                    known.add(v)
                    v = rotate(v)
            return
        if opened.bit_count() % 2:
            return
        zero = _advance(opened)
        walk(n+1, raw, zero, zero | hot)
        one = zero ^ MASK
        walk(n+1, raw | (1 << n), one, one | hot)

    walk(0, 0, HOT, OPEN)
    if len(known) != 65536 or len(words) != COUNT:
        raise AssertionError("incomplete profile search")
    return tuple(words[k] for k in sorted(words))


@cache
def representatives():
    """Read the controller fields checked in the Lean certificate."""
    path = REPO_ROOT / "Rule30/BobbinLogicTailPrimeEpochStreamLatch.lean"
    packed = int(path.read_text().split("def words : Nat :=", 1)[1].split()[0], 16)
    words = []
    for _ in range(COUNT):
        packed, raw = divmod(packed, 1 << (WIDTH+2))
        if raw >= (1 << WIDTH):
            raise AssertionError("nonzero guard cells")
        words.append(raw)
    if packed:
        raise AssertionError("too many lanes")
    return tuple(words)


@cache
def table():
    index = {}
    for raw in representatives():
        value = _script(raw)
        for r in range(SLOTS):
            index.setdefault(value, (raw, r))
            value = rotate(value)
    if len(index) != 65536:
        raise AssertionError("missing rotations")
    return index


def compile_word(value):
    if value not in range(65536):
        raise ValueError("expected a 16-bit program")
    raw, r = table()[value]
    return _feed(WIDTH, raw, map(int, Q*(2*r)))[1]


def board(value, seed, width):
    if width < 1 or not 0 <= seed < (1 << width):
        raise ValueError("invalid register width or value")
    raw = compile_word(value)
    return Row(f"{seed:0{width}b}{raw:0{WIDTH}b}", 1-WIDTH-width, "0", WIND)


@dataclass(frozen=True)
class Beat:
    index: int
    controller: int
    register: int
    flip: int


def replay(value, seed=0, width=32, beats=32, *, backend="auto"):
    if beats < 1:
        raise ValueError("need at least one beat")
    row = board(value, seed, width)
    span = WIDTH+width
    windows = [(24*j, 24*j+1-span, span) for j in range(beats+1)]
    engine, images = sample(row, windows, backend)
    records = []
    initial = compile_word(value)
    for j, image in enumerate(images):
        data, raw = divmod(int(image, 2), 1 << WIDTH)
        if not j % SLOTS and raw != initial:
            raise AssertionError(("controller failed to return", value, j))
        if j and data & 1 != (records[-1].register & 1) ^ records[-1].flip:
            raise AssertionError(("wrong physical update", value, j))
        records.append(Beat(j, raw, data, (value >> (j % SLOTS)) & 1))
    return engine, records


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--value", type=int, default=19337)
    parser.add_argument("--seed", type=int, default=13)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--enumerate", action="store_true", help="recompute the witness table")
    parser.add_argument("--all", action="store_true", help="replay all cyclic representatives")
    args = parser.parse_args()
    if args.enumerate:
        if enumerate_words() != representatives():
            raise AssertionError("profile traversal differs from the certificate")
        print(COUNT, "representatives reproduced")
    if args.all:
        for raw in representatives():
            name, events = replay(_script(raw), args.seed, backend=args.backend)
            if events[0].controller != raw:
                raise AssertionError("wrong representative")
        print(name, COUNT, "replays,", len(table()), "programs with rotations")
    else:
        name, events = replay(args.value, args.seed, backend=args.backend)
        print(name)
        for event in events:
            print(event)
