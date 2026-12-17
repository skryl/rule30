"""A first generated mark on an unbounded family of Queue inputs.

The detector watches absolute sites -2 through 1 at every tick. All
other samples verify the physical prefix, the Queue write and the
response on separate ordinary or single-change diagnostic trajectories.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import header, launch
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("1", "0"))
HEADER = int(Board(0, header(PROGRAM)).header[::-1], 2)
LEFT = "".join(bit(46-i) for i in range(143))
SPACER = 0x37AB


def upper(word):
    """At tap 4 the retained half-line repeats every 32 strobes."""
    return evolve(HEADER << 10, 4*(launch(0, word) % 32)+1)


def destination(count, suffix):
    packed = (upper(suffix) << 18) | (SPACER << 4) | 8
    return "".join(bit(47+i-104*count) for i in range(104*count)) + f"{packed:034b}"[::-1]


def inverse(bits):
    """One ordinary Rule 30 predecessor with a blank right exterior."""
    tail = [0, 0]
    for y in reversed(bits[1:]):
        tail.append(int(y) ^ (tail[-1] | tail[-2]))
    return "".join(map(str, reversed(tail[2:])))


def encode(word):
    word = binary(word)
    if "1" in word[:-1]:
        raise ValueError("only zeros may precede the last symbol")
    count = max(0, len(word)-1)
    bits = destination(count, word[-1:])
    for _ in range(count):
        bits = inverse(bits)
    return Row(bits+"0", 9, LEFT)


def check_edges(bits, tick, count, suffix):
    """Decode time, remaining source zeros and last symbol from one row."""
    left = next(i for i, b in enumerate(bits) if b != bit(47+i+39*tick))
    right = bits.rfind("1")
    width = right-left
    whole, rem = divmod(width-27, 23)
    if rem not in (0, 3, 17):
        raise AssertionError(("gap", width))
    remaining = 3*whole + (0, 3, 17).index(rem)
    label = int(bits[left:left+6][::-1], 2)
    expected = (10, 41, 30)[remaining % 3] if remaining else 42
    if label != expected or remaining != count-tick:
        raise AssertionError(("edge", tick, remaining, label, expected))
    if right+9 != 42+104*count-remaining:
        raise AssertionError(("right", tick, right))
    if suffix:
        raw = int(bits[right-15:right+1][::-1], 2)
        if (evolve(raw, remaining) & 1) == int(suffix):
            raise AssertionError(("symbol", tick, remaining))
    return label


@dataclass(frozen=True)
class Record:
    backend: str
    prefix: int
    first_mark_step: int | None
    write_tick: int
    write_site: int
    write_value: str
    first_low_pair: int | None
    first_alarm: int | None
    diagnostic: bool


def replay(word, diagnostic=False, backend="auto"):
    row = encode(word)
    count = max(0, len(word)-1)
    suffix = word[-1:]
    if diagnostic and (suffix != "1" or count % 2):
        raise ValueError("diagnostic requires a generated first mark")
    write = (count+196, 223+104*count)
    horizon = (3329 if diagnostic else 1602)+209*count+11
    windows = [(t, -2, 4) for t in range(horizon+1)]
    for j in range(horizon//11):
        windows.extend(((11*j+10, 12, 1), (11*j+11, 12, 1)))
    width = 34+104*count
    windows.extend((u, 9, width) for u in range(count+1))
    windows.extend((count+t, 27+104*count+t, 16) for t in (0, 3, 4, 12, 132, 195, 196))
    windows.append((count+9, 19+104*count, 9))
    windows.sort()
    mode, raw = sample(row, windows, backend, flip=write if diagnostic else None)
    values = dict(zip(windows, raw, strict=True))
    states = list(PROGRAM.states(word, count+2))
    mark = next((i for i, (p, w) in enumerate(states) if p == 1 and w.startswith("1")), None)
    for u in range(count+1):
        bits = values[u, 9, width]
        label = check_edges(bits, u, count, suffix)
        if (label == 42) != (u == count) or states[u][1] != "0"*(count-u)+suffix:
            raise AssertionError(("entry", u, label, states[u]))
    if values[count, 9, width] != destination(count, suffix):
        raise AssertionError("wrong destination")
    top = upper(suffix)
    for t in (0, 3, 4, 12, 132, 195, 196):
        at = int(values[count+t, 27+104*count+t, 16][::-1], 2)
        if at != evolve(top, t):
            raise AssertionError(("suffix", t, at))
    if evolve(top, 3) >> 10 != HEADER or (evolve(top, 64) ^ top) != 1:
        raise AssertionError("incorrect compressed header or tap")
    value = values[write[0], write[1], 16][0]
    if value != "0":
        raise AssertionError("expected a low data tap even on the two silent cases")
    if suffix == "1":
        if (evolve(top, 132) ^ evolve(top, 196)) != 1 or not (evolve(top, 195) & 1):
            raise AssertionError("missing changed write")
    else:
        shield = int(values[count+9, 19+104*count, 9][::-1], 2)
        if shield not in (35, 291):
            raise AssertionError("no stationary shield")
    first = next((t for t in range(horizon+1) if values[t, -2, 4] == "0011"), None)
    low = next((j for j in range(horizon//11)
                if "0" in (values[11*j+10, 12, 1], values[11*j+11, 12, 1])), None)
    expected = (None, None)
    if mark is not None:
        expected = ((300 if diagnostic else 143)+19*count,
                    (3329 if diagnostic else 1602)+209*count)
    if (low, first) != expected:
        raise AssertionError(("response", low, first, expected))
    return Record(mode, count, mark, *write, value, low, first, diagnostic)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="00001")
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, backend=args.backend))
    if args.diagnostic:
        print(replay(args.word, True, args.backend))
