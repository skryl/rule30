"""A stationary two-word receiver and the next live Rule 30 instruction.

Every western cell is a 3741-ray Q loop. A stored pair (a,b) occupies
four cells carrying a, b, !a, !b. Their relative delay is always 150
rounds. An input popcount selects one pair at the stationary receiver.
"""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_pair as pair
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

FAN = ("001100111101111", "011000111101111")
PAY = "000111100011110001111"
PAD = pair.counter.SLOTS[0]
WIDTH = 3741
TICK = 1025
FIRST = ("0111001100101", "010111000011")
SITE = -480
PIN = -469
SECOND = -1571


class Observation(NamedTuple):
    engine: str
    tick: int | None
    reply: int | None
    following: int | None
    lags: tuple


@cache
def cell(bit):
    """The raw western word in increasing physical site order."""
    if bit not in (0, 1):
        raise ValueError("expected a bit")
    word = pair.field(PAD*2 + FAN[bit] + PAY + PAD, 23)
    assert len(word) == WIDTH
    return word


def _group(bits):
    if len(binary(bits)) != 2:
        raise ValueError("each command is a two-bit word")
    return bits + "".join("01"[1-int(bit)] for bit in bits)


def _row(slots, cells, fire):
    east = pair.counter.board(slots, fire)
    prefix = "".join(cell(int(bit)) for bit in reversed(cells))
    return Row(prefix+east.data, -1-len(prefix), cell(1)[::-1], east.right)


def memory(bits, entries):
    if len(entries) <= len(binary(bits)):
        raise ValueError("supply a command for every possible input popcount")
    return "1100"*(23*len(bits)) + "".join(_group(p) for p in entries)


def board(bits, entries, fire=True):
    """Only bits and entries determine the finite patch. Both tails are fixed."""
    cells = memory(bits, entries)
    n = len(bits)
    slots = "1"*(34*n) + bits*150 + "0"*(19*n)
    return _row(slots, cells, fire)


def plain(bits, fire=True):
    """A single repeated western cell with no table."""
    n = len(binary(bits))
    return _row("1"*(25*n) + bits*37 + "0"*(141*n), "", fire)


def _first(row, through, backend):
    hits = []
    for b, pattern in enumerate(FIRST):
        engine, t = first(row, pattern, through, backend, site=SITE)
        if t is not None:
            hits.append((t, b))
    return engine, min(hits, default=(None, None))


def _read(row, t, depth, edit, backend):
    """Test the fresh lag at every following interface on the same orbit."""
    if depth < 1:
        raise ValueError("depth must be positive")
    changes = [(t, PIN)] if edit else []
    windows = [(t, PIN, 1), (t+2639, SECOND, 1)]
    banks = []
    for i in range(depth+1):
        n = 2718 + WIDTH*i
        keys = [(t+1620+u, 1620+u+1-n, 2)
                for u in range(29*(1+92*i)+4)]
        banks.append(keys)
        windows.extend(keys)
    windows.sort()
    engine, data = sample(row, windows, backend, flips=changes)
    raw = dict(zip(windows, data))
    lags = []
    for section in banks:
        trace = "".join("2" if raw[k][0] == "1" else raw[k][1] for k in section)
        offset = next((i for i, d in enumerate(trace)
                       if d != pair.counter.CLOCK[(i+1) % 29]), len(trace))
        if offset % 29 or trace[offset:offset+4] != "2121":
            raise AssertionError((section[0], offset, trace[offset:offset+16]))
        lags.append(offset//29)
    return Observation(engine, t, int(raw[t, PIN, 1]),
                       int(raw[t+2639, SECOND, 1]), tuple(lags))


def observe(bits, entries=None, *, fire=True, edit=False, depth=2, backend="auto"):
    """Detect the first answer without a date, then verify its consequences.

    An edit changes only the answering site after that tick's observations.
    Each diagnostic replay is separate from the unmodified computation.
    The detector search limit depends only on input length.
    """
    if edit and not fire:
        raise ValueError("a silent source has no answering site to edit")
    if entries is None:
        row, cells, limit = plain(bits, fire), "", 94*len(bits)
    else:
        entries = tuple(entries)
        row = board(bits, entries, fire)
        cells, limit = memory(bits, entries), 96*len(bits)
    engine, (t, reply) = _first(row, TICK+WIDTH*limit, backend)
    if not fire:
        if t is not None:
            raise AssertionError(("silent", t, reply))
        return Observation(engine, None, None, None, ())
    if t is None or (t-TICK) % WIDTH:
        raise AssertionError(("missing or misaligned reply", t))
    j = (t-TICK)//WIDTH
    marker = 93*len(bits)+bits.count("1")
    if entries is not None:
        marker = 4*(23*len(bits)+bits.count("1"))
    if j != marker:
        raise AssertionError((j, marker))
    result = _read(row, t, depth, edit, backend)
    following = (cells[j:]+"1"*(depth+1))[:depth+1]
    lag = reply ^ int(edit)
    expected = [lag]
    for b in following[1:]:
        expected.append(expected[-1]+91+int(b))
    if (result.reply != reply or reply != int(following[0])
            or result.following != ((1-lag) & int(following[1]))
            or result.lags != tuple(expected)):
        raise AssertionError((result, reply, following, expected))
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("commands", nargs="*")
    parser.add_argument("--silent", action="store_true")
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(observe(args.bits, args.commands or None, fire=not args.silent,
                  edit=args.edit, depth=args.depth, backend=args.backend))


if __name__ == "__main__":
    main()
