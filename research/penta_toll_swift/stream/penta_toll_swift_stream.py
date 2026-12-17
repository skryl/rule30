"""Replay a one-marker Rule 30 register and its higher-slot feedback."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import Row, binary


class Batch(NamedTuple):
    site: int
    phase: int
    slots: str
    adjacent: int


class Transfer(NamedTuple):
    width: int
    lag: int
    period: int
    batch: int
    site: int
    tick: int
    echo: tuple
    higher: tuple


def seed(word):
    """Literal input at 0, -1, ... and one marker at 3 with blank tails."""
    return Row(binary(word)[::-1]+"001", 1-len(word))


def packed(word, width):
    """Bit i holds site 3-i in the moving frame."""
    if width < 1:
        raise ValueError("positive width required")
    return (1 | (int(binary(word)[::-1] or "0", 2) << 3)) & ((1 << (width+3))-1)


def advance(state, ticks, width):
    if width < 1 or ticks < 0:
        raise ValueError("positive width and nonnegative tick required")
    mask = (1 << (width+3))-1
    for _ in range(ticks):
        state = (state ^ ((state << 1) | (state << 2))) & mask
    return state


def lag(width):
    return 4*((width+2)//4)+1


def batches(word, width, count):
    """Actual raw consecutive readings, with no period shortcut."""
    if width < 2 or count < 1:
        raise ValueError("at least two slots and one batch required")
    state = packed(word, width)
    for m in range(count):
        phase, pair = (state >> 2) & 1, (state >> 3) & 3
        bits = []
        for k in range(width):
            bits.append(str((state >> (k+3)) & 1))
            state = advance(state, 1, width)
        yield Batch(m*lag(width), phase, "".join(bits), pair)
        state = advance(state, lag(width)-width, width)


def digits(word, depth):
    """Raw slots at the first differences after successive dyadic delays."""
    if depth < 1:
        raise ValueError("positive depth required")
    width = len(word)+(1 << (depth+1))
    initial = state = packed(word, width)
    offsets = []
    for i in range(depth):
        state = advance(state, 2 if not i else 1 << i, width)
        change = initial ^ state
        offsets.append((change & -change).bit_length()-4)
    if not (offsets[0] == 0 and all(a < b for a, b in zip(offsets, offsets[1:]))):
        raise RuntimeError("inconsistent first differences")
    states = tuple("".join(batch.slots[i] for i in offsets)
                   for j, batch in enumerate(batches(word, width, 2 << depth)) if not j % 2)
    if len(set(states)) != 1 << depth:
        raise RuntimeError("repeated assignment")
    return tuple(offsets), states


def edge(word):
    return -word.rindex("1") if "1" in binary(word) else 3


def transfer(word, slot, margin, *, direct=False):
    """Compare one actual source and one isolated change, never a series of writes.

    Direct mode takes every intervening step. Otherwise, the finite moving
    prefix uses the proved common period before and after the diagnostic.
    """
    a = edge(word)
    if slot < 0 or margin < 1 or slot+a < 2 or (slot+a) % 2:
        raise ValueError("positive margin and a slot reached by the leading edge required")
    width = slot+2*margin+1
    d = lag(width)
    period = 1 << (width+2)
    inv = pow(d, -1, period)
    first = (slot+a)//2
    batch = (inv*(first-slot)) % period or period
    site = d*batch
    tick = site+slot

    def later(state, delay):
        return advance(state, delay if direct else delay % period, width)

    base = later(packed(word, width), tick)
    if base >> (slot+2) != 3:
        raise RuntimeError("missing source high or western margin")
    fork = base ^ (1 << (slot+3))

    def trace(state):
        result = []
        for t in range(1, 2*margin):
            state = advance(state, 1, width)
            result.append(format((state >> (slot+3+t)) & 3, "02b"))
        return tuple(result)

    original, changed = trace(base), trace(fork)
    if (trace(later(base, d*period)), trace(later(fork, d*period))) != (original, changed):
        raise RuntimeError("missing translated pair")
    echo = tuple((t, x, y) for t, (x, y) in enumerate(zip(original, changed), 1) if x != y)
    times = {t for t, _, _ in echo}
    if any(not any(t in times for t in range(s, 2*s)) for s in range(1, margin+1)):
        raise RuntimeError("missing echo")
    same = tuple((advance(x, 2, width) >> (slot+5)) & 1 for x in (base, fork))
    if same != (0, 1):
        raise RuntimeError("missing same-site return")
    higher = []
    for u in range(1, margin+1):
        offset = slot+2*u
        r = (-u*inv) % period or period
        pair = tuple((later(x, d*r+2*u) >> (offset+3)) & 1 for x in (base, fork))
        if pair != (1, 0):
            raise RuntimeError("missing higher-slot return")
        higher.append((offset, batch+r))
    return Transfer(width, d, period, batch, site, tick, echo, tuple(higher))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="", help="literal input, site zero first")
    parser.add_argument("--width", type=int, default=8)
    parser.add_argument("--batches", type=int, default=8)
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--slot", type=int, help="source slot with the parity of the leftmost one")
    parser.add_argument("--margin", type=int, default=3, help="number of higher slots to verify")
    parser.add_argument("--direct", action="store_true", help="skip no ticks in the sensitivity check")
    options = parser.parse_args()
    try:
        word = options.word
        slot = options.slot if options.slot is not None else 8-edge(word)
        print("Station   Clock  Consecutive slots  Adjacent pair")
        for batch in batches(word, options.width, options.batches):
            print(f"{batch.site:7}   {batch.phase:5}  {batch.slots:17}  {batch.adjacent}")
        taps, states = digits(word, options.depth)
        print("Digit offsets", *taps)
        print("Even batches at width", len(word)+(2 << options.depth))
        print(*states)
        result = transfer(word, slot, options.margin, direct=options.direct)
        print("Feedback width", result.width, "spacing", result.lag)
        print("Source slot", slot, "batch", result.batch, "site", result.site, "tick", result.tick)
        print("Two ticks later the site is low, or high after a single source flip")
        print("Differing pairs at the source station and one full period later")
        for t, x, y in result.echo:
            print("Delay", t, "original", x, "comparison", y)
        for offset, batch in result.higher:
            print("Slot", offset, "batch", batch, "original 1 comparison 0")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
