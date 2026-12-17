"""A conditional load followed by an indefinitely repeated one-bit loop."""
import argparse
import json

from itertools import product

from research.general.rule30.rule30 import Row, binary

TAIL = "11100"


def seed(bits, right="0"):
    if len(binary(bits)) != 3:
        raise ValueError("expected R, C and D")
    return Row("01"+bits, -2, TAIL[::-1], right)


def selected(bits):
    r, c, d = map(int, bits)
    return r if c else d


def locations(rounds):
    """Yield tick, physical site, phase, and round number after the load."""
    if rounds < 0:
        raise ValueError("expected a nonnegative number of rounds")
    yield 3, -1, "NAND", None
    yield 6, -2, "select", None
    for k in range(rounds):
        yield 7+3*k, -1-k, "write", k
        yield 8+3*k, -2-k, "reread", k
        yield 9+3*k, -3-k, "store", k


def replay(bits, rounds=4, right="0", flips=()):
    """One physical cone. Optional flips are diagnostic, after the sample."""
    start = seed(bits, right)
    flips = set(flips)
    if any(k < 0 or k >= rounds for k in flips):
        raise ValueError("flip outside the requested rounds")
    events = {t: (j, phase, k) for t, j, phase, k in locations(rounds)}
    end = 6 + 3*rounds
    origin = -rounds-2-end
    row = sum(start[j] << (j-origin) for j in range(origin, end+1))
    for t in range(end+1):
        if t in events:
            j, phase, k = events[t]
            shift = j-origin-t
            value = (row >> shift) & 1
            flip = phase == "write" and k in flips
            yield dict(tick=t, site=j, phase=phase, round=k, bit=value, flip=flip)
            if flip:
                row ^= 1 << shift
        row ^= (row >> 1) | (row >> 2)


def discover():
    """Find the shortest primitive left period for the five-site layout.

    Require the full marker to return after three ticks, the selector
    and guard after six, and the write and return in every guarded state.
    Enumerating the right cone explicitly suffices for these small tests.
    """
    for width in range(1, 6):
        for left in product("01", repeat=width):
            tail = "".join(left)
            # Outside the seam it is enough to check a single period.
            pure = Row("", 0, tail[::-1], tail)
            if any(b != pure[j+1] for j, b in enumerate(list(pure.cone(0, width-1, 3))[-1])):
                continue
            for fixed in ["00", "01", "10", "11"]:
                # The tick-six guard at site -1 needs the initial row
                # through site 5. Exhaust the six right-hand input bits.
                for case in product("01", repeat=6):
                    word = "".join(case)
                    source = Row(fixed+word, -2, tail[::-1])
                    frames = list(source.cone(-6, 1, 6))
                    r, c, d = map(int, word[:3])
                    if (frames[3][:5] != tuple(source[j+1] for j in range(-6, -1))
                        or frames[3][5] != 1-(r & (c | d))
                        or frames[6][4:6] != (r if c else d, 1)
                        or (c and (frames[1][7], frames[2][6], frames[3][6]) != (1-r, r, 1))):
                        break
                else:
                    yield tail, fixed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="101", help="three bits RCD")
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--right", default="0", help="right period in increasing site order")
    parser.add_argument("--flip", action="append", type=int, default=[], help="flip a write in round k (from 0)")
    parser.add_argument("--discover", action="store_true")
    args = parser.parse_args()
    if args.discover:
        for tail, marker in discover():
            print(tail, marker)
    else:
        for event in replay(args.bits, args.rounds, args.right, args.flip):
            print(json.dumps(event))
