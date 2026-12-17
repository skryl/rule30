"""Run a three-appendant cyclic tag machine, with one stationary return per step."""

from argparse import ArgumentParser

from research.hidden_tile.holly_sixteen_count.hidden_tile_holly_sixteen_count import matches
from research.hidden_tile.holly_sixteen_ten.hidden_tile_holly_sixteen_ten import BEAT, PERIOD, SENSOR, TAPS, packet, turn, word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WORDS = ("", "1", "01", "111", "0", "011", "1011", "01011", "11011", "11")
APPENDANTS = ("", "", "011")
LANDINGS = (338578, 338578, 120366)
DEADLINES = (0, 1, 2, None, 1, None, None, 5, 5, 2)
DATA = ((44, -12), (17, 9), (22, 12), (30, 2), (29, 5))
FLAGS = ((BEAT, SENSOR), (14, 3), (14, 15), (30, 2), (29, 5))


def step(w, k):
    """Read one bit, append only on a one, and leave an empty queue empty."""
    return w[1:] + (APPENDANTS[k % 3] if w.startswith("1") else "")


def initial(w, turns, backend="auto", right="0"):
    if w not in WORDS or turns < 1:
        raise ValueError("expected one of the ten tapes and a positive visit count")
    west = ""
    # One extra common turn covers the final sensor cone at x = −749.
    for k in reversed(range(turns+1)):
        west = turn(west, backend, command=LANDINGS[k % 3])
    return Row(west+packet(WORDS.index(w)), -len(west), right=right)


def replay(w, turns=6, *, backend="auto", right="0", full=False):
    """Read the five data and length bits from fixed sites, then check each tag step."""
    row = initial(w, turns, backend, right)
    points = {(k*PERIOD+t, j, 1) for k in range(turns) for t, j in DATA+FLAGS}
    points.update((k*PERIOD, 9, 4) for k in range(turns+1))
    if full:
        points.update((t, SENSOR, 1) for t in range(turns*PERIOD))
    points = sorted(points)
    actual, bits = sample(row, points, backend)
    seen = dict(zip(points, bits, strict=True))
    tape = []
    for k in range(turns):
        data, flags = ("".join(seen[k*PERIOD+t, j, 1] for t, j in bank) for bank in (DATA, FLAGS))
        if flags != "1"*len(w)+"0"*(5-len(w)) or data != w.ljust(5, "0"):
            raise AssertionError((k, w, data, flags))
        tape.append(data[:flags.count("1")])
        if seen[k*PERIOD, 9, 4] != word(TAPS[WORDS.index(w)], 4):
            raise AssertionError((k, w))
        w = step(w, k)
    if seen[turns*PERIOD, 9, 4] != word(TAPS[WORDS.index(w)], 4):
        raise AssertionError((turns, w))
    trace = ""
    if full:
        trace = "".join(seen[t, SENSOR, 1] for t in range(turns*PERIOD))
        if matches(trace) != tuple(k*PERIOD+653 for k, v in enumerate(tape) if not v):
            raise AssertionError("unexpected unclocked alarm")
    return actual, tuple(tape+[w]), trace


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=6)
    parser.add_argument("--full", action="store_true", help="scan every tick for the vertical word")
    args = parser.parse_args()
    try:
        for w in WORDS:
            actual, path, trace = replay(w, args.turns, full=args.full)
            suffix = f"   alarm starts {matches(trace)}" if args.full else ""
            print(" → ".join(v or "ε" for v in path) + suffix)
    except ValueError as exc:
        parser.error(str(exc))
    print(actual)


if __name__ == "__main__":
    main()
