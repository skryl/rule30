"""Run a periodic cyclic tag script on ten initial tapes with fixed raw read sites."""

from argparse import ArgumentParser

from research.hidden_tile.holly_sixteen_tag.hidden_tile_holly_sixteen_tag import DATA, FLAGS, PERIOD, SENSOR, TAPS, WORDS, matches
from research.hidden_tile.holly_sixteen_ten.hidden_tile_holly_sixteen_ten import FIRST_SPINS, packet, turn, word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

LETTERS = ("", "1", "11", "011", "1011")
CONTROL = dict(zip(LETTERS, FIRST_SPINS, strict=True))
COUNT = {"-": "11", "=": "011", "+": "1011"}


def program(script):
    script = tuple(script)
    if not script or any(a not in LETTERS for a in script):
        raise ValueError("provide at least one of ε, 1, 11, 011, 1011")
    return tuple(a for letter in script for a in ("", "", letter))


def counter(requests):
    if not requests or any(q not in COUNT for q in requests):
        raise ValueError("use + to increment, - to decrement and = to hold")
    return tuple(COUNT[q] for q in requests)


def initial(w, script, turns, backend="auto", right="0"):
    script = tuple(script)
    if w not in WORDS or turns < 1:
        raise ValueError("expected one of the ten tapes and a positive visit count")
    letters = program(script)
    west = ""
    for k in reversed(range(turns+1)):
        if k % 3 == 2:
            first = CONTROL[letters[k % len(letters)]]
            west = turn(west, backend, command=120366, first_spin=first)
        else:
            west = turn(west, backend, command=338578)
    return Row(west+packet(WORDS.index(w)), -len(west), right=right)


def replay(w, script, turns=9, *, backend="auto", right="0", full=False):
    """Compare raw cell values against the cyclic tag update at every source step."""
    script = tuple(script)
    letters = program(script)
    row = initial(w, script, turns, backend, right)
    points = {(k*PERIOD+t, j, 1) for k in range(turns) for t, j in DATA+FLAGS}
    points.update((k*PERIOD, 9, 4) for k in range(turns+1))
    if full:
        points.update((t, SENSOR, 1) for t in range(turns*PERIOD))
    points = sorted(points)
    actual, samples = sample(row, points, backend)
    seen = dict(zip(points, samples, strict=True))
    path, memory = [], []
    for k in range(turns):
        data, flags = ("".join(seen[k*PERIOD+t, j, 1] for t, j in taps) for taps in (DATA, FLAGS))
        if data != w.ljust(5, "0") or flags != ("1"*len(w)).ljust(5, "0"):
            raise AssertionError((k, w, data, flags))
        if seen[k*PERIOD, 9, 4] != word(TAPS[WORDS.index(w)], 4):
            raise AssertionError((k, w))
        path.append(data[:flags.count("1")])
        if k % 3 == 2:
            memory.append(flags[1] if w in ("1", "11") else "·")
        w = w[1:] + (letters[k % len(letters)] if w.startswith("1") else "")
    if seen[turns*PERIOD, 9, 4] != word(TAPS[WORDS.index(w)], 4):
        raise AssertionError((turns, w))
    trace = ""
    if full:
        trace = "".join(seen[t, SENSOR, 1] for t in range(turns*PERIOD))
        if matches(trace) != tuple(k*PERIOD+653 for k, v in enumerate(path) if not v):
            raise AssertionError("unclocked sensor mismatch")
    return actual, tuple(path+[w]), "".join(memory), trace


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--script", nargs="+", help="appendants taken on every third step, e.g. 1011 11")
    mode.add_argument("--counter", default="+-", help="counter requests from +, -, =")
    parser.add_argument("--turns", type=int, default=9)
    parser.add_argument("--full", action="store_true", help="scan all ticks for the vertical alarm")
    args = parser.parse_args()
    try:
        if args.script:
            script = tuple("" if a in ("ε", "_") else a for a in args.script)
            inputs = WORDS
        else:
            script = counter(args.counter)
            inputs = ("011", "1011")
        print("Cyclic appendants  " + ", ".join(a or "ε" for a in program(script)))
        for w in inputs:
            actual, path, memory, trace = replay(w, script, args.turns, full=args.full)
            print(" → ".join(v or "ε" for v in path))
            if not args.script:
                print("Counter reads   " + memory)
            if args.full:
                print("Alarm starts   ", matches(trace))
    except ValueError as exc:
        parser.error(str(exc))
    print(actual)


if __name__ == "__main__":
    main()
