"""Read a two-bit cyclic tag counter directly at sites +5 and +7."""

from argparse import ArgumentParser

from hidden_tile_holly_sixteen_count import matches
from hidden_tile_holly_sixteen_ten import (
    ARRIVE, BEAT, PERIOD, QUAD_CONTROLS, SENSOR, TAPS, packet, turn, word,
)
from orbits import sample
from rule30 import Row

TAPES = ("", "01111", "1", "11", "111", "1111")
RECORDS = (0, 1, 6, 2, 4, 9)
OUT = ((0, 6, 6, 9, 4, 1), (0, 6, 9, 4, 1, 2), (0, 6, 4, 1, 2, 8))
LAST = (0, 4, 9, 6, 0, 4, 2, 1, 2, 6)
LETTERS = ("1111", "01111", "101111")


def board(w, script="+-", steps=11, *, backend="auto", right="0"):
    """Prepare the full program prefix, including the last sensor cone."""
    if w not in TAPES or steps < 1 or not script or any(c not in "-=+" for c in script):
        raise ValueError("expected an active tape, a nonempty request script and positive steps")
    ops = tuple("-=+".index(c) for c in script)
    west = ""
    for k in reversed(range(steps+1)):
        if k % 5 == 0:
            cmd, spin = QUAD_CONTROLS[ops[k//5 % len(ops)]]
            west = turn(west, backend, command=cmd, first_spin=spin)
        else:
            west = turn(west, backend, command=228333 if k % 5 == 4 else 438662)
    return Row(west+packet(RECORDS[TAPES.index(w)]), -len(west), right=right)


def replay(w, script="+-", steps=11, *, backend="auto", right="0", full=False):
    row = board(w, script, steps, backend=backend, right=right)
    ops = tuple("-=+".index(c) for c in script)
    points = {(k*PERIOD, 9, 4) for k in range(steps+1)}
    points.update((k*PERIOD, j, 1) for k in range(0, steps+1, 5) for j in (5, 7))
    points.update((k*PERIOD+BEAT, SENSOR, 1) for k in range(steps))
    if full:
        points.update((t, SENSOR, 1) for t in range(steps*PERIOD))
    points = sorted(points)
    actual, values = sample(row, points, backend)
    seen = dict(zip(points, values, strict=True))
    i = RECORDS[TAPES.index(w)]
    tapes, memory = [], []
    for k in range(steps+1):
        if seen[k*PERIOD, 9, 4] != word(TAPS[i], 4):
            raise AssertionError((k, i, w))
        tapes.append(w)
        if k % 5 == 0:
            r = TAPES.index(w)
            if i != RECORDS[r]:
                raise AssertionError((i, w))
            if r >= 2:
                v = int(seen[k*PERIOD, 5, 1]+seen[k*PERIOD, 7, 1], 2)
                if v != r-2:
                    raise AssertionError(("counter", v, w))
                memory.append(v)
            else:
                memory.append(None)
        if k == steps:
            break
        if seen[k*PERIOD+BEAT, SENSOR, 1] != str(int(bool(w))):
            raise AssertionError(("sensor", k, w))
        if k % 5 == 0:
            op = ops[k//5 % len(ops)]
            i = OUT[op][TAPES.index(w)]
            w = w[1:] + (LETTERS[op] if w.startswith("1") else "")
        else:
            i = (LAST if k % 5 == 4 else ARRIVE)[i]
            w = w[1:]
    trace = ""
    if full:
        trace = "".join(seen[t, SENSOR, 1] for t in range(steps*PERIOD))
        if matches(trace) != tuple(k*PERIOD+653 for k, v in enumerate(tapes[:-1]) if not v):
            raise AssertionError("unclocked sensor mismatch")
    return actual, tuple(tapes), tuple(memory), trace


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--script", default="+-")
    parser.add_argument("--steps", type=int, default=11)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    try:
        for w in TAPES[2:]:
            actual, path, memory, trace = replay(w, args.script, args.steps, full=args.full)
            print(" → ".join(v or "ε" for v in path))
            print("Counter", memory, "alarm starts", matches(trace) if args.full else "unchecked")
    except ValueError as exc:
        parser.error(str(exc))
    print(actual)


if __name__ == "__main__":
    main()
