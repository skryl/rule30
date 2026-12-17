"""Toggle one cell during a live cyclic tag write and check the stationary alarm."""

from argparse import ArgumentParser

from research.hidden_tile.holly_sixteen_tag.hidden_tile_holly_sixteen_tag import (
    BEAT, DATA, FLAGS, PERIOD, SENSOR, TAPS, WORDS, initial, matches, step, word,
)
from research.general.orbits.orbits import sample

LAP = 3*PERIOD
SITE = 104
EDIT = LAP-239


def experiment(w, lap=0, *, backend="auto", right="0"):
    """Keep both the underlying program and all other cells unchanged."""
    if w not in ("011", "1011") or lap < 0:
        raise ValueError("choose 011 or 1011 and a nonnegative lap number")
    turns = 3*lap+6
    edit = LAP*lap+EDIT
    start = LAP*(lap+1)
    keep = int(w == "1011")
    first = start+PERIOD*keep+BEAT
    row = initial(w, turns, backend, right)
    points = {(t, SENSOR, 1) for t in range(turns*PERIOD)}
    points.add((edit, SITE, 1))
    points.update((k*PERIOD+t, j, 1) for k in range(turns) for t, j in DATA+FLAGS)
    points.update((k*PERIOD, 9, 4) for k in range(turns+1))
    points = sorted(points)

    def read(change):
        actual, bits = sample(row, points, backend, flip=(edit, SITE) if change else None)
        seen = dict(zip(points, bits, strict=True))
        if seen[edit, SITE, 1] != str(keep):
            raise AssertionError("the pre-change site differs from the surviving length")
        queue, path = w, []
        for k in range(turns):
            data, flags = ("".join(seen[k*PERIOD+t, j, 1] for t, j in taps) for taps in (DATA, FLAGS))
            if data != queue.ljust(5, "0") or flags != ("1"*len(queue)).ljust(5, "0"):
                raise AssertionError((change, k, data, flags, queue))
            if seen[k*PERIOD, 9, 4] != word(TAPS[WORDS.index(queue)], 4):
                raise AssertionError((change, k, queue))
            path.append(data[:flags.count("1")])
            queue = queue[1:] if change and k == 3*lap+2 else step(queue, k)
        if seen[turns*PERIOD, 9, 4] != word(TAPS[WORDS.index(queue)], 4):
            raise AssertionError((change, turns, queue))
        trace = "".join(seen[t, SENSOR, 1] for t in range(turns*PERIOD))
        return actual, tuple(path+[queue]), trace

    _, original, healthy = read(False)
    actual, changed, fault = read(True)
    losses = tuple(t for t, (a, b) in enumerate(zip(healthy, fault, strict=True)) if a != b)
    if losses != tuple(range(first, turns*PERIOD, PERIOD)) or any(fault[t] != "0" for t in losses):
        raise AssertionError(losses)
    if matches(healthy) or matches(fault) != tuple(t-BEAT+653 for t in losses):
        raise AssertionError("wrong unclocked alarm")
    return actual, original, changed, losses, matches(fault)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lap", type=int, default=0)
    args = parser.parse_args()
    try:
        for w in ("011", "1011"):
            actual, original, changed, losses, starts = experiment(w, args.lap)
            print(f"At tick {LAP*args.lap+EDIT}, toggle site +104")
            print("Original  " + " → ".join(v or "ε" for v in original))
            print("Edited    " + " → ".join(v or "ε" for v in changed))
            print(f"First missing high {losses[0]}, first vertical word {starts[0]}")
    except ValueError as exc:
        parser.error(str(exc))
    print(actual)


if __name__ == "__main__":
    main()
