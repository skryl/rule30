"""Two changes of site 5, a five-site warning and one stationary alarm."""

import argparse
from dataclasses import dataclass
from itertools import product

from research.general.lamp_fifth import lamp_fifth as fifth


def enabled(row):
    """Rows here start at site −6. Read just four sites at the current tick."""
    return row[6] == "0" and row[9] == "1" and not (row[10] == row[12] == "1")


def warning(row):
    return enabled(row) and row[10] != row[11]


def select(initial, second):
    """A date in the first round, available before the selected write."""
    if initial[7] == "0":
        return fifth.select(initial, second)
    a, b, c, d, e, f = (second[6+j] == "1" for j in (2, 3, 5, 6, 8, 10))
    if b:
        if d:
            return (7 if f else 5) if c else 4
        if a:
            return 5
        return 4 if c else (7 if e else 3)
    return (4 if d else 3) if c else 7


def watch(word, through, backend="auto"):
    """Exact eight-tick forecast. No clock input is given to the test."""
    if through < 0:
        raise ValueError("negative horizon")
    rows = fifth.observe(word, 0, through+9, backend)
    hits, misses = [], []
    for t, row in enumerate(rows[:through+1]):
        forecast = warning(row)
        fifth.require(forecast == fifth.alarm(rows[t+8]), t, "eight-tick forecast")
        if enabled(row):
            fifth.require(t >= 7 and row[10] == rows[t-1][11], t, "previous bit")
            fifth.require(forecast == (row[11] != rows[t-1][11]), t, "comparison")
            (hits if forecast else misses).append(t)
    return hits, misses


@dataclass(frozen=True)
class Setting:
    keep_first: bool
    keep_second: bool
    flips: tuple
    open_gate: bool
    alarm: bool
    next_start: int


@dataclass(frozen=True)
class Pair:
    alarm: int
    first: int
    second: int
    changes: tuple
    registers: tuple
    settings: tuple


def replay(word, hit, backend="auto"):
    """Make four separate comparison copies, using the original old values."""
    if hit < 23:
        raise ValueError("two complete preceding rounds are needed")
    start = hit-23
    real = fifth.observe(word, start, 34, backend)
    fifth.require(fifth.alarm(real[23]), hit, "no actual low alarm")
    d = select(real[0], real[2])
    values = tuple((real[i-1][11], real[i][11]) for i in (d, 15))
    fifth.require(all(a != b for a, b in values), hit, "not two changes")
    fifth.require(real[15][10] == real[14][11], hit-8, "old bit was not retained")
    paths = {True: real, False: fifth.trial(word, start, 34, (d,), backend)}
    settings = []
    for a, b in product((False, True), repeat=2):
        # The first intervention may have changed the bit already arriving
        # at tick 15. Compare with the requested literal value before flipping.
        flips = () if a else (d,)
        path = paths[a]
        if path[15][11] != values[1][b]:
            flips += (15,)
            path = fifth.trial(word, start, 34, flips, backend)
        fifth.require(path[d][11] == values[0][a] and path[15][11] == values[1][b],
                      hit, "incorrect assignment")
        fifth.require(enabled(path[15]) == a, hit-8, "enable bit")
        fifth.require(warning(path[15]) == (a and b), hit-8, "joint warning")
        if a and b:
            fifth.require(path == real, hit, "actual trajectory")
        else:
            fifth.compare(real, path)
        starts = [start+t for t in range(18, 34) if fifth.clocked(path[t])]
        fifth.require(starts and starts[0] == hit+(10 if a and b else 2), hit,
                      "unexpected next start")
        settings.append(Setting(a, b, tuple(start+i for i in flips), enabled(path[15]),
                                fifth.alarm(path[23]), starts[0]))
    return Pair(hit, start+d, start+15, values,
                (real[8][7:9], real[16][7:9]), tuple(settings))


def encoded(x):
    """Only the sites used by the selector. Its mask starts at physical −6."""
    return "0000000"+f"{x & 1023:010b}"[::-1]


def exhaustive():
    """Independent scalar check of the full 21-cell cone at both writes."""
    count = {k: 0 for k in (1, 3, 4, 5, 7)}
    for x in range(1 << 21):
        if x % 8 not in (0, 3, 7):
            continue
        y = fifth.advance(x)
        z = fifth.advance(y)
        if z & 31 != 19:
            continue
        d = select(encoded(x), encoded(fifth.advance(x, 0, 2)))
        early = fifth.advance(x, 0, d-1)
        written = fifth.advance(early, d-1, d)
        fifth.require((early ^ written) & 16, x, "no first write")
        gate = fifth.advance(written ^ 16, d, 7)
        edited = fifth.advance(gate, 7)
        fifth.require(not gate & 1 and y & 3 == edited & 3 and edited % 8 in (0, 3, 7),
                      x, "initial comparison failed")
        previous = fifth.advance(y, 0, 6)
        real = fifth.advance(previous, 6, 7)
        fifth.require((real ^ previous) & 16 and (real >> 3 ^ previous >> 4) & 1 == 0,
                      x, "no second write or stale copy")
        for keep, state in ((False, edited), (True, y)):
            row = fifth.advance(state, 0, 7)
            fifth.require(row & 3 == 2, x, "second gate")
            for bit in (0, 1):
                result = fifth.advance((row & ~16) | (bit << 4), 7)
                hit = keep and bit == (real >> 4 & 1)
                fifth.require(result & 3 == 3 and (result & 31 == 19) == hit, x, "table")
        count[d] += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", type=lambda x: int(x, 0), default=3)
    parser.add_argument("--through", type=int, default=160)
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    if args.exhaustive:
        print("Verified cones by first date", exhaustive())
    alarms, quiet = watch(args.word, args.through)
    print("Warning ticks", alarms)
    print("Enabled comparisons with no change", quiet)
    for tick in alarms:
        if tick >= 15 and tick+8 <= args.through:
            print(replay(args.word, tick+8))
