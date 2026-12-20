"""A generated population delay releases a three-bit gate on a growing counter."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_cell as cell
from research.general.grid_revisit.grid_revisit_quart import Job, _launch, _parse, home
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Beat:
    count: int
    tick: int
    site: int
    pair: str
    output: int


def _counts(a, n, width, backend):
    base = Row("", right=home.word(0x1ca53f4, 26))
    windows = [(17*k, 17*k-width, width) for k in range(a, a+n+1)]
    return sample(base, windows, backend)[1]


def install(jobs, word, initial=0, count=0, backend="auto"):
    """The counter seed, data and return instructions are set independently."""
    if count < 0:
        raise ValueError("the initial counter must be nonnegative")
    a = Job(word)
    width = 34 * (count + len(word) + 4)
    meter, = _counts(count, 0, width, backend)
    y = home.load(cell.OPEN, _launch(a, meter, backend), backend)
    y = cell.tape(tuple(jobs), backend, y)
    return Row(y + cell.raw(initial), -len(y))


def gate(value, arrival):
    h, m, l = (value >> 2) & 1, (value >> 1) & 1, value & 1
    return 1 ^ h ^ (l & (1-m) if arrival else m & (1-l))


def replay(jobs, word, initial=0, count=0, *, override=False, backend="auto"):
    jobs = tuple(jobs)
    row = install(jobs, word, initial, count, backend)
    t, s = 0, initial
    windows, expected, visits = [], [], []

    def observe(tick, site, data):
        windows.append((tick, site, len(data)))
        expected.append(data)

    for a in jobs:
        observe(t, 0, cell.raw(s))
        s = a.table[a.measured(s)]
        t += a.duration + 1587
    observe(t, 0, cell.raw(s))
    t += 1425 + 714 * len(word)
    j = -970 - 114 * len(word)
    width = j - t - row.start
    if width != 34 * (count + len(word) + 4):
        raise AssertionError("bad meter window")

    # Only the replay checker computes the expected population.
    delay = word.count("1") + s
    counters = _counts(count, delay, width, backend)
    for k, counter in enumerate(counters):
        contact = k == delay
        v = count + k
        tick, site = t + 17*k, j + 17*k
        observe(tick, site-width, counter)
        observe(tick+7, site+2, f"{(v ^ 1) % 8:03b}")
        pair = "00" if contact else "11"
        observe(tick+9, site+9, pair)
        output = gate(v, contact and not override)
        observe(tick+12, site+7, str(output))
        visits.append(Beat(v, tick+12, site+7, pair, output))
    change = (t + 17*delay + 9, j + 17*delay + 9) if override else None
    engine, checks = sample(row, windows, backend, flip=change)
    for window, actual, reference in zip(windows, checks, expected, strict=True):
        if actual != reference:
            raise AssertionError((window, actual[:48], reference[:48]))
    return engine, tuple(visits)


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("word")
    args.add_argument("--job", type=_parse, metavar="TABLE/K/BITS", action="append")
    args.add_argument("--initial", type=int, default=0)
    args.add_argument("--count", type=int, default=0)
    args.add_argument("--override", action="store_true", help="flip one selector cell at contact")
    app = args.parse_args()
    engine, visits = replay(app.job or (), app.word, app.initial, app.count, override=app.override)
    print(engine)
    for b in visits:
        print(f"count {b.count} pair {b.pair} gate {b.output} tick {b.tick} site {b.site}")


if __name__ == "__main__":
    main()
