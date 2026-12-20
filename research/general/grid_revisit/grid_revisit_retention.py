"""Read all retained words and verify the receiving cells' actual toggles."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_odometer as meter
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Report:
    engine: str
    tick: int
    taps: tuple[int, ...]
    patterns: tuple[str, ...]
    longest_wait: int


def taps(m, backend="auto"):
    """Find the rightmost change from the idle reference after 2**k beats."""
    if m < 1:
        raise ValueError("need at least one tap")
    base = Row("", right=meter.home.word(0x1ca53f4, 26))
    windows = [(17*n, -17*n, 34*n) for n in (2**k for k in range(m))]
    blocks = sample(base, windows, backend)[1]
    return tuple(block.rindex("1") - len(block) for block in blocks)


def _receivers(row, tick, site, rays, span, backend, flip=None):
    left, right = rays[-1]-1, rays[0]+1
    windows = [(tick+n, site+n+left, right-left+1) for n in range(span+1)]
    engine, cells = sample(row, windows, backend, flip=flip)
    values, commands = [], []
    for prev, curr in zip(cells, cells[1:]):
        bits, toggles = "", ""
        for j in rays:
            pos = j-left
            bit = prev[pos]
            changed = prev[pos-1] != curr[pos-1]
            if changed != ("1" in prev[pos:pos+2]):
                raise AssertionError("receiver did not apply the expected local rule")
            bits += bit
            toggles += str(int(changed))
        values.append(bits)
        commands.append(toggles)
    return engine, values, commands


def check(jobs, word, initial=0, m=4, offset=512, span=32, backend="auto"):
    """Observe every pair of m-bit inputs for span ticks, beginning after release."""
    if offset < 1 or span < 1:
        raise ValueError("offset and span must be positive")
    jobs = tuple(jobs)
    rays = taps(m, backend)
    # These times guide the observer only. Installation uses unevaluated jobs.
    state, start = initial, 1425 + 714*len(word)
    for q in jobs:
        state = q.table[q.measured(state)]
        start += q.duration + 1587
    elapsed = 17*(word.count("1") + state) + 12 + offset
    tick, site = start + elapsed, -970 - 114*len(word) + elapsed
    values, commands = [], []
    for count in range(2**m, 2**(m+1)):
        row = meter.install(jobs, word, initial, count, backend)
        engine, bits, changes = _receivers(row, tick, site, rays, span, backend)
        values.append(bits)
        commands.append(changes)
    if any(len(set(words)) != 2**m for words in zip(*values)):
        raise AssertionError("retained words ceased to form a permutation")
    longest = 0
    for b in range(2**m):
        for a in range(b):
            delta = b-a
            k = (delta & -delta).bit_length()-1
            if any(x[k] == y[k] for x, y in zip(values[a], values[b], strict=True)):
                raise AssertionError("the predicted tap failed to separate the inputs")
            for n, (x, y) in enumerate(zip(commands[a], commands[b], strict=True)):
                if x[k] != y[k]:
                    longest = max(longest, n)
                    break
            else:
                raise ValueError(f"no separating command seen for {a}, {b} yet, increase span")
    return Report(engine, tick, rays, tuple(bits[0] for bits in values), longest)


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("word")
    args.add_argument("--job", type=meter._parse, metavar="TABLE/K/BITS", action="append")
    args.add_argument("--initial", type=int, default=0)
    args.add_argument("--bits", type=int, default=4)
    args.add_argument("--offset", type=int, default=512)
    args.add_argument("--span", type=int, default=32)
    app = args.parse_args()
    report = check(app.job or (), app.word, app.initial, app.bits, app.offset, app.span)
    print(f"{report.engine}, tick {report.tick}, rays {report.taps}")
    print(" ".join(report.patterns))
    size = len(report.patterns)
    print(f"{size*(size-1)//2} pairs separated after at most {report.longest_wait} more ticks")


if __name__ == "__main__":
    main()
