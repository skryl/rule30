"""Delayed conditional arithmetic on the same rays that started a Duet bank."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_loop as loop
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import sample


class Entry(NamedTuple):
    round: int
    tick: int
    high: int
    first: int
    result: int
    second: int
    next_result: int


class Report(NamedTuple):
    engine: str
    moving: tuple[tuple[int, int], ...]
    earlier: tuple[Entry, ...]


def observe(count, bank, steps, until, *, short=True, edit=False, backend="auto"):
    """Sample even rounds of the first pair and moving decisions in one cone.

    A diagnostic edit acts only on the high cell at the last appointment,
    after it has been sampled. The moving decisions are read through that tick.
    """
    if until < 0 or until % 2 or until > count:
        raise ValueError("supply an even round reached by the initial register")
    row = loop.board(count, bank, steps, short=short)
    stages = tuple(loop.schedule(count, bank, steps, short))
    start = stages[0]

    def window(j, offset):
        return start.window(464*j+8+offset, -14, 6)

    last, site, _ = window(until, 0)
    visits = tuple(stage.window(8, -10, 1)
                   for stage in stages if stage.start+8 <= last)
    queries = sorted([*visits, *(window(j, dt) for j in range(0, until+1, 2)
                                 for dt in range(3))])
    engine, raw = sample(row, queries, backend, flip=(last, site+4) if edit else None)
    data = dict(zip(queries, raw, strict=True))
    earlier = []
    for j in range(0, until+1, 2):
        before, after, later = (data[window(j, dt)] for dt in range(3))
        if before[5] != "1":
            raise AssertionError("old command is outside the two intended instructions")
        earlier.append(Entry(
            j, window(j, 0)[0], int(before[4]), int(before[2:4], 2), int(after[2:4], 2),
            int(after[:2], 2), int(later[:2], 2),
        ))
    return Report(engine, tuple((w[0], int(data[w])) for w in visits), tuple(earlier))


def pulse(bit, value):
    return 3-value if bit else (value+1) % 4


def check(report, count, bank, *, edit=False):
    """Check both arithmetic updates after sampling the orbit."""
    state = count
    for _, high in report.moving:
        if high != int(state > 0):
            raise AssertionError("moving bank chose the wrong sign")
        state = (bank.positive if high else bank.zero).count("1")
    for i, sample_entry in enumerate(report.earlier):
        j, _, high, first, result, second, next_result = sample_entry
        if (j, high, first) != (2*i, int(2*i < count), 3-i % 4):
            raise AssertionError("old pair or receiver phase mismatch")
        bit = high ^ (edit and i == len(report.earlier)-1)
        if result != pulse(bit, first):
            raise AssertionError("wrong instruction on the first receiver pair")
        if j % 8 == 6:
            if second != 2*int(j % 16 == 6) or next_result != pulse(bit, second):
                raise AssertionError("wrong instruction on the second receiver pair")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int, help="initial count, a multiple of 427 in short mode")
    parser.add_argument("until", type=int, help="final even round to read on the first pair")
    parser.add_argument("--bank", default="0,1", help="one repeated pair of words POSITIVE,ZERO")
    parser.add_argument("--steps", type=int, default=4, help="number of installed banks to observe")
    parser.add_argument("--full", action="store_true", help="use the longer loader for arbitrary counts")
    parser.add_argument("--edit", action="store_true", help="invert the last old high as a diagnostic")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    bank = Banks(*args.bank.split(","))
    report = observe(args.count, bank, args.steps, args.until,
                     short=not args.full, edit=args.edit, backend=args.backend)
    check(report, args.count, bank, edit=args.edit)
    print(report.engine)
    for tick, high in report.moving:
        print("moving high", high, "tick", tick)
    print("last old tap", report.earlier[-1])


if __name__ == "__main__":
    main()
