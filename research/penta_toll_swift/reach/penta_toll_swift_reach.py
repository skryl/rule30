"""Replay a generated nonzero test, a fixed alarm and higher-slot effects."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import Row, binary
from research.penta_toll_swift.stream.penta_toll_swift_stream import advance, packed


class Run(NamedTuple):
    row: Row
    generated: int
    same_site: tuple
    countdown: tuple
    reports: tuple
    changed_reports: tuple


def board(counter, control, suffix="1"):
    """Literal counter at sites 0 and -1, control at -2, clock at 1 to 3."""
    if counter not in range(4) or control not in (0, 1):
        raise ValueError("counter must be in 0..3 and control in 0..1")
    return Row(binary(suffix)[::-1]+str(control)+format(counter, "02b")+"111", -len(suffix)-2)


def start(row):
    return int(row.data, 2)


def alarm(state):
    return state & (7 << 3) == 0


def replay(counter, control, suffix="1", ticks=32):
    if ticks < 3:
        raise ValueError("at least three ticks required")
    row = board(counter, control, suffix)
    width = max(5, len(suffix)+3)
    original = start(row)
    branch = original
    reports, changed_reports, countdown = [], [], []
    for t in range(ticks+1):
        if t == 1:
            generated = (original >> 5) & 1
            branch = original ^ (1 << 5)
        if alarm(original):
            reports.append(t)
        if t and alarm(branch):
            changed_reports.append(t)
        if t == 3:
            same_site = tuple((state >> 7) & 1 for state in (original, branch))
        if t % 2:
            countdown.append((original >> 3) & 3)
            if (original >> 5) & 1 != generated:
                raise RuntimeError("lost generated bit")
        original = advance(original, 1, width)
        branch = advance(branch, 1, width)
    return Run(row, generated, same_site, tuple(countdown), tuple(reports), tuple(changed_reports))


def witnesses(last, spacing=5, lower=1):
    """Return first observed differences on the two fixed odd grids.

    A natural comparison uses sites D*m. A separate run reverses one
    site at tick one, then samples sites D*m-1. All raw steps are taken.
    """
    if last < 2 or spacing < 1 or not spacing % 2 or lower < 1:
        raise ValueError("last slot at least two, odd positive spacing and positive lower bound required")
    width = max(last+1, 4)
    x = start(board(1, 1))
    y = start(board(0, 1))
    z = advance(x, 1, width) ^ (1 << 5)
    m = lower
    x = advance(x, m*spacing, width)
    y = advance(y, m*spacing, width)
    z = advance(z, m*spacing-1, width)
    ordinary = [None]*(last+1)
    generated = [None]*(last-1)
    while None in ordinary or None in generated:
        a, b, c = x, y, z
        for i in range(last+1):
            line = 1 << (i+3)
            if ordinary[i] is None and not a & line and b & line:
                ordinary[i] = m
            if 1 <= i < last and generated[i-1] is None and not a & (line << 1) and c & (line << 1):
                generated[i-1] = m
            a, b, c = (advance(s, 1, width) for s in (a, b, c))
        m += 1
        x, y, z = (advance(s, spacing, width) for s in (x, y, z))
    if any(t-lower >= 1 << (k+3) for k, t in enumerate(ordinary)):
        raise RuntimeError("late ordinary witness")
    if any(t-lower >= 1 << (k+3) for k, t in enumerate(generated, 2)):
        raise RuntimeError("late generated witness")
    return tuple(ordinary), tuple(generated)


def cycle(slot):
    """Direct finite-prefix orbit and maximal zero runs of the boundary slot."""
    if slot < 0:
        raise ValueError("nonnegative slot required")
    initial = state = packed("", slot+1)
    bits = []
    while True:
        bits.append(str((state >> (slot+3)) & 1))
        state = advance(state, 1, slot+1)
        if state == initial:
            break
    trace = "".join(bits)
    gap = (slot+4)//2
    if not trace.startswith("0"*gap+"1") or ("0"*gap) in (trace+trace)[1:len(trace)+gap-1]:
        raise RuntimeError("wrong reset phases")
    return trace


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--suffix", default="1", help="additional cells from -3 west, nearest first")
    parser.add_argument("--ticks", type=int, default=24)
    parser.add_argument("--last", type=int, default=32, help="last slot for the two seven-cell seeds")
    parser.add_argument("--spacing", type=int, default=5)
    parser.add_argument("--lower", type=int, default=1)
    parser.add_argument("--cycles", type=int, default=12, help="number of direct prefix periods")
    opts = parser.parse_args()
    try:
        print("Counter  Control  Seed  Generated  Site at tick 3  Reports")
        for q in range(4):
            for c in range(2):
                result = replay(q, c, opts.suffix, opts.ticks)
                print(q, c, result.row.data, result.generated, result.same_site, result.reports)
        print("After flipping only site -1 at tick one on seed 1101111")
        print("Reports", replay(1, 1, ticks=opts.ticks).changed_reports)
        ordinary, generated = witnesses(opts.last, opts.spacing, opts.lower)
        print("First ordinary differences by slot from 0 using 1101111 and 1100111")
        print(*ordinary)
        print("First generated differences by slot from 2 using the isolated change")
        print(*generated)
        print("Marker-only least periods from slot 0")
        print(*(len(cycle(k)) for k in range(opts.cycles)))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
