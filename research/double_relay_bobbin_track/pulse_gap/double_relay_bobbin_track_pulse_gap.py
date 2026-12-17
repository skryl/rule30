"""Growing waits between unclocked one-column Rule 30 visits.

Materialize only the exact western prefix needed for the requested
finite horizon. The preparation uses the primary dates, never the data.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import count

from research.general.rule30.rule30 import Row, binary


def stamp(i):
    if i < 0:
        raise ValueError("negative query")
    return 9*i*(i+1)


def probe(i):
    """Start date of the i-th designated question with carrier pulses."""
    if i < 0:
        raise ValueError("negative query")
    return 18*(i+1) + 19*i*(i+1)//2


def stations():
    """Transmit an 18-tick query spacing, then i+1 regular 19-tick spacings."""
    t = 0
    for i in count():
        yield t
        t += 18
        for _ in range(i+1):
            yield t
            t += 19


def wall(ticks, *, pairs=True, carrier=False):
    """Bits in outward order at 0, -1, ..., -ticks at the initial tick."""
    if ticks < 0:
        raise ValueError("negative horizon")
    center = (1 << (ticks + 1)) - 1
    for t in (stations() if carrier else map(stamp, count())):
        if t > ticks:
            break
        center ^= 1 << t
        if pairs and t + 8 <= ticks:
            center ^= 1 << (t+8)
    east = 0
    result = []
    for _ in range(ticks+1):
        result.append(str(center & 1))
        east, center = center, (center >> 1) ^ (center | east)
    return "".join(result)


def board(ticks, a=0, b=0, *, pairs=True, right="0"):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("two input bits required")
    return Row(wall(ticks, pairs=pairs)[::-1] + f"011{a}{b}00", -ticks, "0", right)


def installed(ticks, a=0, *, right="0"):
    """All three data gates and both interventions fit in 121 eastern sites."""
    if a not in (0, 1):
        raise ValueError("the input is a bit")
    v = 117382 if a else 117398
    return Row(wall(ticks, carrier=True)[::-1] + f"{v:0121b}"[::-1],
               -ticks, "0", right)


@dataclass(frozen=True)
class Visit:
    start: int
    data: int
    last: int


def visits(column, *, carrier=False):
    """Read exact marker starts, a data bit and final marker per cluster.

    Keep only those clusters for which the full +10 lookahead is present.
    """
    binary(column)
    active = [
        Visit(t, int(column[t+3]), t+8 if column.startswith("110", t+8) else t)
        for t in range(len(column) - 10)
        if column.startswith("110", t) and (t < 8 or not column.startswith("110", t-8))
    ]
    if not carrier:
        return active
    starts = {v.start for v in active}
    return [v for v in active if v.start - 18 in starts]


def experiment(row, ticks, replacements=None, *, carrier=False):
    """Exact ordinary steps, except for requested single-cell diagnostics.

    Keys are zero-based visit indices. Detection of each primary 110
    finishes on its gate date. The replacement affects only site 3 then.
    """
    if ticks < 0:
        raise ValueError("negative horizon")
    replacements = {} if replacements is None else dict(replacements)
    if any(i < 0 or bit not in (0, 1) for i, bit in replacements.items()):
        raise ValueError("invalid replacement index or bit")
    x = sum(row[i] << (i+ticks) for i in range(-ticks, ticks+8))
    starts = set()
    trace = []
    windows = []
    gates = []
    for t in range(ticks+1):
        shift = ticks - t
        windows.append((x >> shift) & 255)
        trace.append(str(windows[-1] >> 2 & 1))
        if trace[-3:] == ["1", "1", "0"] and (
                t < 10 or trace[-11:-8] != ["1", "1", "0"]):
            starts.add(t-2)
        if t-2 in starts and (not carrier or t-20 in starts):
            value = windows[-1] >> 3 & 1
            actual = replacements.pop(len(gates), value)
            gates.append((t, value, actual))
            x ^= (actual ^ value) << (shift+3)
        x ^= (x >> 1) | (x >> 2)
    if replacements:
        raise ValueError("replacement outside the simulated visits")
    return "".join(trace), windows, gates


def replay(n, a=0, b=0, *, pairs=True, right="0", replacements=None, carrier=False):
    if n < 1:
        raise ValueError("need at least one visit")
    if carrier and not pairs:
        raise ValueError("carrier needs paired pulses")
    date = probe if carrier else stamp
    ticks = date(n-1)+10
    row = (installed(ticks, a, right=right) if carrier else
           board(ticks, a, b, pairs=pairs, right=right))
    column, windows, gates = experiment(row, ticks, replacements, carrier=carrier)
    reports = visits(column, carrier=carrier)
    if [v.start for v in reports] != [date(i) for i in range(n)]:
        raise AssertionError("primary markers disagree with the installation")
    for v, (t, generated, actual) in zip(reports, gates, strict=True):
        x = windows[v.start]
        u, w, z, s = (x >> i & 1 for i in (3, 4, 5, 6))
        if generated != (u & (w | z)) or v.data != actual or t != v.start + 2:
            raise AssertionError("generated or observed bit differs")
        if generated == actual:
            blocked = generated & (w ^ (z | s))
            expected = v.start + 8 * int(pairs and not blocked)
            if v.last != expected:
                raise AssertionError("unexpected second marker")
    return reports


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("a", type=int, choices=[0, 1], nargs="?", default=0)
    p.add_argument("b", type=int, choices=[0, 1], nargs="?", default=1)
    p.add_argument("-n", type=int, default=8)
    p.add_argument("--single", action="store_true")
    p.add_argument("--carrier", action="store_true",
                   help="keep the receiver active, using only the first input bit")
    p.add_argument("--right", default="0")
    p.add_argument("--replace", nargs=2, type=int, action="append",
                   metavar=("VISIT", "BIT"))
    args = p.parse_args()
    for v in replay(args.n, args.a, args.b, pairs=not args.single,
                    right=args.right, replacements=args.replace, carrier=args.carrier):
        print(v)


if __name__ == "__main__":
    main()
