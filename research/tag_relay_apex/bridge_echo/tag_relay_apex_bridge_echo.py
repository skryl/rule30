"""Compare two full stationary sensor columns on the same program."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT, SITE
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import DEMO, table
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, compile as bridge
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import command
from research.tag_relay_apex.selvedge_wide.tag_relay_apex_selvedge_wide import suffix, timing


@dataclass(frozen=True)
class Report:
    ticks: int
    visits: tuple
    phases: tuple
    differences: tuple


def predict(i, a, scripts):
    """Return (phase pairs, visit dates, expected disagreement dates)."""
    if i not in range(16) or a not in range(16):
        raise ValueError("expected two phases in 0..15")
    visits, phases = [EVENT], [(i, a)]
    for script in scripts:
        op = command(script)
        i, a = op.state(i), op.state(a)
        phases.append((i, a))
        visits.append(visits[-1]+op.cost)
    return (tuple(phases), tuple(visits),
            tuple(t for t, (u, v) in zip(visits, phases) if (u == 5) != (v == 5)))


def compare(i, a, scripts, *, extension=0, backend="auto"):
    """Replay through the final read and 2,421 cells of common stock."""
    scripts = tuple(scripts)
    phases, visits, expected = predict(i, a, scripts)
    _, landing = timing(scripts, extension)
    ticks = landing+662+2421
    windows = [(t, SITE, 1) for t in range(ticks)]

    def column(label):
        row = suffix(scripts, label, extension, backend)
        return "".join(sample(row, windows, backend)[1])

    x, y = column(i), column(a)
    if len(x) != ticks or len(y) != ticks:
        raise AssertionError("incomplete trace")
    for t, (u, v) in zip(visits, phases):
        if (x[t], y[t]) != (str(int(u == 5)), str(int(v == 5))):
            raise AssertionError(("wrong raw sample", t, u, v, x[t], y[t]))
    observed = tuple(t for t, (p, q) in enumerate(zip(x, y)) if p != q)
    if observed != expected:
        raise AssertionError(("column disagreement", observed, expected))
    return Report(ticks, visits, phases, observed)


def replay(i=1, a=0, tables=(DEMO,), **options):
    """Compile a list of arbitrary maps and check every sensor tick."""
    tables = tuple(tuple(f) for f in tables)
    report = compare(i, a, tuple(map(bridge, tables)), **options)
    if report.visits != tuple(EVENT+n*FULL_COST for n in range(len(tables)+1)):
        raise AssertionError("compiled times disagree")
    for n, f in enumerate(tables):
        if report.phases[n+1] != tuple(f[v] for v in report.phases[n]):
            raise AssertionError(("compiled map", n))
    return report


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("i", type=int, nargs="?", default=1)
    parser.add_argument("a", type=int, nargs="?", default=0)
    parser.add_argument("tables", type=table, nargs="*", help="16 hex digits per table")
    args = parser.parse_args()
    print(replay(args.i, args.a, args.tables or (DEMO,)))
