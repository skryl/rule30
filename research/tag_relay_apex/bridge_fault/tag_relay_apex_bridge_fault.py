"""Stationary table stream with independent early and late single-cell losses."""

from argparse import ArgumentParser
from dataclasses import dataclass, field

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import AT, COMMANDS, SITE as OUTPUT, west
from research.hidden_tile.holly_apex_retry.hidden_tile_holly_apex_retry import VALUES, table
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beat.tag_relay_apex_beat import SITE
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST as L, board, compile
from research.tag_relay_apex.launch.tag_relay_apex_launch import pulse
from research.tag_relay_apex.loss_detect.tag_relay_apex_loss_detect import detect, test

CHANGES = (2102, 2104, 2105, 2115, 2120, 2122, 2124, 2126, 2127, 2128,
           2130, 2131, 2132, 2134, 2136, 2137, 2143, 2145, 2147)
PROBES = 372
WINDOW = 2109+395*PROBES+29


@dataclass(frozen=True)
class Trace:
    engine: str
    phases: tuple
    generated: tuple
    damaged: tuple
    intact: tuple
    accepted: tuple
    column: str = field(repr=False)


def check(row, i, tables, early, late, *, backend="auto"):
    """Every scheduled late clear in these fixtures hits a verified high.

    orbit_fast samples the four emitted cells before intervention. A requested
    early clear on an ordinary word leaves it unchanged. A separate observation
    checks the pre-fault bit for every nontrivial flip used by the simulator.
    """
    n = len(tables)
    early, late = frozenset(early), frozenset(late)
    if not n or not early <= set(range(n)) or not late <= set(range(n-1)):
        raise ValueError("early losses need a launch and late losses need a successor")
    phases = [i]
    for k, f in enumerate(tables[:-1]):
        j = f[phases[-1]]
        phases.append(3 if k in late and j == 5 else j)

    end = (n-1)*L+WINDOW
    windows = [(t, SITE, 1) for t in range(end)]
    checks, changes, generated = {}, [], []
    for k, p in enumerate(phases):
        base = L*k
        packet = "0110" if p == 5 else "0000"
        generated.append(packet)
        checks[base, 0] = word(PHASES[p], WIDTHS[p])
        checks[base+662, -645] = pulse(p)
        checks[base+2066, -877] = packet
        if k in early and p == 5:
            changes.append((base+2066, -876))
        if k in late:
            checks[base+AT, OUTPUT] = "1"
            changes.append((base+AT, OUTPUT))
    windows.extend((t, x, len(s)) for (t, x), s in checks.items())
    windows.sort()
    engine, samples = sample(row, windows, backend, flips=changes)
    for (t, j, _), s in zip(windows, samples, strict=True):
        if j != SITE and checks[t, j] != s:
            raise AssertionError(("raw", t, j, checks[t, j], s))
    col = "".join(s for (_, j, _), s in zip(windows, samples) if j == SITE)
    if len(col) != end:
        raise AssertionError("incomplete fixed-site replay")
    issued = [k for k, p in enumerate(phases) if p == 5]
    broken = tuple(L*k+2104 for k in issued if k in early)
    intact = tuple(L*k+2109 for k in issued if k not in early)
    both = tuple(L*k+2104 for k in issued)
    for dense in (False, True):
        if test(col, PROBES, True, dense=dense) != broken:
            raise AssertionError("wrong damaged reports")
        if test(col, PROBES, False, dense=dense) != intact:
            raise AssertionError("wrong intact reports")
        if detect(col, PROBES, dense=dense) != both:
            raise AssertionError("wrong combined reports")
    return Trace(engine, tuple(phases), tuple(generated), broken, intact, both, col)


def counter(value=0, *, early=(2,), late=(0,), backend="auto"):
    """Begin at the last D pop, using Team A's unaltered all-open tape."""
    if value not in (0, 4):
        raise ValueError("use counter value 0 or 4")
    y = west(backend)
    i = VALUES.index(value)
    x = Row(y+word(PHASES[i], WIDTHS[i]), -len(y), right="1010")
    fs = tuple(table(op, k, True) for op, k in COMMANDS)
    return check(x, i, fs, early, late, backend=backend)


def collision(backend="auto"):
    """Apply both losses on one visit and compare the complete columns."""
    f = (5,)*16
    code = compile(f)
    tail = board(code, 5, backend=backend).data[:-WIDTHS[5]]
    x = board(code, 5, tail, right="1010", backend=backend)
    a = check(x, 5, (f, f), (), (0,), backend=backend)
    b = check(x, 5, (f, f), (0,), (0,), backend=backend)
    delta = tuple(t for t, (v, w) in enumerate(zip(a.column, b.column, strict=True)) if v != w)
    if delta != CHANGES:
        raise AssertionError(("unpredicted differences", delta))
    return a, b


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--counter", action="store_true")
    options = parser.parse_args()
    trials = (counter(0), counter(4)) if options.counter else collision()
    for trial in trials:
        print(trial, "ticks", len(trial.column))
