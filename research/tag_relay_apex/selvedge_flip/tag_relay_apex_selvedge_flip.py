"""Change one received message bit on a finite stationary Apex board."""
import argparse
from dataclasses import dataclass

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import detect
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT, SITE, START
from research.tag_relay_apex.flip.tag_relay_apex_flip import ALTERNATE, coordinate
from research.tag_relay_apex.overview.tag_relay_apex_message import MESSAGES
from research.tag_relay_apex.overview.tag_relay_apex_return import period, turn
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import panel, quiet


@dataclass(frozen=True)
class History:
    backend: str
    phases: tuple
    hits: tuple
    column: str


def history(p, clocks, phases, checks, flips=(), backend="auto"):
    """Check one physical history, sampling an edited tick before its toggle."""
    points = dict(checks)
    for t, i in zip(clocks, phases):
        points[t, 0] = word(PHASES[i], WIDTHS[i])
    windows = [(t, SITE, 1) for t in range(p.end_time+202)]
    windows.extend((t, j, len(s)) for (t, j), s in points.items())
    windows.sort()
    name, data = sample(p.board(phases[0]), windows, backend, flips=flips)
    raw = []
    for (t, j, _), s in zip(windows, data):
        if j == SITE:
            raw.append(s)
        elif s != points[t, j]:
            raise AssertionError(f"incorrect packet at tick {t}, site {j}")
    for t in range(p.landing, len(raw)):
        if int(raw[t]) != quiet(t-p.landing):
            raise AssertionError("incorrect release")
    column = "".join(raw)
    hits = detect(column)
    expected = tuple(t+START for t, i in zip(clocks, phases) if i == 5)
    if hits != expected or detect(column, dense=True) != hits:
        raise AssertionError("incorrect rolling alarm")
    return History(name, tuple(phases), hits, column)


def replay(ks, i, index, *, backend="auto"):
    """One supply and two runs, differing only at the selected message."""
    ks = tuple(ks)
    if (i not in range(16) or index not in range(len(ks))
            or any(k not in range(101) for k in ks)):
        raise ValueError("expected a phase 0..15, spin counts 0..100 and an in-range index")
    p = panel(ks, backend)
    clocks, ordinary, edited = [0], [i], [i]
    for j, k in enumerate(ks):
        clocks.append(clocks[-1]+period(k))
        ordinary.append(turn(k, ordinary[-1]))
        if j == index:
            edited.append((ALTERNATE[edited[-1]]+k) % 16)
        else:
            edited.append(turn(k, edited[-1]))
    t, site = coordinate(ks[index])
    touch = clocks[index]+t, site
    checks = {touch: word(MESSAGES[ordinary[index]], 38)}
    a = history(p, clocks, ordinary, checks, backend=backend)
    b = history(p, clocks, edited, checks, (touch,), backend)
    changed = tuple(t for t, (x, y) in enumerate(zip(a.column, b.column)) if x != y)
    expected = tuple(t+EVENT for t, r, s in zip(clocks, ordinary, edited)
                     if (r == 5) != (s == 5))
    if changed != expected:
        raise AssertionError("unexpected raw column disagreement")
    return a, b, changed


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("phase", type=int)
    cli.add_argument("index", type=int, help="zero-based command")
    cli.add_argument("spins", nargs="+", type=int)
    args = cli.parse_args()
    a, b, changed = replay(args.spins, args.phase, args.index)
    print("Ordinary", a.phases, "starts", a.hits)
    print("Edited  ", b.phases, "starts", b.hits)
    print("Raw column differences", changed)
