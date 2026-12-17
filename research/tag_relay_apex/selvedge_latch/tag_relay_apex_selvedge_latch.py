"""Repeated edits at a stationary Apex contact and a terminal alarm query."""
import argparse

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT
from research.tag_relay_apex.flip.tag_relay_apex_flip import coordinate
from research.tag_relay_apex.overview.tag_relay_apex_land import MESSAGES, controls
from research.tag_relay_apex.overview.tag_relay_apex_return import period, turn
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import panel
from research.tag_relay_apex.selvedge_flip.tag_relay_apex_selvedge_flip import history
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance


def certificate(s, d):
    """Reproduce a complete receiver path in SelvedgeLatchCheck."""
    if s not in (0, 1) or d not in (0, 1):
        raise ValueError("expected two bits")
    face, trace = controls()
    state = int(face[::-1], 2) | (MESSAGES[14+s] << 369)
    for _ in range(4):
        state ^= (state >> 1) | (state >> 2)
    if state >> 368 & 1 != s:
        raise AssertionError("contact bit")
    state ^= (s ^ d) << 368
    width, mask, path = 399, (1 << 64)-1, 0
    for t, pair in enumerate(trace[4:]):
        if width < 2 or state & 3 != pair:
            raise AssertionError(("western boundary", s, d, t))
        keep, mask = advance(mask, state >> (width-2) & 3)
        path |= (keep + 8*mask) << (67*t)
        width += keep-2
        state ^= (state >> 1) | (state >> 2)
    j = 0 if d else 15
    if width < WIDTHS[j] or (state ^ PHASES[j]) & ((1 << WIDTHS[j])-1):
        raise AssertionError(("landing code", s, d))
    return path


def _execute(p, s, query, ops, backend):
    clocks, phases, checks, flips = [0], [14+s], {}, []
    date, site = coordinate(15)
    for op in ops:
        t = clocks[-1]
        checks[t+date, site] = word(MESSAGES[14+s], 38)
        at = (t+date+4, site+3)
        checks[at] = str(int(s))
        d = {".": s, "!": 1-s, "0": 0, "1": 1}[op]
        if s != d:
            flips.append(at)
        s = d
        clocks.append(t+period(15))
        phases.append(14+s)
    clocks.append(clocks[-1]+period(query))
    phases.append(turn(query, phases[-1]))
    return history(p, clocks, phases, checks, flips, backend)


def replay(s, q, ops, *, backend="auto"):
    """Compare ordinary evolution with changes at the repeated site 217."""
    if s not in (0, 1) or q not in (0, 1) or any(c not in ".!01" for c in ops):
        raise ValueError("expected two bits and a sequence from .!01")
    query = 5 if q else 6
    p = panel((15,)*len(ops)+(query,), backend)
    a = _execute(p, s, query, "."*len(ops), backend)
    b = _execute(p, s, query, ops, backend)
    changed = tuple(t for t, (i, j) in enumerate(zip(a.column, b.column)) if i != j)
    event = period(15)*len(ops)+period(query)+EVENT
    if changed != ((event,) if a.phases[-2] != b.phases[-2] else ()):
        raise AssertionError("unexpected raw column disagreement")
    return a, b, changed


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("initial", type=int)
    cli.add_argument("query", type=int)
    cli.add_argument("ops", help="keep (.), toggle (!), clear (0), set (1)")
    args = cli.parse_args()
    a, b, changed = replay(args.initial, args.query, args.ops)
    print("Ordinary", a.phases, "starts", a.hits)
    print("Edited  ", b.phases, "starts", b.hits)
    print("Raw column differences", changed)
