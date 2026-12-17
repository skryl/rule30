"""A fixed spatial word reporting phase five exactly at a visit."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import cone, sample
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import DEMO, EXTENSION, table
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, compile as bridge
from research.tag_relay_apex.overview.tag_relay_apex_lane import board, panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.selvedge_wide.tag_relay_apex_selvedge_wide import suffix, timing

LEFT = 149961
REGISTER = word(PHASES[5], WIDTHS[5])


@lru_cache(maxsize=2)
def pattern(backend="auto"):
    """Make the complete 149,990-bit marker independently of the program."""
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        return cone(board(5, backend=backend), -LEFT, 29)
    west = load(panel(16324), backend)
    if len(west) != LEFT:
        raise AssertionError("wrong common prefix length")
    return west + REGISTER


def detect(row, through, backend="auto"):
    """Reject rows that miss the 29 rightmost sites. Test all other sites on every survivor."""
    if through < 0:
        raise ValueError("negative final tick")
    engine, bits = sample(row, ((t, 0, len(REGISTER)) for t in range(through+1)), backend)
    possible = [t for t, u in enumerate(bits) if u == REGISTER]
    if not possible:
        return engine, ()
    target = pattern(backend)
    _, strips = sample(row, ((t, -LEFT, len(target)) for t in possible), backend)
    return engine, tuple(t for t, strip in zip(possible, strips) if strip == target)


def replay(i, tables=(DEMO,), *, backend="auto"):
    tables = tuple(tuple(f) for f in tables)
    scripts = tuple(map(bridge, tables))
    row = suffix(scripts, i, EXTENSION, backend)
    _, landing = timing(scripts, EXTENSION)
    through = landing + 3966 - LEFT
    engine, hits = detect(row, through, backend)
    labels = [i]
    for f in tables:
        labels.append(f[labels[-1]])
    expected = tuple(n*FULL_COST for n, label in enumerate(labels) if label == 5)
    if hits != expected:
        raise AssertionError((hits, expected))
    return engine, through, hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int, choices=range(16))
    parser.add_argument("tables", nargs="*", type=table)
    args = parser.parse_args()
    name, end, matches = replay(args.phase, args.tables or (DEMO,))
    print(f"Ticks 0 through {end} ({name}), sites {-LEFT} through 28")
    print(f"Phase-five matches {matches}")
