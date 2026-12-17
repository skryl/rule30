"""Translate a moving Holly Four shell into an Apex packet."""

from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.holly_four.hidden_tile_holly_four import words

ARRIVE = (0, 3, 11, 6, 5, 10, 13, 12, 14, 7, 4, 15, 1, 2, 9, 8)
TICKS, SITE = 443, -170
LAND = ((431285, 19, 13),)*7 + (
    (1431, 11, 11),
    (200, 10, 11),
    (1648, 11, 11),
    (681, 10, 11),
    (516616, 19, 13),
    (467866, 19, 13),
    (329524, 19, 13),
    (5467, 13, 13),
) + ((SPIN, 23, 16),)*16


def _clock(state, ticks):
    trace = []
    for _ in range(ticks):
        trace.append(state & 3)
        state ^= (state >> 1) | (state >> 2)
    return state, tuple(trace)


@lru_cache(maxsize=1)
def controls():
    """Synthesize the common command once using a reference packet."""
    seed = int(words()[0][0][::-1], 2)
    state, blocks = seed, []
    for q, width, ticks in LAND:
        state, trace = _clock((state << width) | q, ticks)
        blocks.append((word(q, width), trace))
    face = ""
    for patch, trace in reversed(blocks):
        face = preload(face, len(trace), trace, "python") + patch
    width = len(face)
    raw = int(face[::-1], 2)
    _, trace = _clock(raw | (seed << width), TICKS)
    return face, trace


def supply(target, backend="auto"):
    """Place the shared 613-cell command below a Four packet."""
    face, trace = controls()
    return preload(target, TICKS, trace, backend) + face


def replay(i, target="", *, right="0", backend="auto"):
    """Read both the returned shell and the entire chosen continuation."""
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    west = supply(target, backend)
    row = Row(west + words()[0][i], -len(west), right=right)
    j = ARRIVE[i]
    points = [(TICKS, SITE-len(target), len(target)+WIDTHS[j])]
    actual, (end,) = sample(row, points, backend)
    if end != target+word(PHASES[j], WIDTHS[j]):
        raise AssertionError(("landing", i, end))
    return actual, j


if __name__ == "__main__":
    for phase in range(16):
        name, landed = replay(phase, "11000101")
        print(f"{name} {phase:2} -> {landed:2}")
