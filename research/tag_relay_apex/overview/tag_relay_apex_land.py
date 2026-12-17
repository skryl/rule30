"""Return all sixteen Apex messages to moving sixteen-state packets."""

from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_message import MESSAGES

ARRIVE = (2, 1, 10, 6, 13, 11, 8, 3, 7, 12, 9, 5, 4, 14, 15, 0)
TICKS, SITE = 260, -109
LAND = (
    (506793, 19, 13),
    (70467, 19, 13),
    (234614, 19, 13),
    (5467, 13, 13),
) + ((SPIN, 23, 16),)*13


def _clock(state, ticks):
    trace = []
    for _ in range(ticks):
        trace.append(state & 3)
        state ^= (state >> 1) | (state >> 2)
    return state, tuple(trace)


@lru_cache(maxsize=1)
def controls():
    """Synthesize the common command once using a reference packet."""
    state, blocks = MESSAGES[0], []
    for q, width, ticks in LAND:
        state, trace = _clock((state << width) | q, ticks)
        blocks.append((word(q, width), trace))
    face = ""
    for patch, trace in reversed(blocks):
        face = preload(face, len(trace), trace, "python") + patch
    width = len(face)
    raw = int(face[::-1], 2)
    _, trace = _clock(raw | (MESSAGES[0] << width), TICKS)
    return face, trace


def supply(target, backend="auto"):
    """Place the shared 369-cell landing command below the message."""
    face, trace = controls()
    return preload(target, TICKS, trace, backend) + face


def replay(i, target="", *, right="0", backend="auto"):
    """Read both the returned shell and the entire chosen continuation."""
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    west = supply(target, backend)
    row = Row(west + word(MESSAGES[i], 38), -len(west), right=right)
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
