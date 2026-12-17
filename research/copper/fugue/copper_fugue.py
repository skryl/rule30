"""A fixed library of 256 paired words for an eight-phase latch.

Construct the two addresses independently, with no queue evolution. The
small reference checks in the tests execute the source separately.
"""
from functools import lru_cache
from typing import NamedTuple

from research.copper.loom.copper_loom import station
from research.copper.loom_lace.copper_loom_lace import address
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.general.rule30.rule30 import binary

TERMINAL = "10000000"
LOOP = "10000000" "00100000" "00001000" "00000000" "00100000"


@lru_cache(maxsize=32)
def tiles(payload):
    rules = latch(payload).program.rules
    return tuple(
        (top, "".join(rule for flag, rule in zip(top, rules) if flag == "1"))
        for top in (f"{i:08b}" for i in range(256))
    )


def tracks(payload, tape, proposed):
    binary(proposed)
    binary(tape)
    if len(proposed) % 8:
        raise ValueError("expected complete eight-bit blocks")
    bank = tiles(payload)
    blocks = [bank[int(proposed[i:i+8], 2)] for i in range(0, len(proposed), 8)]
    return "".join(top for top, _ in blocks) + TERMINAL, tape + "".join(foot for _, foot in blocks)


class Geometry(NamedTuple):
    period: int
    moment: int
    first: int
    second: int

    @property
    def due(self):
        return self.moment + 50 + 572 * self.first


def geometry(payload, tape, proposed):
    """Compute the initial geometry without comparing or simulating."""
    a, b = tracks(payload, tape, proposed)
    half = (sum(map(len, latch(payload).program.rules)) + len(tape) + 1) // 2
    period = 1 << (half + half.bit_length())
    unit = period << len(proposed)
    return Geometry(period, 429 * unit, station(17*unit + address(a)), station(17*unit + address(b)))
