"""A small listener for high Walker pulses on the literal Script installation.

The replay computes Walker dates and models whole B75 intervals by their
proved slot transition. For the observed cells it runs a raw Rule 30 step
in the exact light cone of the meter's output.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import clock
from research.forward_loom.b75_meter.forward_loom_b75_meter import PHASE, UNIT, packet
from research.general.rule30.rule30 import Row, binary
from research.track.origin.track_origin import dates

SITES = (-2, -1, 5, 6)
SILENCE = 7


def unpack(bits):
    """Read four cells, one tick after an aligned return."""
    idle, a, b, c = bits
    if idle:
        return SILENCE
    return (1, 6, 4, 5, 0, 3, 2, SILENCE)[a + 2*b + 4*c]


@lru_cache(maxsize=14)
def sample(slot, pulse):
    """Sites -3..7 on the pre-step row include the full output cone."""
    if not 0 <= slot < 7:
        raise ValueError("meter slot out of range")
    row = Row(("000" if pulse else "100") + packet(PHASE[slot]), -3)
    _, cells = row.cone(-2, 6, 1)
    return tuple(cells[j+2] for j in SITES)


class Listener:
    """At an aligned return, consume only the four post-step cells."""

    def __init__(self):
        self.synced = False
        self.unit = None
        self.matched = 0

    def observe(self, cells):
        d = unpack(cells)
        if d == SILENCE:
            return False
        if not self.synced:
            self.synced = True
            return False
        if self.unit is None:
            if d not in (1, 2, 4):
                raise ValueError("missing leading calibration gap")
            self.unit = d
        digit = self.unit**2*d % 7
        hit = self.matched == 3 and digit == 4
        if digit == 4:
            self.matched = 1
        elif digit == 3 and self.matched in (1, 2):
            self.matched += 1
        else:
            self.matched = 0
        return hit


@dataclass(frozen=True)
class Visit:
    command: int
    date: int
    sample: tuple
    unit: int | None
    alarm: bool


def replay(payload, word, commands=400):
    """Return each edited slot. Quiet slots do not change the listener."""
    if len(binary(payload)) % 7 != 3 or not binary(word).startswith("00"):
        raise ValueError("need a tuned payload and a leading pair of zeros")
    receiver = Listener()
    previous = 0
    for i, (event, date) in enumerate(zip(clock(payload, word, commands),
                                          dates(payload, word, commands), strict=True)):
        if event.head != "1":
            continue
        date += UNIT - 1
        steps, remainder = divmod(date-previous, UNIT)
        if remainder or steps < 1:
            raise AssertionError("unaligned interval")
        cells = sample(steps % 7, True)
        alarm = receiver.observe(cells)
        previous = date
        yield Visit(i, date, cells, receiver.unit, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--payload", default="010")
    parser.add_argument("--commands", type=int, default=400)
    parser.add_argument("words", nargs="*", default=["00000", "00100"])
    options = parser.parse_args()
    for w in options.words:
        events = list(replay(options.payload, w, options.commands))
        hits = [e.command for e in events if e.alarm]
        print(w, "pulses", len(events), "unit", events[-1].unit, "confirmations", hits)
