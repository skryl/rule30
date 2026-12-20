"""Endless three-register control and its two-step intervention test."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import borrow_toggle_contact as contact
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial_meter_turn as turn

FIRST = 157
PERIOD = 12288


class Registers(NamedTuple):
    tick: int
    key: int
    mode: int
    control: int
    first: int
    second: int


def layout(x, y, script="R"):
    """One finite patch and two fixed periodic exteriors, no end pulse."""
    z = turn.layout(x, y, 0, script)
    return Row(z.data[:201-z.start], z.start, z.left, turn.bits(turn.PAD, 20))


def decode(tick, cells):
    # Moving-frame offsets 0,1 and 2,3 contain the two accumulators.
    return Registers(tick, int(cells[8]), int(cells[6]),
                     int(cells[4:6]+cells[7], 2), int(cells[2:4], 2), int(cells[:2], 2))


def observe(row, count, *, edits=(), flip_nor=False, backend="auto", script=None):
    """Read each visit and the stationary NOR. Edits follow that tick's sample."""
    if count < 0:
        raise ValueError("expected a nonnegative number of updates")
    ticks = [FIRST+PERIOD*k for k in range(count+1)]
    windows = [(1, 7, 1)]+[(t, t, 9) for t in ticks]
    flips = [(1, 7)] if flip_nor else []
    for k, slot in edits:
        if not (0 <= k < count and 0 <= slot < 9):
            raise ValueError("expected an earlier visit and a slot from 0 through 8")
        flips.append((ticks[k], ticks[k]+8-slot))
    if script is not None:
        end = 98+len(script)*288
        windows.extend((t, contact.write.SITE, len(contact.write.WORD)) for t in range(end+1))
        windows.sort()
    engine, samples = sample(row, windows, backend, flips=flips)
    nor, = (w for w in samples if len(w) == 1)
    data = (w for w in samples if len(w) == 9)
    words = [decode(t, w) for t, w in zip(ticks, data, strict=True)]
    if script is None:
        return engine, int(nor), words
    hits = tuple(t for (t, _, _), word in zip(windows, samples, strict=True)
                 if word == contact.write.WORD)
    return engine, int(nor), words, hits


def intervention(m=0, *, command=False, first=False, backend="auto"):
    """Return the three observations made on the same copy, before any edit."""
    if m < 0:
        raise ValueError("expected a nonnegative lap index")
    k = 32*m+7
    edits = []
    if command:
        edits.append((k, 3))
    if first:
        edits.append((k+1, 5))
    engine, nor, visits = observe(layout(0, 1), k+2, edits=edits, backend=backend)
    return engine, nor, visits[-3:]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, choices=[0, 1])
    parser.add_argument("y", type=int, choices=[0, 1])
    parser.add_argument("updates", type=int)
    parser.add_argument("--script", default="R")
    parser.add_argument("--edit", nargs=2, type=int, action="append", default=[],
                        metavar=("VISIT", "SLOT"))
    parser.add_argument("--flip-nor", action="store_true")
    args = parser.parse_args()
    row = layout(args.x, args.y, args.script)
    name, bit, visits, hits = observe(row, args.updates, edits=args.edit, flip_nor=args.flip_nor,
                                      script=args.script)
    print(name, "NOR", bit, "stationary READ hits", *hits)
    print("visit tick key mode q s u")
    for k, w in enumerate(visits):
        print(k, *w)
