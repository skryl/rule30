"""Rule 30 release key, mode, three-bit control and two-bit accumulator."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial_meter_pads as pads
from research.track.spool.spindle_axle_dial_meter_guard import bits

PERIOD = 12288
COMMANDS = ("high", "both", "dec", "both", "hold", "high", "dec", "high")


class Word(NamedTuple):
    tick: int
    key: int
    mode: int
    register: int
    accumulator: int

    @property
    def command(self):
        return COMMANDS[self.register] if self.key and self.mode else None


def layout(count, register, accumulator=0, *, key=1, mode=1, payload=0):
    """Prepare one finite patch between a checkerboard and a blank ray."""
    if register not in range(8) or accumulator not in range(4):
        raise ValueError("expected a three-bit control and a two-bit accumulator")
    if (key | mode | payload) not in (0, 1):
        raise ValueError("expected binary key, mode and payload")
    hi, mid, low = f"{register:03b}"
    left = pads.lower(f"{accumulator:02b}{hi}{mid}{mode}{low}", key)
    extra = bits(pads.PAD, 20)*payload
    data = left + extra + pads.source(count)
    return Row(data, 56-len(left), "10")


def decode(t, word):
    return Word(t, int(word[6]), int(word[4]), int(word[2:4]+word[5], 2), int(word[:2], 2))


def observe(row, count, *, edits=(), backend="auto"):
    """Read the actual seven sites, applying any diagnostic edits after reading."""
    if count < 0:
        raise ValueError("expected a nonnegative count")
    ticks = [144+PERIOD*k for k in range(count+1)]
    flips = []
    for k, slot in edits:
        if not (0 <= k < count and 0 <= slot < 7):
            raise ValueError("expected a nonfinal visit and a slot from 0 through 6")
        flips.append((ticks[k], ticks[k]-137-slot))
    engine, samples = sample(row, [(t, t-143, 7) for t in ticks], backend, flips=flips)
    return engine, [decode(t, w) for t, w in zip(ticks, samples, strict=True)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("register", type=int)
    parser.add_argument("accumulator", nargs="?", type=int, default=0)
    for name, default in (("key", 1), ("mode", 1), ("payload", 0)):
        parser.add_argument("--"+name, type=int, default=default, choices=(0, 1))
    parser.add_argument("--edit", nargs=2, type=int, action="append", default=[],
                        metavar=("VISIT", "SLOT"))
    args = parser.parse_args()
    x = layout(args.count, args.register, args.accumulator, key=args.key,
               mode=args.mode, payload=args.payload)
    engine, observations = observe(x, args.count, edits=args.edit)
    print(engine)
    print("tick key mode q acc   action on the next interval")
    for i, w in enumerate(observations):
        suffix = "end" if i == args.count else w.command or "other mode"
        if any(k == i for k, slot in args.edit):
            suffix = "edit after sample"
        print(*w, " ", suffix)
