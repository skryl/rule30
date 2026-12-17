"""Two raw bead trains, a stationary comparison and a fixed last-bead detector."""

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

TICKS = 64
START = -64
WIDTH = 67


def unary(x):
    """The extra head bead ensures even zero has a final comparison."""
    if x < 0:
        raise ValueError("expected a nonnegative register")
    return "1" * (x + 1)


def seed(b, c, word=0):
    """Load independent finite bit strings at offsets 57 and 59 of each slot.

    The two tails are fixed. Site 1 carries the low bit of word. No
    comparison result or zero date is supplied to the encoder.
    """
    if word < 0:
        raise ValueError("expected a nonnegative right word")
    size = 2 + 256 * max(len(binary(b)), len(binary(c)))
    timeline = (1 << size) - 1
    for train, slot in ((b, 57), (c, 59)):
        for n, bit in enumerate(train):
            if bit == "1":
                timeline ^= 1 << (TICKS*n + slot)

    # Adjacent time columns, with physical time zero in the low bit.
    # Each inverse step loses one valid bit at the far end.
    u, v = timeline, timeline ^ (timeline >> 1)
    left = []
    for _ in range(size):
        left.append("1" if u & 1 else "0")
        u, v = v, (v >> 1) ^ (u | v)
    return Row("".join(reversed(left)) + f"{word:b}"[::-1], 1-size, left="10")


def install(x, y, word=0):
    """Inclusive natural countdowns as in Rule30.Double.Live.prepare."""
    return seed(unary(x), unary(y), word)


def detector(y=False):
    """Word on sites -64 through 2 when X empties and next Y occupancy is y."""
    return ("0" if y else "1") + "01"*31 + "1000"


def probe(raw):
    """Four-site version on the same input family. Return None without an alarm."""
    if len(raw) != WIDTH:
        raise ValueError("expected a window from site -64 through site 2")
    if raw[64] == raw[66] == "0" and raw[2] == "1":
        return raw[0] == "0"
    return None


@dataclass(frozen=True)
class Replay:
    beads: tuple
    comparisons: tuple
    events: dict


def replay(row, commands, backend="auto"):
    """Read a single uninterrupted orbit for the requested number of commands.

    Each comparison is (both occupied, equal occupancy, both empty).
    Event values are the next Y bit. Both detectors are checked at every
    tick, including all phases before and after each comparison.
    """
    if commands < 0:
        raise ValueError("expected a nonnegative number of commands")
    if not commands:
        return Replay((), (), {})
    windows = ((t, START, WIDTH) for t in range(TICKS*commands))
    _, samples = sample(row, windows, backend)
    words = {detector(y): y for y in (False, True)}
    events = {}
    for t, raw in enumerate(samples):
        event = words.get(raw)
        if event != probe(raw):
            raise ValueError(f"literal and four-site detectors disagree at tick {t}")
        if event is not None:
            events[t] = event
    beads = []
    comparisons = []
    for t in range(0, len(samples), TICKS):
        beads.append((samples[t+57][64] == "0", samples[t+59][64] == "0"))
        comparisons.append((samples[t+61][65] == "1", samples[t+61][66] == "1",
                            samples[t+63][66] == "1"))
    return Replay(tuple(beads), tuple(comparisons), events)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--word", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if min(args.x, args.y, args.word) < 0:
        parser.error("both registers and the right word must be nonnegative")
    row = install(args.x, args.y, args.word)
    rounds = max(args.x, args.y)+2
    result = replay(row, rounds, args.backend)
    print(f"Patch {len(row.data)} cells starting at {row.start}")
    print(f"Checked {TICKS*rounds} ticks")
    for t, y in result.events.items():
        print(f"Tick {t}  " + ("X first" if y else "Simultaneous"))
    if not result.events:
        print("Y first")


if __name__ == "__main__":
    main()
