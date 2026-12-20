"""Repeated conditional writes in two ordinary Rule 30 runs.

The offline search composes ray traces as packed integers. The replay
uses a fresh spatial simulation of each fully installed initial row.
"""

import argparse
from dataclasses import dataclass

from research.general.grid_feedback import grid_feedback as feedback
from research.general.grid_wire import grid_wire as wire


DEMO = "".join(f"{c:08b}" for c in b"RULE 30")
ACTIVE = "0" * 25
HELD = "1" + "0" * 24
KEY = 0x96
ARGS = "01110"


def initial(record, suffix):
    """A data bit toggles site -76-2i. Every interleaved switch is zero."""
    return feedback.install(KEY, ARGS, "".join("0" + c for c in record) + suffix)


def rays(row, cut, end):
    """Time traces on the two rays immediately east of cut."""
    a = b = 0
    for t, r in enumerate(wire.run(row, end, cut + 1, cut + 2 + end)):
        a |= r[cut + 1 + t] << t
        b |= r[cut + 2 + t] << t
    return a, b


def advance(pair, raw, mask):
    """Append one ray to the west by XOR integration in packed time."""
    a, b = pair
    z = ((a | b) << 1) & mask
    shift = 1
    while shift < mask.bit_length():
        z ^= (z << shift) & mask
        shift <<= 1
    return (z ^ mask if raw else z), a


def seek(active, held, cut, t, d, mask):
    """Enumerate a shared prefix. The last five bits are forced by active."""
    width = cut - (3 - t)
    goal = 1 - d
    if width < 0:
        raise ValueError("the candidate overlaps the fixed data")
    for code in range(1 << width):
        prefix = f"{code:0{width}b}" if width else ""
        x, y = active, held
        for k, digit in enumerate(prefix):
            raw = int(digit) ^ int((cut - k) % 7 == 0)
            x = advance(x, raw, mask)
            y = advance(y, raw, mask)
        for j, want in zip(range(3, -2, -1), (1, 0, goal, goal, goal)):
            # A fresh ray's initial bit affects the entire trace by XOR.
            w, old = advance(x, 0, mask)
            raw = (w >> t & 1) ^ want
            x = (w ^ mask if raw else w), old
            y = advance(y, raw, mask)
            if y[0] >> t & 1 != (0 if j == 3 else want):
                break
            prefix += str(raw ^ int((j - t) % 7 == 0))
        else:
            return x, y, prefix
    raise LookupError(f"no common extension at tick {t} with {width} free bits")


@dataclass(frozen=True)
class Trial:
    active: str
    held: str
    suffix: str
    word: str
    spacing: int

    def dates(self):
        start = 79 + 2 * len(self.active)
        return [start + (i + 1) * self.spacing - 4 for i in range(len(self.word))]


def build(word=DEMO, active=ACTIVE, held=HELD, spacing=16):
    """Greedy fixed-clock search. It may fail on a different request."""
    if not word or not active or len(active) != len(held) or active == held:
        raise ValueError("supply two distinct equal-length records and a nonempty target")
    if not 5 <= spacing <= 24:
        raise ValueError("select a spacing from 5 to 24")
    wire.binary(active + held + word)
    dates = Trial(active, held, "", word, spacing).dates()
    mask = (1 << (dates[-1] + 1)) - 1
    cut = -75 - 2 * len(active)
    x, y = (rays(initial(w, ""), cut, dates[-1]) for w in (active, held))
    suffix = ""
    for t, d in zip(dates, map(int, word)):
        x, y, more = seek(x, y, cut, t, d, mask)
        cut -= len(more)
        suffix += more
    return Trial(active, held, suffix, word, spacing)


def replay(trial):
    """Check both real orbits, without ray integration or online changes."""
    dates = trial.dates()
    want = dict(zip(dates, map(int, trial.word)))
    out = []
    rows = [wire.run(initial(w, trial.suffix), dates[-1] + 2, -4, 6)
            for w in (trial.active, trial.held)]
    for t, (x, y) in enumerate(zip(*rows)):
        if t in want:
            a = 1 - want[t]
            if x.read(3, 5) != (1, 0, a, a, a) or y.read(3, 5) != (0, 0, a, a, a):
                raise AssertionError(("unexpected gate inputs", t, x.read(3, 5), y.read(3, 5)))
        if t - 1 in want:
            d = want[t - 1]
            if (x[2], y[2]) != (d, 1 - d):
                raise AssertionError(("bad transfer", t))
        if t - 2 in want:
            d = want[t - 2]
            if (x[1], y[1]) != (d, 1 - d):
                raise AssertionError(("bad later write", t))
            out.append((t, x[1], y[1]))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", default=DEMO)
    parser.add_argument("--active", default=ACTIVE)
    parser.add_argument("--held", default=HELD)
    parser.add_argument("--spacing", type=int, default=16)
    parser.add_argument("--suffix", action="store_true", help="show the common toggle word")
    args = parser.parse_args()
    trial = build(args.word, args.active, args.held, args.spacing)
    steps = replay(trial)
    print(f"Shared suffix of {len(trial.suffix)} toggles")
    if args.suffix:
        print(trial.suffix)
    print(f"{len(steps)} writes at site 1 from tick {steps[0][0]} to {steps[-1][0]}")
    print("Toggle", "".join(str(x) for _, x, _ in steps))
    print("Hold  ", "".join(str(y) for _, _, y in steps))


if __name__ == "__main__":
    main()
