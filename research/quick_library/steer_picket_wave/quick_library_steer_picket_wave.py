"""Follow a physical command through thirteen stationary Rule 30 gaps."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


# Pin 2 is listed first. The transmitting pin, at site 93, is last.
DATES = (656, 612, 568, 516, 464, 412, 360, 308, 256, 204, 152, 100, 48, 4)
PINS = tuple(7*j+2 for j in range(len(DATES)))


def seed(a, b, suffix=""):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("supply two bits")
    key = 0x211f492b8df0 | (a << 2) | (b << 3)
    pre = "".join("0" if i % 7 == 1 else "1" for i in range(94))
    return Row(pre+f"{key:0610b}"[::-1]+binary(suffix), 0, "1111101")


def replay(a, b, suffix="", *, cut=None, backend="auto", ticks=960):
    """Return the raw first low at each pin and the site's first 101."""
    if ticks < 659:
        raise ValueError("the positive trace needs ticks 0 through 658")
    row = seed(a, b, suffix)
    flip = None
    if cut is not None:
        if (a, b) != (1, 0) or cut not in PINS[1:]:
            raise ValueError("diagnostics use input 10 and one of the thirteen sending pins")
        flip = DATES[PINS.index(cut)], cut
    windows = sorted([(t, 0, 1) for t in range(ticks)] +
                     [(t, pin, 1) for t in range(0, ticks, 4) for pin in PINS])
    name, words = sample(row, windows, backend, flip=flip)
    first = {pin: None for pin in PINS}
    column = []
    for (t, pin, _), bit in zip(windows, words):
        if pin == 0:
            column.append(bit)
        elif bit == "0" and first[pin] is None:
            first[pin] = t
    active = (a, b) == (1, 0) and cut is None
    if (first[93] == 4) != bool(a or b):
        raise AssertionError("source NOR")
    if active and tuple(first.values()) != DATES:
        raise AssertionError(("pin timing", first))
    trace = "".join(column)
    hit = trace.find("101")
    if hit != (656 if active else -1) or first[2] != (656 if active else None):
        raise AssertionError(("report", hit, first))
    end = hit if active else ticks
    if trace[:end] != ("1001"*ticks)[:end]:
        raise AssertionError("early break")
    return name, first, hit if active else None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, choices=[0, 1])
    parser.add_argument("b", type=int, choices=[0, 1])
    parser.add_argument("--suffix", default="")
    parser.add_argument("--cut", type=int, choices=PINS[1:])
    args = parser.parse_args()
    print(replay(args.a, args.b, args.suffix, cut=args.cut))
