"""Read every local Track strobe in two recurrent Rule 30 executions."""

from argparse import ArgumentParser

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.moving_reel.spark.moving_reel_spark import clock, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PROGRAM = "01101"


def turn(phase, word):
    out = word[::2] if not phase else "".join(PROGRAM if c == "1" else "0" for c in word[1::2])
    return phase ^ (len(word) % 2), out


def pin(phase):
    """The two starting rows differ in just one cell."""
    def chars(a, stride):
        return "".join(str(bit(38+39*7+a+j*stride)) for j in range(143))
    return Row(str(phase), 9, chars(8, -1), chars(10, 1))


def view(window):
    def z(j):
        return int(window[12+j])
    if not (z(6) and not z(8) and not z(-12)):
        return None
    size = (2 if z(7) else 3) if z(-10) else (6 if z(7) else 5)
    return z(9), "".join(str(z(j)) for j in (-5, -11, 5, 10, 0, 4)[:size])


def observations(row, begin, ticks, backend, *, edit=False):
    """The diagnostic edit at begin affects Rule 30 starting at begin+1."""
    windows = [(t, -12, 23) for t in range(begin, begin+ticks+1)]
    name, frames = sample(row, windows, backend, flip=(begin, 9) if edit else None)
    if edit:
        x = frames[0]
        frames[0] = x[:21]+str(1-int(x[21]))+x[22:]
    return name, tuple((t, state) for t, x in enumerate(frames) if (state := view(x)) is not None)


def replay(phase, ticks, backend="auto", *, delay=0, single=False):
    if phase not in (0, 1) or ticks < 0 or delay < 0 or (single and delay):
        raise ValueError("expected a binary phase and nonnegative times, with no delay in pin mode")
    phase = int(phase)
    if single:
        row, begin, tape = pin(phase), 0, "011"
    else:
        row = encode("0"*delay+str(phase), full=True)
        begin, tape = clock(delay)+13, PROGRAM
    name, seen = observations(row, begin, ticks, backend)
    if not seen or seen[0][0] != 0:
        raise AssertionError("missing initial strobe")
    goal = phase, tape
    last = -1
    for tick, state in seen:
        if tick-last > 7 or state != goal:
            raise AssertionError((tick, state, goal))
        goal = turn(*goal)
        last = tick
    if ticks-last >= 7:
        raise AssertionError("missing final strobe")
    return name, seen


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int, choices=(0, 1))
    parser.add_argument("--ticks", type=int, default=1100)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--pin", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, seen = replay(args.phase, args.ticks, args.backend, delay=args.delay, single=args.pin)
    print(name, len(seen)-1, "turns")
    for t, (p, w) in seen[:9]:
        print(t, p, w)
