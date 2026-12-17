"""A two-cell receiver driven by its untouched Rule 30 east.

Each frame starts with an observation of site 2. The first low
is translated into a three-high pattern on site 0 without edits.
"""
from argparse import ArgumentParser
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.quick_library.steer_standby.quick_library_steer_standby import FILM, clock
from research.general.rule30.rule30 import Row, binary


def seed(payload):
    west = clock()
    return Row(west[:20][::-1]+"10"+binary(payload), -20, west[20:])


def paired(b, suffix=""):
    """Return payloads differing only at physical site 4."""
    return bits(0x3bd if b else 0x3ad, 10)[2:]+binary(suffix)


def replay(payload, frames=24, backend="auto"):
    """Sample the unmodified orbit, returning the first low visit and triple."""
    if frames <= 0:
        raise ValueError("frames must be positive")
    dates = [(t, 0, 1) for t in range(frames*18)]
    dates += [(18*k, -18, 21) for k in range(frames)]
    dates.sort()
    name, raw = sample(seed(payload), dates, backend)
    trace = "".join(w for (_, i, _), w in zip(dates, raw) if i == 0)
    miss = None
    for (t, i, _), word in zip(dates, raw):
        if i != -18:
            continue
        if word[:20] != bits(0x31b12, 18)+"10":
            raise AssertionError(("clock", t, word))
        if word[-1] == "0":
            miss = t//18
            break
        if trace[t:t+18] != FILM[4]:
            raise AssertionError(("beat", t, trace[t:t+18]))
    found = next((t for t in range(len(trace)-4) if trace[t:t+5:2] == "111"), None)
    if found != (None if miss is None else max(18*miss-2, 0)):
        raise AssertionError(("alarm", miss, found))
    return name, miss, found


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("payload", nargs="?", default=bits(0x38e6e45, 26)[2:])
    cli.add_argument("--frames", type=int, default=24)
    args = cli.parse_args()
    print(replay(args.payload, args.frames))
