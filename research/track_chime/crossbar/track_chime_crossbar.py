"""A pair of independent input sites, physical AND, and return signal.

The fixed eight-rule Latch runs on the literal inputs. The physical gate
predicts its terminal behavior for this family before command sampling.
"""

from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits, strip
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.general.rule30.rule30 import Row
from research.track_chime.vane.track_chime_vane import PAYLOAD, sweep
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.uniform.track_uniform import pack


def extra(m):
    if m < 0:
        raise ValueError("expected a nonnegative input index")
    return 191*4**m


def marker(r):
    if r < 0:
        raise ValueError("expected a nonnegative distance index")
    return 137*(r+1)


def deadline(r):
    return 201+65*((marker(r)-14)//19)


def digits(m, a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    return (strip(-16, 16)+bits(0x2a9c7f2a, 30)+
            bits(0x11100182+int(a)+16*int(b), 29)+"0"*(1024*extra(m)-2))


def install(m, r, a, b):
    word = digits(m, a, b)
    source = initial(latch(PAYLOAD), pack(word))
    if not source.data.startswith("1001"+word):
        raise AssertionError("literal header")
    return Row(source.data, marker(r)-20, left=strip(-157, 137)[::-1])


def outcome(m, a, b):
    p, w = 0, digits(m, a, b)
    for _ in range(10):
        p, w = sweep(p, w)
    if (p, w) == (0, "0"*(extra(m)+1)):
        return True
    if (p, w) != (1, "0000010010"+"0"*extra(m)):
        raise AssertionError("unexpected ten-sweep state")
    for _ in range(2*m+8):
        p, w = sweep(p, w)
    if (p, w) != (1, "0000010010") or sweep(*sweep(p, w)) != (p, w):
        raise AssertionError("live state did not reach the two-cycle")
    return False


def replay(m, r, a, b, *, force=None, backend="auto"):
    """One raw orbit through the deadline, optionally with one gate overwrite."""
    if force not in (None, 0, 1):
        raise ValueError("expected an optional bit")
    j = marker(r)
    d = int(a and b)
    seen = d if force is None else force
    flip = None if seen == d else (11, j+27)
    windows = [(t, 0, 1) for t in range(deadline(r)+1)]
    probes = [(0, j+30, 1), (0, j+34, 1), (11, j+27, 1)]
    probes.append((142, j-12, 4) if seen else (66, j+6, 32))
    order = sorted(windows+probes)
    engine, values = sample(install(m, r, a, b), order, backend, flip=flip)
    cells = dict(zip(order, values))
    direction = bits(8, 4) if seen else bits(0xaa9c7f2a, 32)
    if [cells[q] for q in probes] != [str(int(a)), str(int(b)), str(d), direction]:
        raise AssertionError("unexpected physical gate or marker")
    trace = "".join(cells[q] for q in windows)
    t = first(trace)
    if seen:
        if t is None or t < j:
            raise AssertionError(("wrong arrival", t))
    elif trace != "".join(strip(-25*t, 1) for t in range(len(trace))):
        raise AssertionError("station left the oscillator")
    return engine, t


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--distance", type=int, default=0)
    cli.add_argument("--full", action="store_true", help="include one-cell reversal controls")
    options = cli.parse_args()
    r = options.distance
    print("input sites", marker(r)+30, marker(r)+34, "gate at", marker(r)+27, "tick 11")
    for a, b in product((0, 1), repeat=2):
        print(a, b, "terminal", outcome(0, a, b), "engine, completion", replay(0, r, a, b))
        if options.full:
            print("  after gate flip", replay(0, r, a, b, force=1-a*b))
