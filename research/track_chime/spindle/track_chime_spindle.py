"""An unbounded literal input family with five-zero stationary detection.

The Steer marker is already present at initialization, so the observation
predicts the outcome rather than receiving a later generated command.
"""

from argparse import ArgumentParser

from research.general.orbits.orbits import first
from research.general.rule30.rule30 import Row
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.origin.track_origin import initial
from research.track.uniform.track_uniform import pack
from research.track_chime.vane.track_chime_vane import PAYLOAD, sweep

PLATE = 0x616731d99ced277392fc8e7f03e9c0c217
RIGHT = 0xaa9c7f2a
HEADER = 599
START = 604
SENSOR = 73


def base(j):
    return str(PLATE >> (j % 137) & 1)


def scale(m):
    if m < 0:
        raise ValueError("expected a nonnegative family index")
    return 1 << (13+612*m)


def marker(m):
    return START-1+46*scale(m)


def due(m):
    return 65*(marker(m)//19-5)


def digit(m, b, j):
    """Random access avoids allocating the larger literal inputs."""
    if b not in (0, 1) or not 0 <= j < 55*scale(m):
        raise ValueError("expected a bit and a valid digit index")
    k = START+j-marker(m)
    if k < 0:
        return base(START+j)
    if k == 1:
        return str(int(b))
    return str(RIGHT >> k & 1) if k < 32 else "0"


def reduced(m, b):
    return "".join(digit(m, b, k*scale(m)) for k in range(55))


def outcome(m, b):
    p, word = 0, reduced(m, b)
    visited = set()
    while (p, word) not in visited:
        if len(word) == 1:
            return True
        visited.add((p, word))
        p, word = sweep(p, word)
    return False


def install(b):
    """First pair. Larger indices remain symbolic."""
    w = "".join(digit(0, b, j) for j in range(55*scale(0)))
    literal = initial(latch(PAYLOAD), pack(w))
    if not literal.data.startswith("10001"+w):
        raise AssertionError("Uniform header")
    left = "".join(base(HEADER-k-1) for k in range(137))
    return Row(literal.data, HEADER, left=left)


def replay(b, *, backend="auto"):
    """Check every tick through the first possible five-zero word."""
    finish = due(0)+47
    engine, t = first(install(b), "00000", finish, backend, site=SENSOR, vertical=True)
    if t != (finish if outcome(0, b) else None):
        raise AssertionError(("station", b, t))
    return engine, t


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--full", action="store_true")
    options = cli.parse_args()
    print("literal input length", 55*scale(0), "marker at", marker(0))
    for bit in (0, 1):
        print("digit", bit, "reduced input", reduced(0, bit), "terminal", outcome(0, bit), flush=True)
        if options.full:
            print("raw engine and first five-zero completion", replay(bit), flush=True)
