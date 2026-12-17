"""Read the serial register and moving address choices on the five-one row."""

from argparse import ArgumentParser

from research.forward_loom.weave.forward_loom_weave import step
from research.general.grid_delay import grid_receiver as r, grid_running as g


def ready(x, width, i):
    """Three highs with a clear gap above the chosen ray."""
    if not -width <= i < -1:
        raise ValueError("the ray must lie west of the marker inside the window")
    return g.marked(x, width) and not ((x >> (width + i + 1)) & ((1 << (-i - 2)) - 1))


def move(x, width, limit):
    """The only remembered datum while waiting is the old offset."""
    i = g.active(x, width)
    if i is None:
        raise ValueError("the active address is outside the window or absent")
    for n in range(1, limit + 1):
        x = step(x)
        if ready(x, width, i):
            return n, g.active(x, width), x
    raise ValueError("no return within the observation budget")


def stripe(i):
    return int(i % 6 == 2)


def prior(width):
    """The reference pattern for the next address. Never placed in the seed."""
    head = 0xFB7CBD4104104
    return sum((stripe(i) if i < -20 else head >> (48 + i) & 1) << (width + i)
               for i in range(-width, 4))


def upcoming(x, width):
    if not g.marked(x, width):
        return None
    delta = x ^ prior(width)
    return delta.bit_length() - 1 - width if delta else None


def decode(x, width):
    d, p, q, z, w = g.physical(x, width, (-22, -23, -24, -25, -29))
    return d, p, z, w ^ p ^ z ^ (q & z)


def markers(width, ticks):
    if width < 29:
        raise ValueError("use at least 29 western rays")
    for t, x in g.epochs(width, ticks):
        if ready(x, width, -22):
            yield t, x


def trace(x, width):
    """Sample one operation, including the high bit of the next count."""
    for dt, i in ((2, -25), (35, -29), (236, -29), (348, -29), (512, -25), (547, -29)):
        yield r.coordinate(r.evolve(x, dt), width, i)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--ticks", type=int, default=8192)
    args = parser.parse_args()
    print("tick  d p z B   +2 +35 +236 +348 +512 +547")
    for time, row in markers(48, args.ticks):
        readings = " ".join(f"{x:4d}" for x in trace(row, 48))
        print(f"{time:4d} ", *decode(row, 48), readings)
