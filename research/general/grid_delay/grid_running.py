"""Replay the moving controller on five ones, or the single pulse receiver."""

from argparse import ArgumentParser

from research.forward_loom.weave.forward_loom_weave import step
from research.general.grid_delay import grid_receiver as receiver


def five(width):
    """Five adjacent ones at rays -1 through 3. Bit zero is ray -width."""
    if width < 13:
        raise ValueError("the controller extends through ray -13")
    return 31 << (width - 1)


def addresses(count):
    """Find the first count rightmost differences at dyadic returns."""
    if count < 0:
        raise ValueError("negative address count")
    width = 16
    rays = []
    for j in range(count):
        while True:
            x = five(width)
            delta = receiver.evolve(x, 8 << j) ^ x
            if delta:
                rays.append(delta.bit_length() - 1 - width)
                break
            width *= 2
    return tuple(rays)


def marked(x, width):
    return x >> (width - 1) & 7 == 7


def active(x, width):
    """Find the first high to the west of the marker, if within the window."""
    if not marked(x, width):
        return None
    lower = x & ((1 << (width - 1)) - 1)
    return lower.bit_length() - 1 - width if lower else None


def physical(x, width, rays=(-3, -4, -12, -13)):
    return tuple(receiver.coordinate(x, width, i) for i in rays)


def advance(state):
    a, b, d, e = state
    return 1 - a, b ^ a, d ^ (1 - (a & b)), e ^ (1 - (d & (a | b)))


def epochs(width, ticks):
    """The listener uses the three local bits. No division by eight is needed."""
    x = five(width)
    for t in range(ticks):
        if marked(x, width):
            yield t, x
        x = step(x)


def onset(window):
    """Ray -1 is the low bit of a twelve-site window."""
    return (not (window & 2) and bool(receiver.evolve(window, 2) & 1)
            and not (receiver.evolve(window, 5) & 2))


def first_contact(x, u, v="", laps=0, *, ticks=40000, binary=None):
    """Scan literal Rule 30 rows to find contact without predicting its time."""
    initial = receiver.bits(receiver.literal(1, 10), 10) + receiver.supply(x, u, v, laps)
    samples = [(t, 9, 12) for t in range(ticks)]
    windows = receiver.cone(initial, samples, binary)
    return next((t + 5 for t, z in enumerate(windows) if onset(z)), None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=10)
    args = parser.parse_args()
    if args.depth < 4:
        parser.error("depth must be at least four")
    sites = addresses(args.depth)
    width = -sites[-1]
    print("rays", *sites)
    print("tick A B D E  deeper rays")
    for t, z in epochs(width, 128):
        deeper = "".join(map(str, physical(z, width, sites[4:])))
        print(f"{t:4d}", *physical(z, width), "", deeper)
