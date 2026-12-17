"""A one-cell trigger on the same stationary detector and tail phase."""

from argparse import ArgumentParser

from research.compass_bell.seven_harbor.compass_bell_aperture_seven_harbor import PERIOD, WORD, columns


def encode(bit):
    """Return the western period, finite window, and all-zero eastern tail."""
    if bit not in (0, 1):
        raise ValueError("binary input required")
    cols = columns()
    west = tuple((c >> 11) & 1 for c in cols[5:5+PERIOD])
    finite = [(cols[143-i] >> 3) & 1 for i in range(-4, 144)]
    assert finite[4] == 0
    finite[4] = bit
    finite.extend((428 >> i) & 1 for i in range(9))
    return west, tuple(finite), (0,)


def replay(bit, horizon, edit=None):
    """Check every physical tick on a full finite cone.

    The optional diagnostic flips site zero just before the named
    tick is observed. It is absent in the ordinary replays.
    """
    west, finite, _ = encode(bit)
    radius = horizon + 6
    left = tuple(west[i % PERIOD] for i in range(radius-4))
    x = int("".join(map(str, finite[::-1]+left)), 2)
    target = int(WORD[::-1], 2)
    hits = []
    for tick in range(horizon):
        if tick == edit:
            x ^= 1 << radius
        if ((x >> (radius-2)) & 63) == target:
            hits.append(tick)
        x = (x << 1) ^ (x | (x >> 1))
    return hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("--ticks", type=int, default=150)
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    print("detector ticks", *replay(args.bit, args.ticks, args.edit))
