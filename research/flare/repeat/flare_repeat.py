"""Direct replay of a regenerated single-symbol cyclic tag contact."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.flare.intercept.flare_intercept import clocks
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WEST = "".join(bit(46-i) for i in range(143))


def patch(active):
    return 0x8ab8 if active else 0x9ab8


def row(active):
    return Row(f"{patch(active):016b}"[::-1], 9, WEST, "0")


def tap(active, j):
    """Rightmost change after 2^j ticks in the frame x+t."""
    v = u = patch(active)
    for _ in range(2**j):
        v ^= (v >> 1) | (v >> 2)
    if v == u:
        raise ValueError("the tap is outside the patch")
    return 9 + (v ^ u).bit_length() - 1


def read(active, backend="auto"):
    x = row(active)
    points = [(0, tap(active, 1), 1), (6, 26, 2),
              (9, 23, 1), (9, tap(active, 2)+9, 1)]
    return sample(x, points, backend)


def replay(backend="auto", through=512):
    for b in (False, True):
        print(int(b), read(b, backend), clocks(row(b), through, backend))
    for e in [(0, 21), (6, 26), (6, 27), (9, 23), (9, 29)]:
        print(e, clocks(row(True), through, backend, flip=e))


if __name__ == "__main__":
    replay()
