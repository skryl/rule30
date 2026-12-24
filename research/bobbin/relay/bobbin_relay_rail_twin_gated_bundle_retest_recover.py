"""Read both regenerated trains at a common tick-nine reference.

Forward samples locate the first low and check the stock. The rear is
an inverse diagnostic of the same tick-nine window. It is not sampled
by advancing the ordinary runner through its exponential interval.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_growth import MARK, PULSE
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_retest import pair
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream import SELECTOR, SIZE
from research.bobbin.relay.bobbin_relay_rail_twin_joint import boundary, trits
from research.general.orbits.orbits import sample


class Restart(NamedTuple):
    front: int
    rear: int
    flag: int


def read(row, m, count, *, backend="auto"):
    """Measure raw counts and one full unused selector at every eligible cut."""
    if min(m, count) < 0 or row.right != "0":
        raise ValueError("invalid layout")
    shift = 57+12*m
    first = (shift+75)//76
    if count < first:
        raise ValueError("no full front at tick nine yet")
    ray = 6707+SIZE*(m+first)
    width = row.start+len(row.data)+ray
    if width <= 0:
        raise ValueError("missing patch")
    later = SIZE*(count-first)
    frame = (9, 9-ray-later-SIZE, width+later+SIZE)
    line = []
    for k in range(first, count+1):
        line.append([(9+15*r, 9+15*r-6707-SIZE*(m+k), 1) for r in range(76*k-shift+1)])
    queries = sorted([frame]+[p for strip in line for p in strip])
    engine, observed = sample(row, queries, backend)
    cells = dict(zip(queries, observed))
    image = int(cells[frame], 2)
    states = []
    for k, strip in enumerate(line, first):
        cut = width+SIZE*(k-first)
        if ((image >> cut) & ((1 << SIZE)-1)) != SELECTOR:
            raise ValueError("stock mismatch")
        front = next((r for r, p in enumerate(strip) if cells[p] == "0"), None)
        if front is None:
            raise ValueError("missing front marker")
        trace = trits(image, cut, 15*(12*k+shift+1))
        rear = boundary(trace, PULSE, MARK)
        if not 11*k+shift <= rear <= 12*k+shift:
            raise ValueError("bad rear count")
        end = trace[15*rear+len(MARK)]
        if end not in "02":
            raise ValueError("unexpected marker bit")
        states.append(Restart(front, rear, int(end == "0")))
    return engine, tuple(states)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--count", type=int, default=4)
    a = parser.parse_args()
    print(read(pair(a.b), 1, a.count))


if __name__ == "__main__":
    main()
