"""Audit finite packet roads and the three predecessor mismatch bits."""
from itertools import product

from research.coupler.overview.coupler import STOCK, install
from research.coupler.adjacent.coupler_adjacent import key as adjacent
from research.coupler.nand.coupler_nand import key as distant
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET


def conflicts(tail="0", backend="auto"):
    """Compare actual packet propagation with each proposed midway sender."""
    packet = Row(f"{PACKET:016b}"[::-1], 42, wall(11), tail)
    mode, bits = sample(packet, [(42, 6, 1), (55, 3, 1), (57, 3, 1)], backend)
    a, b, c = map(int, bits)
    if c == (STOCK >> 2 & 1):
        raise AssertionError("packet mimicked single sender")
    for u, v in product((0, 1), repeat=2):
        key = adjacent(u, v)
        if a == (key >> 5 & 1):
            raise AssertionError("packet mimicked adjacent sender")
        gate = Row(f"{key:034b}"[::-1], 1, wall(2), tail)
        _, (later,) = sample(gate, [(13, 3, 1)], backend)
        for pin in (28, 29):
            if (distant(u, v, pin) >> 2 & 1) in (b, int(later)):
                raise AssertionError("packet or other gate mimicked distant sender")
    return mode, bits


def roads(links, bit, tail="0", backend="auto"):
    """Inspect every finite return road up to the chosen range on every tick."""
    row = install(links, bit, tail)
    road = []
    for j in range(links+2):
        size = 41*j+6
        cells = (wall(11)*(1+size//533))[:size][::-1]
        road.append(cells+f"{PACKET:016b}"[::-1])
    horizon = 72+129*(links+bit)
    mode, out = sample(row, [(t, -5, len(road[-1])) for t in range(horizon+1)], backend)
    match = [(t, j) for t, line in enumerate(out)
             for j, window in enumerate(road) if line.startswith(window)]
    expected = [] if bit else [(72+129*j, links-j) for j in range(links+1)]
    if match != expected:
        raise AssertionError((match, expected))
    return mode, match


if __name__ == "__main__":
    print("mismatch bits", *conflicts())
    for control in (0, 1):
        print("input", control, *roads(5, control))
