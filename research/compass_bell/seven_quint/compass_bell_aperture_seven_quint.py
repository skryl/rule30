"""Three literal inputs choose five stationary outcomes and eight natural times."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.compass_bell.seven.compass_bell_aperture_seven import WALL
from research.compass_bell.seven_anchor.compass_bell_aperture_seven_anchor import initial
from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import PERIOD
from research.compass_bell.seven_socket.compass_bell_aperture_seven_socket import TABLE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PROGRAMS = (
    0xefe5ff175f0, 0xf77cbf975f0, 0xbefbff175f0, 0xebbbff775f0,
    0xfbf5ff175f0, 0x5cbcbf975f0, 0xdf7dff175f0, 0x7774bfd75f0,
    0xfb5fff175f0, 0xcbfa5f975f0, 0xbef5ff175f0, 0x8fbfff775f0,
    0x5ebfff175f0, 0xf77ddf775f0, 0xf7fbff175f0, 0xdfdebf975f0,
    0xcbbbff775f0, 0xeef5ff175f0, 0x777ddf775f0, 0xaf5fff175f0,
    0x0fbfff775f0, 0x2ff5ff175f0, 0xf7fa5f975f0, 0xebffdfd75f0,
    0xf774bfd75f0, 0xd77dff175f0, 0xdcbcbf975f0, 0x777cefd75f0,
    0x6bbbff775f0, 0xfdfdff175f0, 0x777cbf975f0, 0xdfe5ff175f0,
)
DELAY = (119, 35, 56, 63, 1281, 1134, 434, 756)
REVISED = (392, 378, 1295, 392)
WIDTH = (41, 19, 30, 35, 28)
WORD = (0x1b7b0205f40, 0x66950, 0x3dd97b40, 0x2d45bf40, 0xfa05f40)


class Report(NamedTuple):
    signal: int
    state: int
    first: int | None
    last_tick: int


def read_time(n):
    if n < 24:
        raise ValueError("expected at least 24 periods")
    return 18+70*n


@lru_cache(maxsize=32)
def rail(n, gate):
    if gate not in range(32):
        raise ValueError("expected a five-bit program")
    pulses = [int(i % 7 != 0) for i in range(read_time(n))]
    pulses.extend((PROGRAMS[gate] >> i) & 1 for i in range(44))
    pulses.append(0)
    size = 6*len(pulses)
    data = bytearray([85])*((size+7)//8)
    for q in reversed(pulses):
        for i in range(len(data)):
            q, data[i] = TABLE[q][data[i]]
    return "".join(f"{x:08b}"[::-1] for x in data)[:size][::-1]


def encode(n, a, b, z, gate=None):
    """Only positions 15n+5, 15n+15 and 15n-168 vary with a, b and z."""
    read_time(n)
    right = list(PERIOD*(n+71))
    offset = 15*n
    right[offset:offset+22] = f"{0x353564:022b}"[::-1]
    for index, bit in ((4, a), (14, b), (-169, z)):
        right[offset+index] = str(int(bit))
    if gate is None:
        return Row("".join(right), 1, WALL, PERIOD)
    left = rail(n, gate)
    return Row(left+"".join(right[:15*n+1052]), 1-len(left), "10", PERIOD[2:]+PERIOD[:2])


def source(n, a, b, z, gate):
    """Compute initial clock and data of the fixed cyclic tag program."""
    return initial(encode(n, a, b, z, gate), 6*(read_time(n)+45), n+2)


def replay(n, a, b, z, gate=None, *, edit=False, backend="auto"):
    if edit and z:
        raise ValueError("the diagnostic forcing state 4 assumes z=0")
    t, j = read_time(n), 15*n-81
    k = a+2*b
    state = 4 if edit or z else k
    if gate is None:
        first = (REVISED[k] if edit else DELAY[k+4*z])+70*n
        end = first
    else:
        first = t+44 if gate >> state & 1 else None
        end = t+96
    queries = [(i, 0, 2) for i in range(end+1)]
    queries.insert(t+1, (t, 1, WIDTH[state]))
    queries.insert(444, (443, j, 1))
    row = encode(n, a, b, z, gate)
    _, windows = sample(row, queries, backend, flip=(443, j) if edit else None)
    signal = int(windows.pop(444))
    prefix = int(windows.pop(t+1)[::-1], 2)
    seen = next((d for d, bits in enumerate(windows) if bits == "01"), None)
    if signal != ((1-a) | b if z else a ^ b):
        raise AssertionError(("wrong control", n, a, b, z, signal))
    if prefix != WORD[state] or first != seen:
        raise AssertionError((n, a, b, z, gate, edit, prefix, state, first, seen))
    return Report(signal, state, seen, end)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=24)
    parser.add_argument("--gate", type=lambda x: int(x, 0))
    args = parser.parse_args()
    for a, b, z in product(range(2), repeat=3):
        print(a, b, z, replay(args.n, a, b, z, args.gate))
        if not z:
            print("edited", replay(args.n, a, b, z, args.gate, edit=True))
