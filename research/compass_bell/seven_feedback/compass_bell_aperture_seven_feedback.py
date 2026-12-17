"""A literal input pair writes one operative XNOR cell after a long delay."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import PERIOD, line
from research.compass_bell.seven_socket.compass_bell_aperture_seven_socket import TABLE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def read_time(n):
    return 5901+70*n


@lru_cache(maxsize=4)
def control(n, length, code):
    pulses = [int(i % 7 != 0) for i in range(read_time(n))]
    pulses.extend((code >> i) & 1 for i in range(length))
    pulses.append(0)
    size = 6*len(pulses)
    data = bytearray([85])*((size+7)//8)
    end = 0
    for q in reversed(pulses):
        # Eight alternating cells synchronize every incoming pair.
        # Only the previously perturbed bytes and one more can change.
        end = min(len(data), end+1)
        for i in range(end):
            q, data[i] = TABLE[q][data[i]]
        while end and data[end-1] == 85:
            end -= 1
    return "".join(f"{x:08b}"[::-1] for x in data)[:size][::-1]


def mount(n, a, b, head):
    if n < 0:
        raise ValueError("negative distance")
    bits = [str(line(0, i)) for i in range(1, 15*n+1053)]
    bits[-16], bits[-1] = str(1-int(a)), str(1-int(b))
    return Row(head+"".join(bits), 1-len(head), "10", PERIOD[2:]+PERIOD[:2])


def encode(n, a, b, equal=False):
    code = 0x1fbfbffe177d45 if equal else 0x0fbfbffe177d45
    return mount(n, a, b, control(n, 53, code))


def replay(n, a, b, equal=False, edit=False, backend="auto"):
    row = encode(n, a, b, equal)
    t = read_time(n)
    windows = [(j, 0, 2) for j in range(t+120)]
    windows.insert(t+1, (t, 17, 1))
    _, values = sample(row, windows, backend, flip=(t, 17) if edit else None)
    cell = int(values[t+1])
    first = next((j for (j, _, _), value in zip(windows, values) if value == "01"), None)
    take = (a != b) ^ equal ^ edit
    if cell != int(a == b) or first != (t+53 if take else None):
        raise AssertionError((cell, first, a, b, equal, edit))
    return cell, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=0)
    args = parser.parse_args()
    for equal, a, b in product(range(2), repeat=3):
        cell, first = replay(args.n, a, b, equal)
        _, edited = replay(args.n, a, b, equal, True)
        print("XNOR" if equal else "XOR", a, b, "site17", cell, "ordinary", first, "flipped", edited)
