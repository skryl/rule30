"""A small restart experiment for the western loader of Swift Hold."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import bits
from research.penta_toll.station.penta_toll_station import PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import PAIR, STATES, halfway, outgoing, triple, turn
from research.penta_toll_swift.hold.penta_toll_swift_hold import COLD, LENGTH, header, mode
from research.general.rule30.rule30 import Row, binary

GROUP = 3*LENGTH


def lead(j, card, menu):
    return header(j if menu[j//3] is None else 1, card)


def destination(j, program, menu):
    _, flip, active = program[j]
    flip = active and flip
    next_value = menu[(j+1)//3]
    if j % 3 == 2 and next_value is None:
        return outgoing(flip), True
    _, addr = lead(j+1, program[j+1], menu)
    return tuple(addr[2*(q ^ (b and flip))+(b if next_value is None else next_value)]
                 for q, b in product(range(2), repeat=2)), False


@lru_cache(maxsize=24)
def western(program, menu, backend, final=""):
    """Build the supply through complete groups and a given western suffix.

    The last load opens the next group. This avoids specifying any of
    its future headers when computing just the prefix.
    """
    if len(program) % 3 or len(menu) != len(program)//3+1 or menu[-1] is not None:
        raise ValueError("expected complete groups followed by one open load")
    if any(v not in (0, 1, None) for v in menu):
        raise ValueError("the menu must consist of bits or None")
    if not program:
        return final
    # Each recursive call starts on a group boundary.
    y = western(program[3:], menu[1:], backend, final)
    for j in (2, 1, 0):
        card = program[j]
        first, _ = lead(j, card, menu)
        target, opened = destination(j, program, menu)
        y = turn(y, PAIR[mode(card)][1], target, opened, backend)
        y = turn(y, first, halfway(mode(card)), False, backend)
    assert len(y) == LENGTH*len(program)+len(final)
    return y


def prefix(mode):
    return ((mode, False, True), *COLD[1:])


def windows():
    return ([(j*LENGTH+t, -1, 1) for j in range(3) for t in (5, 8, 69545)] +
            [(GROUP-344, 220, 1), (GROUP, 0, 8)])


class Result(NamedTuple):
    bit: int
    sent: str
    patch_length: int
    pickup: str
    packet: str


def launch(bit, kind="triple", backend="auto", *, packet_only=False, open_start=False, tail=""):
    """Build one emitting group followed by a protected reset group."""
    binary(tail)
    if kind not in PAIR or bit not in (0, 1):
        raise ValueError("expected a Swift header and one bit")
    if packet_only and open_start:
        raise ValueError("choose a reset or an open first header")
    program = prefix(kind)+COLD
    first = None if open_start else (0 if packet_only else bit)
    menu = (first, 0, None)
    left = western(program, menu, backend)
    start = lead(0, program[0], menu)[1][bit]
    packet = bits(PACKETS[start], 8)
    # Only the rightmost GROUP western cells are used in the trial.
    trial = Row(left[-GROUP:]+packet+tail, -GROUP)
    _, (patch,) = sample(trial, [(GROUP, 0, GROUP+8+len(tail))], backend)
    return left, packet, patch


def experiment(kind="triple", backend="auto", *, packet_only=False, open_start=False, tail=""):
    """Hold the same optional eastern word fixed on both auxiliary rows."""
    answers = []
    for bit in (0, 1):
        left, packet, patch = launch(bit, kind, backend, packet_only=packet_only,
                                     open_start=open_start, tail=tail)
        future = western(COLD, (0, None), backend)
        whole = Row(left+packet+tail, -2*GROUP)
        fixed = Row(future+patch, -GROUP)
        points = sorted(windows()[:-2]+[(j*LENGTH, 4, 1) for j in range(3)])
        points.append((GROUP, -GROUP, 2*GROUP+8+len(tail)))
        points += [(GROUP+t, i, n) for t, i, n in windows()]
        _, data = sample(whole, points, backend)
        values = "".join(data[:12:4])
        assert values == (str(bit)+"00" if packet_only else str(bit)*3)
        sent = "".join(v for i, v in enumerate(data[:12]) if i % 4)
        assert sent == triple(kind, 0, bit)+"0"*6
        assert data[12] == future+patch
        assert patch[:8] == bits(PACKETS[lead(0, COLD[0], (0, None))[1][0]], 8)
        _, again = sample(fixed, windows(), backend)
        assert again == data[13:] and "".join(again[:-2]) == "0"*9
        pickup, end = again[-2:]
        assert end == bits(PACKETS[STATES[int(pickup)]], 8)
        answers.append(Result(bit, sent, len(patch), pickup, end))
    return tuple(answers)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--kind", choices=PAIR, default="triple")
    first = parser.add_mutually_exclusive_group()
    first.add_argument("--open-start", action="store_true",
                       help="retain the input packet bit in all three slots with a common west")
    first.add_argument("--packet-only", action="store_true",
                        help="vary only the initial packet, resetting the bit to zero after one slot")
    parser.add_argument("--tail", default="", help="common auxiliary east from site 8")
    args = parser.parse_args()
    for result in experiment(args.kind, packet_only=args.packet_only,
                             open_start=args.open_start, tail=args.tail):
        print(result)
