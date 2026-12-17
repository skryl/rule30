"""Actual Drum emitter and early destination coordinates on a single Rule 30 cone."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import sample
from research.penta.cord.penta_cord import bits, dwell
from research.penta.print.penta_print import PACKETS, SLOTS, block
from research.penta.rail.penta_rail import frame, layout
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


def slots(payload, digits):
    return "".join("0"*115+layout(payload, frame(letter)) for letter in "-"+digits)


def route(payload, n, q=0):
    if not 0 <= 5*q < n or any(d not in range(5) for d in payload):
        raise ValueError("require a payload of digits 0..4 and 0 <= 5q < n")
    m = len(payload)
    stride = 254+41*m
    j = 5*(q+1)
    arrival = n+5+(m+3)*j
    return stride*j+123, stride*arrival+65


@lru_cache(maxsize=2)
def mount(commands, blocks, backend="auto"):
    # Cover the entire light cone from the first sweep through the final use.
    # The shift consumes 23 cells in place of one 19-cell command.
    head, tail = dwell()
    launch = len(commands)+6
    span = 57*launch+4
    rem = 57*blocks-span
    if rem < 0:
        raise ValueError("cone too short to contain the handover")
    base = (head+tail*(1+rem//len(tail)))[:rem][::-1]
    jobs = [(19, op) for c in commands for op in SLOTS[int(c)]]
    jobs += [(23, 152), (19, 140453), (19, 140453)]
    jobs += [(19, op) for _ in range(5) for op in SLOTS[1]]
    high = 0
    for width, op in jobs:
        high = _evolve((high << width) | op, 13)
    west = inverse(39*launch, base+bits(high, span), backend)
    return Row(west+bits(PACKETS[0], 8), -57*blocks)


def early(k):
    return 39*k, -18*k-1, 1


def replay(payload, n, high, q=0, backend="auto"):
    u, k = route(payload, n, q)
    digits = ("0000" if high else "1100")+"0"*n
    commands = slots(payload, digits)
    x = mount(commands, k+3, backend)
    emitter = [(39*a+8, -18*a-1, 1) for a in range(u, u+21, 5)]
    pins = [early(k), early(k+2)]
    mode, values = sample(x, emitter+pins, backend)
    _, edit = sample(x, pins, mode, flip=emitter[0][:2])
    source, pair, changed = "".join(values[:-2]), "".join(values[-2:]), "".join(edit)
    expected = block(0 if high else 4)
    if (source, pair, changed) != (expected, expected[0]+str(int(not high)), str(int(not high))+expected[0]):
        raise AssertionError((source, pair, changed))
    return mode, source, pair, changed


def shift():
    """All three unknown eastern bits in the new 23-cell step."""
    for i, packet in enumerate(PACKETS):
        for east in range(8):
            x = ((packet+256*east) << 23) | 152
            if _evolve(x, 13) & 255 != PACKETS[3 if i < 2 else 2]:
                raise AssertionError((i, east))
    return 40


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", nargs="?", default="")
    parser.add_argument("n", type=int, nargs="?", default=1)
    parser.add_argument("q", type=int, nargs="?", default=0)
    args = parser.parse_args()
    payload = list(map(int, args.payload))
    print("transition checks", shift())
    print("sender and first receiver blocks", *route(payload, args.n, args.q))
    for b in (False, True):
        print(*replay(payload, args.n, b, args.q))
