"""Recurring two-input AND pulse with a choice of hold or XOR feedback."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import sample
from research.penta.cord.penta_cord import bits
from research.penta.print.penta_print import PACKETS, SLOTS
from research.queue_dial.quint.queue_dial_quint import PHASE
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


HEAD = ((20, 356242), (18, 94211), (19, 140453))
TAIL = ("0101", "001")


@lru_cache(maxsize=4)
def medium(change, steps, backend="auto"):
    if steps <= 0:
        raise ValueError("positive step count required")
    ops = HEAD+tuple((19, q) for c in TAIL[int(change)] for q in SLOTS[int(c)])
    high = 0
    for n, q in ops*steps:
        high = _evolve((high << n) | q, 13)
    t = 13*steps*len(ops)
    w = 19*steps*len(ops)
    return inverse(t, bits(high, w), backend)


def mount(change, a, b, steps, backend="auto"):
    west = medium(change, steps, backend)
    return Row(west+bits(PACKETS[PHASE[a][b]], 8), -len(west))


def query(k):
    t, i = 39*k+13, -18*k-7
    return [(t, i, 1), (t, i+3, 1), (t+7, i+1, 1), (t+8, i, 1),
            (t+26, i-11, 8)]


def replay(change, a, b, steps=8, backend="auto"):
    x = mount(change, a, b, steps, backend)
    size = len(TAIL[int(change)])+1
    windows = [w for j in range(steps) for w in query(size*j)]
    windows.append((39*size*steps, -18*size*steps, 8))
    mode, samples = sample(x, windows, backend)
    carry, flags = "", ""
    for j in range(steps):
        u, v, off, on, packet = samples[5*j:5*j+5]
        phase = PACKETS.index(int(packet[::-1], 2))
        if (int(u), int(v), int(off), int(on), phase) != (
                a, 1-b, 1-a*b, a*b, ((3, 4), (0, 1))[a][b]):
            raise AssertionError((j, u, v, off, on, phase))
        carry += u
        flags += on
        a ^= int(change)*b
    if PACKETS.index(int(samples[-1][::-1], 2)) != PHASE[a][b]:
        raise AssertionError("invalid final phase")
    return mode, carry, flags


def diagnose(change, a, b, step=0, backend="auto"):
    x = mount(change, a, b, step+1, backend)
    u, v, off, on, phase = query((len(TAIL[int(change)])+1)*step)
    a ^= int(change)*b*(step % 2)
    data = []
    for d, e in product(range(2), repeat=2):
        flips = [w[:2] for w, z in ((u, d), (v, e)) if z]
        _, (dark, light, packet) = sample(x, [off, on, phase], backend, flips=flips)
        expected = (a ^ d) & (b ^ e)
        if int(dark) != 1-expected or int(light) != expected:
            raise AssertionError((step, a, b, d, e, dark, light))
        data.append((light, PACKETS.index(int(packet[::-1], 2))))
    return data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("steps", type=int, nargs="?", default=8)
    args = parser.parse_args()
    print("mode a b engine carry AND")
    for c, a, b in product(range(2), repeat=3):
        print(("hold", "xor")[c], a, b, *replay(c, a, b, args.steps))
        diagnose(c, a, b, args.steps-1)
