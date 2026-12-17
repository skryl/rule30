"""Check the pulse corridor on ordinary Rule 30 trajectories.

The horizontal coordinate d below is a ray offset at packet time.
The replay tests geometry independently of the symbolic high-rank tap
calculation and of the long inverse preparation.
"""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.queue_dial.train.queue_dial_train import phase
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK


def place(d, k):
    if k < 0 or 5000+1066*k > d:
        raise ValueError("insufficient distance")
    r = 13*(d//1066)+13+(d+3) % 13+13*k
    t = d+6-41*r
    if not 0 <= t <= 129*(r-1) or (11+r+t) % 13 != 1:
        raise AssertionError("placement")
    return t, r


def slot(d, i):
    return place(d, place(d, 0)[0] % 2+2*i)


def pulse():
    return Row(f"{0x140adb:b}"[::-1], 1, phase(11))


def trace(row, n, edits, backend):
    arrival = 129*n
    seq = [(t, -41*n, 1) for t in range(arrival+50)]
    name, ys = sample(row, seq, backend, flip=edits)
    return name, "".join(ys)


def steady(bits):
    return all(int(b) == CLOCK >> (i % 13) & 1 for i, b in enumerate(bits))


def replay(d, n, backend="auto"):
    slots = [slot(d, i) for i in range(n+1)]
    links = 2+13*(1+max(r for _, r in slots)//13)
    row = pulse()
    name, b = trace(row, links, None, backend)
    if b.find("000") != 129*links-1:
        raise AssertionError("missing packet")
    for t, r in slots:
        pin = -41*r+6
        if pin != t-d or sample(row, [(t, pin, 1)], backend)[1] != ["1"]:
            raise AssertionError("incorrect tap")
        if not steady(trace(row, links, (t, pin), backend)[1]):
            raise AssertionError("failed veto")
    return name, links, slots


def bank(n, backend="auto"):
    if n < 1:
        raise ValueError("empty bank")
    links = 2+13*n
    w = pulse()
    for k in range(1 << n):
        bits = [str(w[i]) for i in range(1-41*links, 1)]
        for j in range(n):
            i = 533*j+6
            if bits[i] != "0":
                raise AssertionError("high at idle pin")
            bits[i] = str(k >> j & 1)
        x = Row("".join(bits)+w.data, 1-41*links, phase(0))
        name, b = trace(x, links, None, backend)
        if k and not steady(b) or not k and b.find("000") != 129*links-1:
            raise AssertionError("pin assignment")
    return name


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    name, n, slots = replay(11000, 2, args.backend)
    print(f"{name} checked {len(slots)} vetoes, first alarm ends at {129*n+1}")
    print(f"{bank(3, args.backend)} checked eight initial assignments")
