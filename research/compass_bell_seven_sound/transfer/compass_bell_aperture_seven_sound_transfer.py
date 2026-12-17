"""Check transferred writes, a common timing projection and tap calibration.

The source and rank differences are literal. The calibration check uses
a smaller Rule 30 tap. The full physical installation is proved in Lean.
"""
from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.compass_bell_seven_sound.envelope.compass_bell_aperture_seven_sound_envelope import check
from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.sparse_tag.sparse_tag import PROGRAM, frame
from research.watch_head_canal.tide.watch_head_canal_tide import target


def negate(w):
    return w.translate(str.maketrans("01", "10"))


def slots(w):
    return "".join(frame("U") if b == "1" else "0"*14 for b in w)


def raw(left, right, p, full):
    m = len(left)
    if not m or len(right) != m or (set(left+right)-set("01")
                                    or (left+right).count("1") != m):
        raise ValueError("expected two balanced binary wings of positive equal size")
    if not 0 <= p <= m:
        raise ValueError("missing run outside the middle interval")
    w = left+"1"*p+("1" if full else "0")*m+"1"*(m-p)+right
    return slots(w)+frame("D")+slots(negate(w))+frame("E")


def project(v):
    m = (len(v)//28-1)//4
    a, b = 14*m, 14*(5*m+1)
    return v[:a]+slots("1"*(2*m))+v[a+28*m:b]+"0"*(28*m)+v[b+28*m:]


class Record(NamedTuple):
    index: int
    age: int
    positive: int
    negative: tuple[int, ...]


def companions(left, right):
    """Check one true launch and all its displaced negative companions."""
    m = len(left)
    pos = raw(left, right, 0, True)
    _, elapsed, payload = target(m-1)
    index = len(pos)+elapsed
    rank = launch(3*index, payload)
    e = launch(0, pos)
    age = rank-e
    odd = sum(1 << (42*j) for j in range(m))*((1 << (42*(4*m+1)))-1)
    if odd % 64 != 63 or e >= age:
        raise AssertionError("bad rank or offset")
    entries = []
    for p in range(m+1):
        neg = raw(left, right, p, False)
        if project(neg) != pos or project(pos) != pos or raw(left, right, p, True) != pos:
            raise AssertionError("projection")
        a = check(PROGRAM, 3, pos, neg, index)
        if a.tape != payload or a.period != 1 << 35 or a.start != a.period*age:
            raise AssertionError("unexpected command")
        x = launch(0, neg)
        power = 42*(m+p)+22
        if (x+age != rank+(odd << power) or (x+age) >> power & 63 != 63
                or power+6 > 3*index):
            raise AssertionError("bad displacement")
        entries.append(x)
    if len(set(entries)) != m+1:
        raise AssertionError("repeated negative rank")
    return Record(index, age, e, tuple(entries))


def toy(k=9):
    """Prescribe every binary vector on k-3 offsets of one moving tap."""
    if not 4 <= k <= 12:
        raise ValueError("expected a toy tap index in [4, 12]")
    half = 1 << k
    length = 2*half
    start = 1 << (4*length)
    tap = (evolve(start, half) ^ start).bit_length()-1
    signal = []
    x = start
    for _ in range(2*length):
        signal.append(x >> tap & 1)
        x = evolve(x, 1)
    if any(s == signal[i+half] for i, s in enumerate(signal[:-half])):
        raise AssertionError("not a binary tap")
    pivot = 7*(half//2)
    gap = [(2*i+3) << i for i in range(k-3)]
    phase = 0 if signal[6929*pivot % length] else half

    def read(m, d):
        return signal[(phase+6929*(1+16*m)*(pivot+d)) % length]

    result = {}
    for values in product((0, 1), repeat=len(gap)):
        m = 0
        for i in reversed(range(len(gap))):
            if read(m, gap[i]) != values[i]:
                m += 1 << (k-i-4)
        if read(m, 0) != 1 or tuple(read(m, d) for d in gap) != values:
            raise AssertionError("interpolation")
        result[values] = m
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left")
    parser.add_argument("right", nargs="?")
    args = parser.parse_args()
    row = companions(args.left, args.right if args.right is not None else negate(args.left))
    print("command", row.index, "candidate age bits", row.age.bit_length(),
          "negative inputs", len(row.negative))
    print("toy tap vectors", len(toy()))
