"""Replay a regenerating source and two shortened physical rank contacts.

Production dates and all-time silence come from Lean. The physical replay
fits the later gate once, then checks both crossings on one initial row.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.copper.atlas.copper_atlas import place, tap
from research.copper.dart.copper_dart import advance, walk, install, replay
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program, binary, words


def encode(w):
    return "".join("0"*17+c+"0"*6 for c in binary(w))


def guard(p, a, first=False):
    if a not in (0, 1):
        raise ValueError("expected one bit")
    bits = f"00{1-a}{a}00" if first else f"01{1-a}{a}1{a}"
    return bits.ljust(24*len(p.rules), "0")


def program(p):
    rules = [""]*(24*len(p.rules))
    for i, word in enumerate(p.rules):
        rules[24*i+2] = guard(p, 0)
        rules[24*i+3] = guard(p, 1)
        rules[24*i+17] = encode(word)
    return Program(tuple(rules))


@dataclass(frozen=True)
class Trial:
    birth: int | None
    guards: tuple
    payload: tuple
    first: int
    second: int
    book: int
    tick: int


def source(p, w, a, n):
    """Check n+2 regenerated guards and the two pin appointments."""
    if n < 0:
        raise ValueError("negative skip count")
    q = program(p)
    m = len(q.rules)
    g = guard(p, a)
    seed = guard(p, a, True)+encode(w)
    x, phase, payload = seed, 0, w
    boundaries, histories, dates = [], [], []
    born = None
    pos = 0
    half = (sum(map(len, q.rules))+1)//2
    stride = 101 << (half.bit_length()+half)
    for r in range(n+3):
        expected = guard(p, a, r == 0)+encode(payload)
        if x != expected:
            raise AssertionError("guard or payload lost")
        steps = len(x)
        if r:
            boundaries.append(pos)
            histories.append(payload)
        for j, (slot, tape) in enumerate(q.states(x, steps, 24*phase)):
            if not tape:
                raise AssertionError("empty wrapped stream")
            if born is None and "0110" in tape:
                born = pos+j
            if j == 2 and not a and (tape[0] != "1" or q.rules[slot] != g):
                raise AssertionError("low marker is not the writer")
            if j == 3 and r:
                if tape != expected[3:]+("" if a else g):
                    raise AssertionError("regeneration mismatch")
                if not tape.startswith(str(a)+"1"):
                    raise AssertionError("incorrect dispatch pins")
                dates.append(stride*(age(pos+j, tape)-age(0, seed)))
        if j != steps or steps != m+24*len(payload):
            raise AssertionError("bad cycle length")
        for phase, payload in p.states(payload, len(payload), phase):
            pass
        if slot != 24*phase:
            raise AssertionError("phase drift")
        pos += steps
        x = tape
    if born != (None if a else 3):
        raise AssertionError("marker mismatch")
    return Trial(born, tuple(boundaries), tuple(histories),
                 boundaries[-2]+3, boundaries[-1]+3, *dates[-2:])


def exhaustive():
    count = 0
    for m in (1, 2):
        for rules in product(words(2), repeat=m):
            for w in words(3):
                for a in (0, 1):
                    source(Program(rules), w, a, 1)
                    count += 1
    return count


def reduced(a, suffix="", native=None, receiver=False):
    """Two rank crossings on one reduced strip with a fixed high edge."""
    if a not in (0, 1) or len(suffix) > 7:
        raise ValueError("expected one bit and a short binary suffix")
    path = str(a)+"0"+binary(suffix)
    x, points = 1 << 127, []
    for j, b in enumerate(path):
        i = tap(x, j)
        x = place(x, i, b)
        points.append(i)
    k = len(path)
    early, late = 2, 102
    y = walk(x, late-early)
    u = tap(y, k)
    v = tap(place(y, u, a), k+1)
    points.extend((u, v))
    tail = f"{y:0128b}"[::-1][u+1:]
    row, _, hi, _, _ = install(u-v, a, 1, tail, setup=late)
    start = sum(row[hi-u-late+i] << i for i in range(128))
    for j, i in enumerate(points):
        z, = advance([start], 1 << j, native)
        if (start ^ z).bit_length()-1 != i:
            raise AssertionError("rank moved")
    for when, (r, l) in ((early, points[:2]), (late, points[-2:])):
        for t in range(max(0, (r-l-2)//2)+1):
            z, = advance([start], when+t, native)
            if z >> l & ((1 << (r-l-2*t+1))-1) != a << (r-l-2*t):
                raise AssertionError("wrong physical pair")
    if receiver:
        first = replay(u-v, a, 1, tail, setup=late)
        veto = replay(u-v, a, 1, tail, setup=late, retarget=(1, 1))
        if (first[1] is None) != bool(a) or veto[1] is not None:
            raise AssertionError("report or veto failed")
    return tuple(points)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    args = parser.parse_args()
    print("source runs", exhaustive())
    for a in (0, 1):
        for v in words(4):
            reduced(a, v, args.native, receiver=v == "0110")
    print("reduced paired attempts", 2*31)
