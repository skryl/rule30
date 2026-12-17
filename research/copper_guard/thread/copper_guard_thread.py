"""Finite source and timing checks for delayed Siren choices.

The all-time moving movie and detector are Lean theorems. Clock tests
here are arithmetic checks on synthetic anti-periodic traces.
"""

from dataclasses import dataclass

from research.compass_bell.overview.compass_bell import Target
from research.compass.siren.compass_siren import FLAG, encode, target, trace
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program

A = "1000"
B = "0001"
I = "0100"
TAG = Target(Program(("", A, B, "")), 0)
HEADER = "".join(target(TAG).program.rules)


@dataclass(frozen=True)
class Pair:
    j: int
    choice: int
    mark: int
    rank: int
    launch: int
    quiet: int
    lag: int


def word(s, j, b):
    if not 0 <= j <= s or b not in (0, 1):
        raise ValueError("expected 0 <= j <= s and a data bit")
    return I*j+"01"+str(int(b))+"1"+I*(s-j)+"0"*(4*(s-j)+1)


def check(s):
    if s < 0:
        raise ValueError("negative size")
    k = 4*(12*s+17)
    base = age(0, encode(I*(s+1)+"0"))
    tail = encode(A*(s+1))
    common = age(k, FLAG+tail)-base
    pairs = []
    for j in range(s+1):
        test = 8*s+9
        pos, neg = word(s, j, 1), word(s, j, 0)
        diff = [i for i, (u, v) in enumerate(zip(pos, neg)) if u != v]
        if len(pos) != len(neg) or diff != [4*j+2]:
            raise AssertionError("distinguishing input")
        m = len(pos)
        h = 4*diff[0]
        x = list(trace(TAG, pos, k+16))
        y = list(trace(TAG, neg, k+16))
        if len(x) != k+17 or len(y) != k+17:
            raise AssertionError("unexpected exhaustion")
        if any(e.burst for e in y) or next(e.pop for e in x if e.burst) != 4*(test+3)+1:
            raise AssertionError("wrong onset")
        if x[4*test].tape != encode(B)+tail or y[4*test].tape != tail:
            raise AssertionError("wrong generated choice")
        if x[k].tape != FLAG+tail or y[k].tape != tail or y[k+16].tape != tail:
            raise AssertionError("later head")
        for u in range(j+1):
            for i in (4*u+1, m+4*u):
                for seq in (x, y):
                    if seq[4*i].appendant != encode(A):
                        raise AssertionError("missed common write")
        for u in range(s+1):
            if x[4*(test+4+4*u)].appendant != encode(A):
                raise AssertionError("missed later write")
        e = age(0, encode(pos))
        f = age(0, encode(neg))
        if e-f != 2 << h or (f-base) & -(f-base) != 2 << (h+4):
            raise AssertionError("wrong age offsets")
        for i in range(h+1):
            if age(i, x[i].tape)-e != age(i, y[i].tape)-f:
                raise AssertionError("early timing leak")
        launch = age(k, x[k].tape)-e
        quiet = age(k, y[k].tape)-f
        if not quiet < launch < common < launch+(1 << k):
            raise AssertionError("outside live pop")
        pairs.append(Pair(j, diff[0], test+3, k, launch, quiet, common-launch))
    return tuple(pairs)


def tune(s, bit):
    """Test the shared layout using bit(t) anti-periodic at 2^(K+1)."""
    k = 4*(12*s+17)
    base = age(0, encode(I*(s+1)+"0"))
    h = 2 << k
    bias = 0 if bit(1 << k) else h
    p = 1
    expected = []
    for j in range(s, -1, -1):
        for b in (0, 1):
            delta = age(0, encode(word(s, j, b)))-base
            if bit(bias+(1 << k)+p*delta) != b:
                p += h//(delta & -delta)
            expected.append((delta, b))
    for delta, b in expected:
        t = bias+p*(age(k, FLAG+encode(A*(s+1)))+delta)
        if bit(t) != 1-b:
            raise AssertionError("wrong final latch")
    return p


if __name__ == "__main__":
    for size in range(5):
        print(size, [(p.choice, p.mark, p.rank) for p in check(size)])
