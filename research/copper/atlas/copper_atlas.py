"""Replay the Atlas cyclic tag compiler and a reduced physical rank bank.

Source commands are ordinary queue operations. The shortened physical test
uses a one-high header and small command dates, not a full compiled table.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.copper.dart.copper_dart import advance, install, replay, walk
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program, binary, words


def encode(w):
    return "".join(c+"0"*23 for c in binary(w))


def bank(p, w, offset):
    n = 24*len(p.rules)
    return "".join("0"*(offset+int(c))+"1"+"0"*(n-1-offset-int(c))
                   for c in binary(w))


def compile_table(p):
    table = [""]*(24*len(p.rules))
    for j in (0, 1):
        table[j] = bank(p, str(j), 15)
        table[2+j] = "011"+str(j)
        table[5+j] = str(j)+"110"
        table[10+j] = "0"
        table[20+j] = encode(str(j))
        table[22+j] = bank(p, str(j), 5)
    for i, appendant in enumerate(p.rules):
        table[17+24*i] = encode(appendant)
    return Program(tuple(table))


@dataclass(frozen=True)
class Trial:
    birth: int | None
    first: int
    command: int
    entry: int
    stop: int | None
    book: int
    tick: int


def source(p, w, a, b, steps=12):
    if a not in (0, 1) or b not in (0, 1) or steps < 0:
        raise ValueError("expected two bits and a nonnegative bound")
    q = compile_table(p)
    tape = bank(p, w, 0)+f"00{1-a}{a}0{1-b}{b}"
    c = len(w)*len(q.rules)
    k, j = c+7, 2*c+10
    first = bank(p, w, 15)+f"011{a}{b}110"
    choice = f"{a}{b}110"+bank(p, w, 5)
    d, e = j+5+c, j+5+c+a+b
    checkpoints = {k: (7, first), j: (10, choice), d: (15, "0"*(a+b)+encode(w)),
                   e: (15+a+b, encode(w))}
    bound = e+24*len(w)
    if a and b:
        for t, (s, v) in enumerate(p.states(w, steps)):
            checkpoints[e+24*t] = (17+24*s, encode(v))
        bound = e+24*t
    birth = None
    for i, (phase, v) in enumerate(q.states(tape, bound)):
        if i in checkpoints and (phase, v) != checkpoints[i]:
            raise AssertionError(("rewrite disagrees", i, v, checkpoints[i]))
        if birth is None and "0110" in v:
            birth = i
    if i != bound or bool(v) != bool(checkpoints.get(bound, (0, ""))[1]):
        raise AssertionError("wrong terminal command or tape")
    if birth != (None if a and b else c+(6 if a else 3)):
        raise AssertionError("incorrect first marker")
    half = (sum(map(len, q.rules))+1)//2
    stride = 101 << (half.bit_length()+half)
    book = stride*(age(k, first)-age(0, tape))
    tick = stride*(age(j, choice)-age(0, tape))
    if not 0 < book < tick or (tick-book) % stride:
        raise AssertionError("invalid command calendar")
    return Trial(birth, k, j, e, None if v else i, book, tick)


def exhaustive():
    count = 0
    for size in (1, 2):
        for rules in product(words(2), repeat=size):
            for w in words(3):
                for a, b in product((0, 1), repeat=2):
                    source(Program(rules), w, a, b)
                    count += 1
    return count


def tap(x, j):
    i = (walk(x, 1 << j) ^ x).bit_length()-1
    if i < 0:
        raise ValueError("rank outside finite strip")
    return i


def place(x, i, bit):
    return ((x >> (i+1)) << (i+1)) | (int(bit) << i)


def reduced(w, native=None, check_alarm=False):
    """Load a finite word, wait three ticks, then use the next two ranks.

    Backfit from tick five and verify *all* ranks on the installed rows.
    The eastern high is bit 127 on a 128-cell moving strip.
    """
    k = len(binary(w))
    if k > 10:
        raise ValueError("reduced test accepts up to ten bank bits")
    x = 1 << 127
    prior = []
    for j, bit in enumerate(w):
        i = tap(x, j)
        prior.append(i)
        x = place(x, i, bit)
    y = walk(x, 3)
    u = tap(y, k)
    tail = f"{y:0128b}"[::-1][u+1:]
    starts, pins = [], []
    for a, b in product((0, 1), repeat=2):
        v = tap(place(y, u, a), k+1)
        row, lo, hi, _, _ = install(u-v, a, b, tail, setup=5)
        if hi-lo != u-v:
            raise AssertionError("wrong geometry")
        starts.append(sum(row[hi-u-5+i] << i for i in range(128)))
        pins.append(prior+[u, v])
        if check_alarm:
            replay(u-v, a, b, tail, setup=5)
    early = advance(starts, 2, native)
    late = advance(starts, 5, native)
    for j in range(k+2):
        toggled = advance(starts, 1 << j, native)
        for n, (z, t) in enumerate(zip(starts, toggled)):
            i = pins[n][j]
            if (z ^ t).bit_length()-1 != i:
                raise AssertionError(("wrong rank", j, n))
            expected = int(w[j]) if j < k else (n//2 if j == k else 1-n%2)
            if ((early if j < k else late)[n] >> i) & 1 != expected:
                raise AssertionError(("wrong cell value", j, n))
    return tuple(tuple(p) for p in pins)


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    runner = args.parse_args().native
    print("source runs", exhaustive())
    for i in range(64):
        reduced(f"{i:06b}", runner, check_alarm=i in (0, 27, 63))
    print("reduced physical runs", 64*4)
