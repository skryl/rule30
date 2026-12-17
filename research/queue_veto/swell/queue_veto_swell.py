"""Stationary six-bit alarm and two generated probes on a growing cyclic queue.

Only the independently replayed source uses moving ranks or times. The
detector receives the single vertical trace at site 6 from initialization.
"""
from argparse import ArgumentParser
from collections import deque
from itertools import islice, product

from research.flare.first.flare_first import step
from research.general.orbits.orbits import sample
from research.penta.needle.penta_needle import commands
from research.general.rule30.rule30 import Row
from research.general.tide_watch.tide_watch import TONE, alarm, board as reference


PAIRS = tuple(product(range(2), repeat=2))
BASE, A, B = 0x201872C94, 0x6CCDE5E8, 0x28DAB208
BIAS = (-60, -26, -3, -2, -12, 0, -10, -20, -30, -40, -50)


def program(a, b):
    return (f"{a}{b}", "0", "1", "11", "")+("11",)*6


def data(a, b):
    return BASE ^ (A*a) ^ (B*b)


def board(a, b):
    base = reference(True)
    literal = f"{data(a, b):b}"[::-1]
    return Row(base.data[:6]+literal, 0, base.left)


def taps(z):
    """Compute ranks directly by advancing the upper suffix."""
    out = []
    u = z
    for t in range(1, 17):
        u = step(u)
        if not t & (t-1):
            if u == z:
                raise AssertionError("rank exceeds physical patch")
            out.append(5+(z ^ u).bit_length())
    return tuple(out)


def source(a, b, i=0, j=0, count=1100):
    """Finite check of queue evolution and the strictly increasing score."""
    rules = program(a, b)
    word = deque("1")
    previous = 0
    for k in range(count):
        if not word:
            return k
        if k == 1 and "".join(word) != f"{a}{b}":
            raise AssertionError("pair not written")
        if k == 2 and "".join(word) != str(b)+"0"*(a ^ i):
            raise AssertionError("wrong survivor")
        if k >= 2 and (a ^ i, b ^ j) == (0, 1):
            charge = 2*word.count("1")-len(word)
            if k == 2 and j:
                charge += 2
            score = 11*charge+BIAS[k % 11]
            if score <= previous or k+6 > 11*len(word):
                raise AssertionError((k, score, len(word)))
            previous = score
        h = int(word.popleft()) ^ (i if k == 1 else j if k == 2 else 0)
        if h:
            word.extend(rules[k % 11])
    return None


def replay(a, b, i=0, j=0, backend="auto", through=600):
    x = board(a, b)
    positions = taps(data(a, b))
    phase = step(data(a, b)) >> (positions[3]-6) & 1
    first = (17, 17+positions[1])
    u = 33+(32+8*phase)*(a ^ i)
    second = (u, u+positions[2])
    edits = [slot for slot, f in ((first, i), (second, j)) if f]
    probes = {(t, t+r) for t in range(1, 322) for r in positions}
    queries = sorted(probes | {(t, 6) for t in range(through+1)})
    name, values = sample(x, [(*r, 1) for r in queries], backend, flips=edits)
    observed = {r: int(v) for r, v in zip(queries, values)}
    if (observed[first], observed[second]) != (a, b):
        raise AssertionError((a, b, i, j, observed[first], observed[second]))

    def read(t, k):
        r = (1+t, 1+t+positions[k])
        return observed[r] ^ int(r in edits)

    writer = commands(program(a, b), 1, read)
    opening = list(islice(writer, 3))
    if [(t, e, h) for _, t, e, h, _ in opening] != [
            (0, 1, 1), (16, 3, a ^ i), (u-1, 3+(a ^ i), b ^ j)]:
        raise AssertionError(opening)
    empty = source(a, b, i, j)
    if not (i or j) and empty is not None:
        rest = list(writer)
        if len(rest)+3 != empty:
            raise AssertionError(rest)
    column = "".join(str(observed[t, 6]) for t in range(through+1))
    heard = alarm(column)
    deviation = next((t for t, c in enumerate(column) if c != TONE[t % 22]), None)
    if (empty is None) != (heard is None) or heard != deviation:
        raise AssertionError((empty, heard, deviation))
    if not (i or j) and heard is not None and heard-5 <= 1+(2*empty << empty):
        raise AssertionError((empty, heard))
    return name, first, second, heard, column


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for (a, b), (i, j) in product(PAIRS, PAIRS):
        name, first, second, result, _ = replay(a, b, i, j, args.backend)
        print(name, f"program={a}{b}", f"edits={i}{j}", first, second, result)
