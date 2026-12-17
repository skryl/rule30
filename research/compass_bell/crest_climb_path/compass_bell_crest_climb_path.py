"""Direct queries for every Climb tape, given a physical comparison row."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_climb import compass_bell_crest_climb as climb
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary

AMOUNT = tuple(u.count("U")-u.count("D") for u in climb.WRITES)


def lane(q, r):
    return (q+7*(r % 2)) % 14


@dataclass(frozen=True)
class Registers:
    start: int
    total: int
    final: int
    first: int
    second: int
    stride: int

    def age(self, n):
        if n < 0:
            raise ValueError("negative age")
        if not n:
            return 0
        if n == self.first:
            return 1
        return 2+max(0, n-self.first-self.second)//self.stride

    def phase(self, depth):
        if not depth:
            return 0
        q, r = self.start, self.total
        if q % 7 and depth >= 3:
            return self.final
        for _ in range(depth-1):
            q, r = lane(q, r), (5*r+q//7)//2
        return q


def registers(w):
    start = q = len(binary(w)) % 14
    total = next_total = 0
    first = second = 1
    for i, b in enumerate(w):
        if b == "0":
            continue
        first += i % 7 == 3
        delta = AMOUNT[i % 14]
        total += delta
        for j, h in enumerate(climb.P.rules[i % 14]):
            if h == "1":
                second += (q+j) % 7 == 3
                next_total += AMOUNT[(q+j) % 14]
        q = lane(q, delta)
    return Registers(start, total, lane(q, next_total), first, second, 1 if start % 7 else second)


def slot(w, r, d, i):
    """One root and a base-21 address. No previous frame or comparison is read."""
    if d < 0 or i < 0:
        raise ValueError("negative slot or generation")
    if d > 2 and r.start % 7:
        return "-"
    root, i = divmod(i, 21**d)
    if root >= len(w):
        return "-"
    b, q = w[root], root % 14
    rank = sum(AMOUNT[j % 14] for j, x in enumerate(w[:root]) if x == "1")
    phase, total = r.start, r.total
    for k in range(d):
        digit, i = divmod(i, 21**(d-k-1))
        if b == "0":
            return "-"
        rule = climb.P.rules[q]
        if digit >= len(rule):
            return "-"
        if k:
            rank = (5*rank+phase//7)//2
            phase, total = lane(phase, total), (5*total+phase//7)//2
        left = lane(phase, rank)
        for j, bit in enumerate(rule[:digit]):
            if bit == "1":
                rank += (1, -1, 0, 0, 0, 0, 0)[j % 7]
        b, q = rule[digit], (left+digit) % 14
    return b


def inspect(window, i):
    raw = climb.dial.recover(window)
    if raw is None:
        return None
    w, age = raw
    r = registers(w)
    d = r.age(age)
    return d, r.phase(d), slot(w, r, d, i)


def replay(w, d, i, backend="auto"):
    if min(i, d) < 0:
        raise ValueError("negative slot or generation")
    lines = list(climb.route(w))
    stream = [pair for line in lines for pair in line]
    elapsed = sum(map(len, list(climb.route(w, d))[:d]))
    row = climb.dial.board(stream, w)
    r = climb.dial.radius(len(w), elapsed)
    windows = [(t, 0, 2) for t in range(400*elapsed)]+[(400*elapsed, -r, 2*r+1)]
    _, cells = sample(row, windows, backend)
    if "01" in cells[:-1]:
        raise ValueError("the live trajectory ended earlier")
    result = inspect(cells[-1], i)
    if d <= 3:
        q, slots = climb.padded.frame(climb.P, w, d)
        expected = slots[i] if i < len(slots) else "-"
        if result != (d, q, expected):
            raise AssertionError(("direct path", d, q, expected, result))
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default=climb.seed("11111100"))
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--slot", type=int, default=66)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.tape, args.depth, args.slot, args.backend))
