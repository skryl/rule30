"""Select a destination and reread its new value at any group of four taps."""
import argparse
from dataclasses import dataclass

from research.general.tapped.tapped import Controller


@dataclass(frozen=True)
class Choice:
    stride: int
    base: int
    polarity: int
    lag: int
    left: int
    right: int

    def destination(self, a):
        return 1 if a ^ self.polarity else 2


def configure(bits):
    """Use the same constants for every occurrence at the chosen group."""
    for stride in (1, 3):
        for base in (0, 1):
            armed = [k for k in range(8) if bits[k][1] == base]
            if not all((bits[k][1] ^ bits[k+stride][1]) !=
                       (bits[k][2] ^ bits[k+stride][2]) for k in armed):
                continue
            polarity, = {bits[k][0] ^ bits[k][1] ^ bits[k+stride][1] for k in armed}
            left, = {bits[k][2] ^ bits[k+2][2] ^ bits[k][1]
                     for k in range(8) if bits[k][0] == polarity}
            for lag in (0, 2):
                biases = {bits[k+lag][3] ^ bits[k+lag+4][3] ^ bits[k][2]
                          for k in range(8) if bits[k][0] != polarity}
                if len(biases) == 1:
                    return Choice(stride, base, polarity, lag, left, biases.pop())
    raise AssertionError("no choice of timing")


def execute(i, start=0):
    board = Controller(i, start)
    rail = board.rail
    c = configure(board.bits)
    bits = lambda row: rail.bits4(row, i)

    def steps(row, n):
        return rail.advance(row, board.period*n)

    def read(row):
        # The two observations are the actual receiver before and after.
        if bits(row)[0] == c.polarity:
            return bits(row)[2] ^ bits(steps(row, 2))[2]
        u = steps(row, c.lag)
        return bits(u)[3] ^ bits(steps(u, 4))[3]

    def change(k, j):
        # The replacement code comes from a different phase. Only the
        # interval between the chosen tap and Z can change.
        a = board.rows[k]
        goal = list(bits(a))
        goal[j] ^= 1
        index = board.bits[:16].index(tuple(goal))
        low = (1 << rail.pos[i+3])-1
        b = (a & low) | (board.rows[index] & ~low)
        assert bits(b) == tuple(goal)
        assert (a ^ b) >> (rail.pos[i+j]+1) == 0
        return b

    for k in range(1, 17):
        a, b, d, _ = board.bits[k]
        if b != c.base:
            continue
        assert a != board.bits[k-1][0]
        chosen = c.destination(a)
        t = k+c.stride
        new = board.rows[t]
        flipped = steps(change(k, 0), c.stride)
        for j, old in ((1, b), (2, d)):
            assert bits(new)[j] == old ^ (j == chosen)
            assert bits(flipped)[j] == old ^ (j != chosen)
        value = read(new)
        expected = bits(new)[chosen] ^ (c.left if chosen == 1 else c.right)
        assert value == expected
        for j in (1, 2):
            assert (read(change(t, j)) != value) == (j == chosen)
        yield (board.time(k), board.time(t), a, chosen, (b, d),
               bits(new)[1:3], value, c)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("level", type=int, nargs="?", default=0)
    parser.add_argument("--start", type=int, default=0, help="tick, multiple of twelve")
    args = parser.parse_args()
    events = list(execute(args.level, args.start))
    print(events[0][-1])
    print("   select     write   A   target   B,D before and after     receiver change")
    for t, w, a, j, old, new, gate, _ in events:
        print(f"{t:9d} {w:9d}   {a}        {'BD'[j-1]}    {old} → {new}          {gate}")
