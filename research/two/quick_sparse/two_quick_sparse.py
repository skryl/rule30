"""Sharp small stationary readouts of the two-counter mixer."""
import argparse
from collections import deque

from research.two.quick.two_quick import replay, seed


def triple(bits, middle, span, value):
    """Emit end times using one column and a fixed three-sample predicate."""
    if not 0 < middle < span or value not in ("0", "1"):
        raise ValueError("need a binary value and distinct ordered probes")
    history = deque(maxlen=span+1)
    for t, bit in enumerate(bits):
        history.append(bit)
        if len(history) > span and history[0] == history[middle] == bit == value:
            yield t


def scan(rows):
    """Return the actual completion ticks for each of four fixed readers."""
    one = tuple(triple((r[1] for r in rows), 5, 22, "1"))
    two = tuple(triple((r[2] for r in rows), 17, 25, "0"))
    corner = tuple(t for t in range(1, len(rows))
                   if rows[t-1][1] == "0" and rows[t][1:3] == "00")
    four = tuple(t for t, r in enumerate(rows) if r[:4] == "0000")
    return one, two, corner, four


def pair_witness(rows):
    """Check all lags up to reduction by a 240-tick period on input (0,1)."""
    positions = (0, 12, 4, 22, 8, 18, 356, 15, 11, 47, 10, 35, 321, 331, 312, 302, 21, 31, 3)
    tail = rows[1440:]
    if len(tail) < 1200:
        raise ValueError("need coverage of the two last slots and three blank slots")
    for b in (1, 2):
        for c in (1, 2):
            for d in range(720):
                words = {tail[i][b]+tail[i+d][c] for i in positions}
                expected = {"00", "11"} if b == c and d == 0 else {"00", "01", "10", "11"}
                if words != expected:
                    return False
    return True


def short_gaps(rows, column, span):
    """Enumerate missing shorter three-sample patterns in the witness."""
    x = int("".join(row[column] for row in rows[1440:2640][::-1]), 2)
    mask = (1 << 480)-1
    for j in range(2, span):
        for i in range(1, j):
            for word in range(8):
                u = mask
                for k, delay in enumerate((0, i, j)):
                    u &= (x if (word >> k) & 1 else ~x) >> delay
                if not u:
                    yield i, j, word


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    args = parser.parse_args()
    board = seed(args.x, args.y)
    for edit in (None, 0):
        trace = replay(board, edit)
        a, b, c, d = scan(trace.rows)
        mode = "Ordinary" if edit is None else "Inverted"
        print(f"{mode} site 1 {a}, site 2 {b}, corner {c}, four cells {d}")
