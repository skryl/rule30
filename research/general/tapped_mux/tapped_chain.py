"""A physical selector writes the next selector, stopping at a chosen depth."""
import argparse

from research.general.tapped.tapped import Controller, Rail
from research.general.tapped_mux.tapped_select import configure
from research.general.ruler.ruler import PERIOD


def schedule(length, level=0, start=0):
    """Return the observation time, final time and stage choices."""
    if length < 0 or level < 0 or start < 0 or start % 12:
        raise ValueError("nonnegative length and level and a start divisible by 12 required")
    board = Controller(level, start)
    c = configure(board.bits)
    leave = int(length == 0)
    r, = [j for j in range(4) if board.bits[j][:2] == (leave ^ c.polarity, c.base)]
    t = board.time(r)
    w = t+board.period*c.stride
    if leave:
        return t, w, [c]
    later, finish, plans = schedule(length-1, level+2, w)
    assert (later-w) % (4*board.period) == 0
    return t+later-w, finish, [c]+plans


def chain(length, level=0, start=0):
    t, finish, choices = schedule(length, level, start)
    assert t-start < (PERIOD << level)*4**(length+1)
    rail = Rail(level+2*length+4)
    row = rail.advance(rail.initial, t)
    previous = None
    for j, c in enumerate(choices):
        i = level+2*j
        a, b, d, z = rail.bits4(row, i)
        assert a == previous or previous is None
        assert b == c.base
        assert (a ^ c.polarity) == int(j == length)
        interval = (PERIOD << i)*c.stride
        row = rail.advance(row, interval)
        _, b1, d1, _ = rail.bits4(row, i)
        assert b1 == b ^ int(j == length) and d1 == d ^ int(j != length)
        target = i+1 if j == length else i+2
        yield t, t+interval, i, a, target, b1 if j == length else d1
        t += interval
        previous = d1
    assert t == finish


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int, default=3, nargs="?")
    parser.add_argument("--level", type=int, default=0)
    parser.add_argument("--start", type=int, default=0)
    args = parser.parse_args()
    print("    read       write    input tap    value    output tap    value")
    for t, u, i, a, j, v in chain(args.length, args.level, args.start):
        print(f"{t:8d}  {u:10d}          {i:3d}      {a}          {j:3d}      {v}")
