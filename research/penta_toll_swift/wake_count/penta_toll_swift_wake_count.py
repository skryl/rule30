"""A raw two-bit countdown with a stationary zero detector."""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.penta_toll_swift.bell.penta_toll_swift_bell import read
from research.penta_toll_swift.wake_adder.penta_toll_swift_wake_adder import origin, packed


PORTS = (-20, -25, -30, -35)


class Turn(NamedTuple):
    tick: int
    site: int
    old: int
    written: int
    emitted: int
    flag: int
    new: int


class Replay(NamedTuple):
    ports: tuple
    first: int
    turns: tuple
    edit: tuple


def signal(plate):
    """A fixed 53-cell window from site −35 through 17, on a single row."""
    return any(plate[i+35:i+42] == "1101110" and plate[i+72] == "1" for i in PORTS)


def visible(state, t, d):
    return ''.join(str(read(state, t, i+t-d)) for i in range(-35, 18))


def ports(plate):
    return tuple(i for i in PORTS if plate[i+35:i+42] == "1101110")


def value(rows, t):
    return read(rows[t], t, 91)+2*read(rows[t], t, 114)


def turn(rows, t, d):
    site = d+113-t
    old = value(rows, t)
    new = value(rows, t+5)
    written = read(rows[t+1], t+1, 114)
    emitted = read(rows[t+3], t+3, 116)
    flag = read(rows[t+3], t+3, 117)
    return Turn(t, site, old, written, emitted, flag, new)


def replay(n, b, c, *, change=None):
    d = origin(n)
    end = d+115
    count = 27+8*n
    edits = ()
    if change is not None:
        if not 0 <= change < count:
            raise ValueError(f"choose an earlier turn between 0 and {count-1}")
        t = 611+5*change
        edits = ((t, d+114-t),)
    rows = packed(b, c, d, end+2, edits, last_ray=132)
    marked = []
    reports = []
    for t, state in enumerate(rows[:end+1]):
        plate = visible(state, t, d)
        for i in ports(plate):
            marked.append((t, i))
        if signal(plate):
            reports.append(t)
    turns = tuple(turn(rows, 610+5*k, d) for k in range(count+4))
    if turns[0].old != b+2*c:
        raise RuntimeError("input did not reach the raw register")
    for index, step in enumerate(turns):
        if index == change:
            continue
        if (step.old-1) % 4 != step.new or step.emitted != step.new//2:
            raise RuntimeError("the raw pair failed to decrement")
        if step.flag != (step.new == 0) or step.written == step.emitted:
            raise RuntimeError("the physical zero test or emitted bit failed")
    if marked != [(d+100+5*k, i) for k, i in enumerate(PORTS)]:
        raise RuntimeError("unexpected spatial marker")
    expected = d+100+5*(b+2*(c ^ int(change is not None)))
    if reports != [expected]:
        raise RuntimeError("the detector failed to report exactly once through the fourth turn")
    return Replay(tuple(marked), reports[0], turns, edits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--change", type=int, help="reverse one generated XOR on this earlier turn")
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    try:
        print("BC    Initial    Next four states    Zero flags    First report")
        for b, c in product(range(2), repeat=2):
            r = replay(args.delay, b, c, change=args.change)
            turns = r.turns[-4:]
            states = ' '.join(str(t.new) for t in turns)
            flags = ''.join(str(t.flag) for t in turns)
            print(f"{b}{c}    {r.turns[0].old:7}    {states:>16}    {flags:>10}    {r.first:12}")
            if args.details:
                if r.edit:
                    print("  Isolated diagnostic at (tick, site)", r.edit[0])
                for step, mark in zip(turns, r.ports):
                    print("  Tick", step.tick, "state", step.old, "to", step.new,
                          "generated XOR", step.written, "at", step.site,
                          "zero flag", step.flag, "at", mark[0], "site", mark[1]+37)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
