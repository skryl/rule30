"""Eight full-adder inputs, repeated raw feedback and two fixed alarms."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.counter.fanout import advance
from research.general.rule30.rule30 import Row, binary


def seed(word):
    if len(binary(word)) != 3:
        raise ValueError("expected a binary triple ABC")
    return Row("1ABCAAB1000000001".translate(str.maketrans("ABC", word)))


def time(index):
    if index < 0:
        raise ValueError("negative return index")
    return 34+8*index


def path(t, three=False, continuous=False):
    """Absolute position, entirely independent of the data and previous samples."""
    if t < 0:
        raise ValueError("negative date")
    origin, visit = (28, 34) if three else (9, 14)
    if continuous:
        return origin-t+int(t >= visit)
    return origin-t+int(t % 8 == visit % 8)


def alarm(older, now, three=False):
    """Both three-cell windows are in increasing order ending at the path."""
    if three:
        return older == "000" and now[2] == "1"
    return older[0] == now[2] == "0" and older[2] == "1"


def window(state, j):
    return format((state >> (j-2)) & 7, "03b")[::-1]


def rows(word, through, flip=None, width=30):
    """Exact western prefix. Diagnostic flip=(absolute tick, moving coordinate)."""
    if through < 0 or width < 30:
        raise ValueError("expected nonnegative dates and at least thirty sites")
    if flip is not None and not (0 <= flip[0] <= through and 0 <= flip[1] < width):
        raise ValueError("diagnostic change outside the replay")
    state = int(seed(word).data[::-1], 2)
    mask = (1 << width)-1
    for t in range(through+1):
        if flip is not None and flip[0] == t:
            state ^= 1 << flip[1]
        yield state
        state = advance(state, mask)


class Output(NamedTuple):
    tick: int
    carry: int
    guard: int
    total: int
    joined: int


class Replay(NamedTuple):
    outputs: list
    carry: list
    three: list
    carry_once: list
    three_once: list


def replay(word, through=66, flip=None):
    out = Replay([], [], [], [], [])
    previous = [None]*4
    last = 0
    for t, state in enumerate(rows(word, through, flip)):
        for i in range(4):
            three, single = bool(i % 2), i >= 2
            current = window(state, path(t, three, single)+t)
            if t and alarm(previous[i], current, three):
                out[i+1].append(t)
            previous[i] = current
        if t >= 35 and (t-35) % 8 == 0:
            carry, guard, total = map(int, window(last, 29))
            out.outputs.append(Output(t-1, carry, guard, total, state >> 29 & 1))
        last = state
    return out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="111", help="ABC operand bits")
    parser.add_argument("--through", type=int, default=66)
    parser.add_argument("--reverse-carry", type=int, help="also reverse one carry at return n")
    args = parser.parse_args()
    print("seed", seed(args.word).data)
    runs = [("ordinary", None)]
    if args.reverse_carry is not None:
        runs.append(("diagnostic", (time(args.reverse_carry), 27)))
    for name, flip in runs:
        print(name)
        output = replay(args.word, args.through, flip)
        print("tick  carry guard sum joined")
        for t, carry, guard, total, joined in output.outputs:
            print(f"{t:4d}    {carry}     {guard}    {total}    {joined}")
        print("carry reports", output.carry)
        print("both high", output.three)
        print("one visit", output.carry_once, output.three_once)


if __name__ == "__main__":
    main()
