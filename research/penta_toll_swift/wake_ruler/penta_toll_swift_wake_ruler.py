"""Independent controlled toggles with exact repeated and continuous alarms."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import Row, binary


def seed(gates):
    """One literal packet per ABC triple. Position zero is the eastern end."""
    parts = []
    for g in gates:
        if len(binary(g)) != 3:
            raise ValueError("each packet needs three bits A, B, C")
        a, b, c = g
        parts.append("10000000" + b + a + "1" + c)
    word = "".join(parts)
    return Row(word[::-1], 1-len(word))


def depth(i):
    if i < 0:
        raise ValueError("negative packet index")
    return 12*i+11


def date(i, m=0):
    if m < 0:
        raise ValueError("negative visit index")
    return (2*m+1)*(1 << depth(i))+2


def path(t):
    """Jumping path. Every gate is visited again and again."""
    if t < 0:
        raise ValueError("negative date")
    n = t-2
    return t+1 if n <= 0 else t-((n & -n).bit_length()-1)


def glide(t):
    """Continuous path. Every gate is visited once."""
    if t < 0:
        raise ValueError("negative date")
    return t-((t-2).bit_length()-1) if t > 2 else t


def repeated(current):
    """Offsets 0, 5, 6, 7 on the current row."""
    return current[0] == current[7] == "1" and current[5:7] == "00"


def smooth(current, previous):
    """Current offsets 0, 6 and previous offsets 6, 8."""
    return (current[0] == previous[8] == "1" and
            current[6] == previous[6] == "0")


def advance(state):
    """One exact Rule 30 update in the frame moving east at unit speed."""
    return state ^ ((state << 1) | (state << 2))


def window(state, lag):
    """Nine cells in increasing spatial order, zero beyond the right edge."""
    return format((state << (8-lag) if lag < 8 else state >> (lag-8)) & 511, "09b")


def packed(gates):
    return int(seed(gates).data or "0", 2)


class Result(NamedTuple):
    abc: str
    sum_bit: int
    output: int
    first: int
    next_visit: int
    repeated_taps: str
    smooth_taps: str


def lanes(gates, m=0):
    """Use the exact return theorem to read the original two generating rows."""
    row1 = advance(packed(gates))
    row2 = advance(row1)
    for i, abc in enumerate(gates):
        k = depth(i)
        start = date(i, m)
        previous = window(row1, k-1)
        current = window(row2, k)
        assert start-path(start) == k == date(i)-glide(date(i))
        assert glide(date(i)) == glide(date(i)-1)
        assert repeated(current) == smooth(current, previous) == (current[0] == "1")
        yield Result(abc, int(previous[1]), int(current[0]), start, date(i, m+1),
                     current[0]+current[5:8], current[0]+current[6]+previous[6]+previous[8])


class Reports(NamedTuple):
    repeated: list
    smooth: list


def direct(gates, through, flip=None):
    """No clock shortcuts. Optional (tick, lag) changes one bit before reading."""
    if through < 0:
        raise ValueError("negative horizon")
    if flip is not None and (flip[0] < 0 or flip[1] < 0):
        raise ValueError("negative flip date or lag")
    # Neither path can ask for a more westerly slot by this horizon.
    mask = (1 << max(1, through.bit_length()))-1
    state = packed(gates) & mask
    reports = Reports([], [])
    previous = None
    for t in range(through+1):
        if flip is not None and t == flip[0]:
            state ^= (1 << flip[1]) & mask
        if repeated(window(state, t-path(t))):
            reports.repeated.append(t)
        current = window(state, t-glide(t))
        if previous is not None and smooth(current, previous):
            reports.smooth.append(t)
        previous = current
        state = advance(state) & mask
    return reports


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("gates", nargs="*", help="one ABC triple per lane")
    parser.add_argument("--visit", type=int, default=0, help="zero-based repeat index")
    parser.add_argument("--through", type=int, help="also run every tick through this date")
    parser.add_argument("--flip-sum", type=int, help="also reverse a sum at tick 1 in this lane")
    args = parser.parse_args()
    if args.flip_sum is not None and (
        args.through is None or not 0 <= args.flip_sum < len(args.gates)
    ):
        parser.error("--flip-sum needs a lane and --through")
    print("lane ABC sum output visit next repeat_taps glide_taps")
    for i, lane in enumerate(lanes(args.gates, args.visit)):
        print(i, *lane)
    if args.through is not None:
        print("direct", direct(args.gates, args.through))
        if args.flip_sum is not None:
            flip = (1, depth(args.flip_sum)-2)
            print("altered", direct(args.gates, args.through, flip))


if __name__ == "__main__":
    main()
