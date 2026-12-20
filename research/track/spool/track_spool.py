"""Two observations of a growing eight-rule orbit in a one-cell Rule 30 seed.

Uses exact inverse scans on finite prefixes to jump to scheduled rows.
A literal cyclic tag interpreter supplies a separate comparison.
"""
from argparse import ArgumentParser
from collections import deque

from research.general.ring_scan.ring_scan import bits, pack, passes, push, scan

X = ("10000000", "01000000")
Y = ("00100000", "00010000")
RULES = (Y[0] + "0000", Y[1] + "0000", *X, Y[0] + "0000",
         (Y[0] + Y[1]) * 2 + "0000", "", "")
XS = (24, 27, 28, 29, 33, 34, 35, 39, 40, 42, 45, 46, 47, 51, 52, 53)
YS = (1, 2, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16,
      22, 23, 24, 25, 26, 27, 28, 29,
      39, 40, 41, 42, 43, 44, 45, 46,
      76, 77, 78, 79, 80, 81, 82, 83,
      93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106)
BRANCH = (24, 9, 10, 11, 15, 16, 17, 21, 22, 6, 23, 27, 28, 29, 33, 34)
FIRST = (31, 32, 36, 33, 34, 35, 37, 38, 39, 40, 41, 43)
LIVE = (22, 23, 24, 25, 26, 27, 28, 29, 3, 4, 5, 6, 7, 8, 9, 10)
LAST = (11, 13, 14, 15)


def epoch(tape, phase):
    pending = deque(tape)
    for _ in range(len(pending)):
        if pending.popleft() == "1":
            pending.extend(RULES[phase])
        phase = (phase + 1) % 8
    return "".join(pending), phase


def reverse(k, i):
    """Old slots at even positions, new slots at odd positions."""
    slot = 0
    for _ in range(k):
        slot = 2 * slot + i % 2
        i >>= 1
    return slot


def ordered(k, y):
    n = 1 << k
    pitch, offsets = (108, YS) if y else (54, XS)
    return [pitch * (n + i) + r for i in range(n) for r in offsets]


def branch(k, y):
    n = 1 << k
    result = []
    for i in range(n):
        base = 60 * reverse(k, i)
        result.extend(base + r for r in (FIRST + LIVE if y else BRANCH))
        if y:
            result.extend(base + 60 * n + r for r in LIVE + LAST)
    return result


def sample(k, y):
    """Read the needed 216N-ray prefix by scans from a single high."""
    width = 216 << k
    return passes((1,) + (0,) * (width - 1), 8 if y else 7)


def observe(word, positions):
    return "".join(str(word[r]) for r in positions), 4 * word[0]


def replay(rounds):
    tape, phase = "".join(X), 4
    for k in range(rounds):
        for y in (False, True):
            actual = sample(k, y)
            for layout in (ordered, branch):
                pos = layout(k, y)
                measured = observe(actual, pos)
                if measured != (tape, phase):
                    raise AssertionError((k, y, layout.__name__, measured, tape, phase))
            yield k, y, phase, tape
            tape, phase = epoch(tape, phase)


def cut_x(k, pair):
    """Clear the one-symbol high of this X pair, then compare two rows."""
    x = sample(k, False)
    address = branch(k, False)[16 * pair + 9]
    assert x[address] == 1
    edited = x[:address] + (0,) + x[address + 1:]
    y, _ = scan(edited)
    children = branch(k, True)[48 * pair + 12:48 * (pair + 1)]
    rays = [children[r] for r in (2, 11, 18, 27)]
    before = observe(y, rays)[0]
    after = observe(bits(push(pack(y)), len(y)), rays)[0]
    return address, before, after


def cut_y(k, mask):
    """At Y(k), assign all active highs. Read them one tick later in X(k+1)."""
    if len(mask) != 4 << k or any(d not in "01" for d in mask):
        raise ValueError("Use four bits per parent pair.")
    y = list(sample(k, True))
    slots = branch(k, True)
    for i, bit in enumerate(mask):
        ray = slots[48 * (i // 4) + (14, 23, 30, 39)[i % 4]]
        assert y[ray] == 1
        y[ray] = int(bit)
    children = bits(push(pack(y)), len(y))
    return observe(children, branch(k + 1, False))[0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rounds", type=int, nargs="?", default=4)
    parser.add_argument("--cut-x", type=int, metavar="PAIR", help="last round only")
    parser.add_argument("--cut-y", metavar="MASK", help="last round only")
    args = parser.parse_args()
    if not 1 <= args.rounds <= 12:
        parser.error("Use 1 to 12 rounds for this finite replay.")
    for k, y, phase, tape in replay(args.rounds):
        when = f"2^{(432 if y else 216) << k} - {8 if y else 7}"
        print(f"{'Y' if y else 'X'}{k}  phase {phase}  {len(tape)} bits  tick {when}")
    k = args.rounds - 1
    if args.cut_x is not None:
        if not 0 <= args.cut_x < 1 << k:
            parser.error("Pair out of range in the final round.")
        r, y, x = cut_x(k, args.cut_x)
        print(f"Cleared ray {r} at X{k}. Four Y highs {y}. Four next X highs {x}.")
    if args.cut_y is not None:
        try:
            print("Next X on Y edit", cut_y(k, args.cut_y))
        except ValueError as err:
            parser.error(str(err))


if __name__ == "__main__":
    main()
