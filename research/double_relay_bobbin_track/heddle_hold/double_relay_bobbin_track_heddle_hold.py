"""Replay a one-bit stationary alarm and reconstruct its Lean certificates."""
from research import REPO_ROOT
from argparse import ArgumentParser
from pathlib import Path
import re

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install, replay
from research.flare.first.flare_first import packed, step
from research.general.rule30.rule30 import binary

LOW = "00010011110"
HIGH = "10111111110"
BRIDGE = "00010001000"
QUIET = 0xBEF0997A
RECEIVER = 0x198D8A2CE
WEST = (0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1)  # site -1


def hold(b, east="", right="0"):
    """A low or high register at site 2 with common stock through site 35."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return install(packed((QUIET >> 2) | b, 34) + east, right)


def switch(b, east="", right="0"):
    """Site 34 alone selects the future mode, independent of sites 35 and up."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return install(packed(RECEIVER >> 2, 32) + str(int(b)) + east, right)


def occurrences(column, pattern):
    """All starts of overlapping windows, without a clock."""
    if not binary(pattern):
        raise ValueError("empty pattern")
    return tuple(i for i in range(len(binary(column))) if column.startswith(pattern, i))


def ideal(b, ticks):
    """Site 2 through and including ticks."""
    if ticks < 0 or b not in (0, 1):
        raise ValueError("expected a bit and a nonnegative horizon")
    repeat = 1 + ticks // 11
    col = HIGH + (LOW*4 + BRIDGE + HIGH*repeat if b else LOW*repeat)
    return col[:ticks+1]


def _advance(states, t, width):
    west = WEST[t % 11]
    mask = (1 << width) - 1
    return {step(west | (z << 1) | (e << (width+1))) & mask
            for z in states for e in (0, 1)}


def _invariant(b):
    """Least closed supersets of the two seeds at each phase."""
    width, root = (8, 0x7E) if b else (36, QUIET)
    front = seen = {root}
    while front:
        for t in range(11):
            front = _advance(front, t, width)
        front -= seen
        seen |= front
    fields = []
    states = seen
    for t in range(11):
        fields.append(sorted(states))
        if any(z >> 2 & 1 != int((HIGH if b else LOW)[t]) for z in states):
            raise AssertionError(("trace", b, t))
        states = _advance(states, t, width)
    if not states <= seen or any((z >> 3 & 3) != 3 for z in seen):
        raise AssertionError(("bad invariant", b))
    return fields


def _enough(states, width, t, expected):
    """Removing more bits is safe only if the high route still closes."""
    for i in range(t, 77):
        if any(z >> 2 & 1 != int(expected[i]) for z in states):
            return False
        states = _advance(states, i, width)
    return all(z % 32 == 30 for z in states)


def _path(b, field):
    """Use the narrowest locally sufficient width at each high-route tick."""
    states = {RECEIVER + (b << 34) + (v << 35) for v in (0, 1)}
    expected = ideal(b, 77)
    width = 36
    route = []
    for t in range(78 if b else 34):
        while b and width > 5:
            shorter = {z % (1 << (width-1)) for z in states}
            if not _enough(shorter, width-1, t, expected):
                break
            width, states = width-1, shorter
        if any(z >> 2 & 1 != int(expected[t]) for z in states):
            raise AssertionError(("wrong sample", b, t))
        route.append((width, sorted(states)))
        states = _advance(states, t, width)
    w, last = route[-1]
    if not ((w, last) == (5, [30]) if b else w == 36 and set(last) <= set(field[0])):
        raise AssertionError(("no permanent state", b))
    return route


def certify():
    """Recompute the prefix sets from the raw transition and compare with Lean."""
    root = REPO_ROOT / "Rule30"
    inv = (root / "DoubleRelayBobbinTrackHeddleHold.lean").read_text()
    data = (root / "DoubleRelayBobbinTrackHeddleSwitchData.lean").read_text()

    def numbers(line):
        return [int(s, 16) for s in re.findall(r"0x[\da-f]+", line)]

    fields = {(b == "true", int(i)): numbers(row)
              for b, i, row in re.findall(r"\| (true|false), (\d+) =>\s*\[([^\]]+)\]", inv)}
    rows = [(int(w), numbers(row)) for w, row in re.findall(r"⟨(\d+),\[([^\]]+)\]⟩", data)]
    routes = []
    sizes = []
    for b in (0, 1):
        f = _invariant(b)
        if f != [fields[b, i] for i in range(11)]:
            raise AssertionError(("field mismatch", b))
        route = _path(b, f)
        routes.append(route)
        sizes.append((sum(map(len, f)), sum(len(z) for _, z in route)))
    low, high = routes
    if rows != [low[0], high[0]] + low[1:] + high[1:]:
        raise AssertionError("route mismatch")
    return tuple(sizes)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--rounds", type=int, default=20)
    p.add_argument("--east", default="")
    p.add_argument("--right", default="0")
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.rounds < 7:
        p.error("at least seven rounds expose the switch")
    if args.check:
        print("invariant and approach sizes, low then high", certify())
    ticks = 11*args.rounds
    for b in (0, 1):
        col = replay(switch(b, args.east, args.right), ticks).column
        if col != ideal(b, ticks):
            raise AssertionError("wrong column")
        print("input", b, "site 2", col)
        print("01000", occurrences(col, "01000"))
        print("0101 ", occurrences(col, "0101"))


if __name__ == "__main__":
    main()
