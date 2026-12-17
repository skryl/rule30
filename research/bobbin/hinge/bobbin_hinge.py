"""Replay the late counter decision and all four cursor histories.

The decoder is measured at the end of its six or eight sweeps. The
inverse word uses its exact finite orbit. Test middle insertion on
short arbitrary words separately. The very large completed compiler
and the physical alarm are theorems, outside this direct replay.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.forward_loom_bobbin.counter.forward_loom_bobbin_counter import HIGH, LOW, frame
from research.forward_loom_bobbin.exit.forward_loom_bobbin_exit import child
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan, send
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.recover.forward_loom_bobbin_recover import code, erase, reset


CASES = ((0, 0), (1, 1), (0, 1), (1, 0))
PATHS = ("11343021", "22120143", "21121423", "134342")
GUIDE = "11440311"
# A mask names the lanes in which the corresponding digit survives
# the first six sweeps. Mask zero restores the fourth phase history.
PARTS = (
    (1, 0, "000222233143114311122111101221211110000120003200"),
    (1, 2, "0002222331431143111211211110122211122220012111100120003200"),
    (1, 3, "000222233143114311100022111101221211110120003200"),
    (2, 2, "000222233143114311121011110001333340111431110122211110001111222212121111011110003200003314340114311122200002202222002003200"),
    (5, 1, "000222233143114311100022111101222111100012011211112200002022220002201211112221111000122122221111000022200002202222002003200"),
    (6, 3, "0002222331143111222122221112431112000012111122212211112000222000032030000331141114111100431112222002003200"),
    (7, 3, "0002222331431143111211222331334311100002111133334322201211122220012222022111101220000222111101222111100120003200"),
    (0, 0, "00022223314311431110122111122220011110000121200002221111000122220211110012111122221111010002122211110000120003200"),
    (0, 0, "000222233114311122212222111214431110122211112233331101114031112222000012200001211112221222211112202222002003200"),
    (0, 0, "0002222331143111222122221112112312111122002221222211110000222002202222002003200"),
    (0, 0, "000222233143114311121011110001333340111431122220011111011110003303340111431110122211110000120003200"),
    (0, 0, "000222233143114311100122220001222111122221111001211111221221111000212211110021111000120003200"),
    (0, 0, "00022223314311431110002111101111100001222200120003200"),
    (0, 0, "000222233143114311121111011111000012222120003200"),
    (0, 0, "0033343111000121111122221111003200"),
    (0, 0, "00022223314311431110002211110122211110111111221222211110002012221111022220000330331111011431110122220003200"),
    (0, 0, "00333431110001111000013333414031111221111222211110000121111011222211100033033401143111012111122211110120003200"),
    (0, 0, "00333431110001111000013333414031111221111222200121330000331101114311122212221111002211110122220003200"),
    (0, 0, "0002222331431143111001222200012221111222200122211112211110001212211110021111000120003200"),
    (0, 0, "003334311100011110000112222111201211112222000010012221111221111000021222211110000222211211101003200"),
    (0, 0, "0033343111000111100001333341403111122221111122211112222003303311101114311122212221111002211110122220003200"),
)
RECIPES = (
    (
        (16, 1, 1, 1, 0, 1, 1),
        (15, 1, 1, 1, 1, 0, 1),
        (17, 0),
        (19, 1, 0, 1, 1, 1, 1),
        (18, 1, 1, 0, 1, 1, 1),
    ),
    (
        (13, 5, 3, 5, 5, 5, 5),
        (7, 5, 5, 5, 3, 3, 3, 5, 5, 3, 5, 5, 5, 3, 3, 5, 5),
        (8, 5, 5, 5, 3, 3, 3, 3, 5, 5, 3, 5, 5, 5, 3, 5, 5),
        (20, 3),
        (11, 5, 5, 3, 5, 5, 5),
    ),
    (
        (9, 1, 1, 1, 1, 2, 2, 6, 6, 4, 5, 5, 6),
        (14, 1, 1, 1, 1, 6, 6, 6, 6, 4, 4, 4, 5, 5, 4, 5, 5, 5, 4, 4, 6),
        (12, 1, 1, 1, 1, 6, 6, 6, 6, 4, 4, 4, 4, 5, 5, 4, 5, 5, 5, 4, 6),
        (7, 1, 1, 1, 1, 2, 2, 2, 6, 4, 5, 5, 5, 6),
        (10, 1, 1, 1, 1, 2, 6, 6, 6, 4, 5, 6),
    ),
)
FOURTH = (
    "000031331111211110000111211110011100012111100001211110111211110121111000330",
    "0000313311112111100001112111100111000121111011012111100011112111100001100121111000330",
    "000031331111211110000111211110011100012111101100012111101111211110000322203",
    "000031111331110001221122111100011100012111101100121111000330",
    "00003111133111121111000121122111100011100012111101100121111000330",
)


def digits(word):
    return tuple(map(int, word))


def last_frame(a, rounds=1, flip_low=False):
    """Start at a1. The phase after the last ordinary sweep is one."""
    if a not in (0, 1) or not isinstance(rounds, int) or rounds < 1:
        raise ValueError("expected one bit and a positive number of rounds")
    w = frame(f"{a}1")
    for m in range(4*rounds):
        i = m % 4
        if m:
            pair = w[HIGH[i]]+w[LOW[i]]
            if int(pair, 2) != (2*a+m) % 4:
                raise AssertionError("wrong generated operand")
        if flip_low and m == 4*rounds-1:
            if w[LOW[i]] != "1":
                raise AssertionError("expected a high low-order bit")
            w = w[:LOW[i]]+"0"+w[LOW[i]+1:]
        w = child(PHASES[i], w)
    if int(w[HIGH[0]]) != a ^ int(flip_low):
        raise AssertionError("wrong final head")
    return w


def patched(a, b, rounds=1):
    """Hold every bit except the later phase-three command fixed."""
    if (a, b) not in CASES:
        raise ValueError("expected a pair of bits")
    w = last_frame(a, rounds)
    return w[:HIGH[0]]+str(b)+w[HIGH[0]+1:]


def history(a, b, rounds=1):
    word = patched(a, b, rounds)
    if (HIGH[0]+1) % 5 != 3:
        raise AssertionError("wrong exit phase")
    w = scan(1, word).ones
    phase = 4
    path = []
    expected = digits(PATHS[CASES.index((a, b))])
    for _ in expected:
        phase, w = send(phase, w)
        path.append(phase)
    if tuple(path) != expected:
        raise AssertionError("wrong decoder history")
    return tuple(path), w


@cache
def packet(j, d):
    return digits("".join(PARTS[k][2] for k in RECIPES[j][d]))


@cache
def neutral():
    """Verify the intermediate masks and the complete neutral packets."""
    p = tuple(map(digits, PATHS))
    for i, path in enumerate(p):
        if i < 3:
            for mask, d, word in PARTS:
                result = (d,) if mask >> i & 1 else ()
                if drive(path[:6], digits(word)) != (path[:6], result):
                    raise AssertionError("incorrect six-sweep mask")
        for j in range(3):
            for d in range(5):
                state, output = drive(path, packet(j, d))
                if state != path or i < 3 and output != ((d,) if i == j else ()):
                    raise AssertionError("wrong phase or packet output")
        lead = drive(path, digits(GUIDE))[0]
        for d, word in enumerate(FOURTH):
            if drive(lead, digits(word)) != (lead, (d,) if i == 3 else ()):
                raise AssertionError("wrong fourth-bank output")
    return True


@cache
def loop(path):
    """Compute the exact length emitted by the guide and its inverse."""
    guide = digits(GUIDE)
    p = path
    size = 0
    count = 5**8
    for period in range(1, count+1):
        p, w = drive(p, guide)
        size += len(w)
        if p == path:
            if count % period:
                raise AssertionError("incorrect action order")
            return period, size*(count//period)
    raise AssertionError("the eight-digit path failed to return")


class Read(NamedTuple):
    initial: int
    head: int
    cursors: str
    before: int
    payload: str
    after: int
    guide_period: int


def replay(rounds=1, words=("01234", "201", "334", "2410")):
    """Track four independently chosen test payloads on one suffix."""
    if len(words) != 4 or any(set(w)-set("01234") for w in words):
        raise ValueError("expected four strings of FIFO digits")
    neutral()
    abc = tuple(r for j, word in enumerate(words[:3]) for c in word for r in packet(j, int(c)))
    fourth = digits("".join(FOURTH[int(c)] for c in words[3]))
    for i, (a, b) in enumerate(CASES):
        path, rest = history(a, b, rounds)
        lead, first = drive(path, digits(GUIDE))
        period, whole = loop(path)
        written, v = drive(lead, fourth)
        state, u = drive(path, abc)
        if written != lead or state != path:
            raise AssertionError("decoder altered its incoming history")
        before, after = len(rest), 0
        if i < 3:
            if v:
                raise AssertionError("stray fourth-bank digit")
            before += whole
            payload = u
        else:
            before += len(first)
            after = whole-len(first)+len(u)
            payload = v
        if payload != digits(words[i]):
            raise AssertionError("incorrect payload")
        yield Read(a, b, "".join(map(str, path)), before, words[i], after, period)


def insert(p, left, right, target):
    """Construct and check the middle word for a small concrete instance."""
    outgoing = erase(0, right)
    following, remnant = drive(outgoing, right)
    if remnant:
        raise AssertionError("the suffix did not vanish")
    entering = (p,)+following
    cursors, enlarged = drive(entering[:-1], left)
    cleanup, tail = reset(entering[-1], enlarged, target)
    middle = code(cursors, outgoing, tail)
    steps = len(outgoing)+cleanup
    actual = State(p, left+middle+right)
    for _ in range(steps):
        actual = send(*actual)
    if actual != target:
        raise AssertionError("failed to reset between two words")
    return middle, steps


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--words", nargs=4, default=("01234", "201", "334", "2410"))
    args = parser.parse_args()
    for observation in replay(args.rounds, args.words):
        print(observation)
    middle, steps = insert(0, (2, 3), (1, 0), State(2, (0, 4, 1)))
    print("Independent reset test", len(middle), "digits and", steps, "sweeps")
