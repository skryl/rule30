"""Replay the Sprout moving taps, shared western strip and terminal packet or lock."""
from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
import re

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE, tick, verify_safe
from research.watch_head_canal.lane.watch_head_canal_lane import hop

T = 26227
K = 26244
SPAN = 28595
CAP = 13
EXTRA = 5
PHASE = 9
WORDS = ("000", "001", "010", "100", "101", "110")
TIMES = {"010": 3411939, "110": 3411718}
PROGRAM = Program(("", "1", "01010101", ""))
TESTS = ("mark", "cross", "birth", "skip", "write", "birth+mark", "skip+mark", "write+mark")


def upper(word):
    if len(word) != 3 or set(word)-set("01"):
        raise ValueError("expected three binary symbols")
    a, b, c = map(int, word)
    return 0x3542D112870C6E | (a << 42) | (b << 35) | (c << 30)


def walk(z, steps):
    for _ in range(steps):
        z = hop(z)
    return z


def commands(word):
    """Return all nonempty launches before release, including the physical moving tap."""
    if word not in WORDS:
        raise ValueError("supported tapes have at most one 1 in the final pair")
    z = upper(word)
    if (walk(z, 2) ^ z) >> 44 or walk(z, 1) >> 45 != 0x155:
        raise AssertionError("header disagreement")
    records = []
    for i, (_, tape) in enumerate(PROGRAM.states(word, 4)):
        if not tape:
            return tuple(records)
        t = 2*(launch(3*i, tape)-launch(0, word))
        if t > T:
            return tuple(records)
        j = (walk(z, 2 << (3*i+1)) ^ z).bit_length()-1
        level = walk(z, t) >> j & 1
        if level != int(tape[0]):
            raise AssertionError("physical head disagrees with symbol")
        records.append((t, tape, j, level))
    raise AssertionError("unexpected fifth launch")


@lru_cache(maxsize=1)
def preparation():
    file = REPO_ROOT.joinpath("Rule30")/"WatchHeadCanalSprout.lean"
    match = re.search(r"^def initial : Nat := forkNat% (0x[0-9a-f]+)$", file.read_text(), re.M)
    if not match:
        raise AssertionError("missing packed word")
    x = int(match[1], 16)
    if x >> (2*T) != upper("010"):
        raise AssertionError("reference field")
    target = sum((COLUMNS[(SPAN-1-i) % 533] >> PHASE & 1) << i for i in range(SPAN))
    return x % (1 << (2*T)), target | CAP << SPAN


def changes(word, test):
    if test is None:
        return ()
    if word not in TIMES or test not in TESTS:
        raise ValueError("invalid diagnostic or tape")
    _, write, skip, mark = commands(word)
    t, _, j, _ = mark
    other = "110" if word == "010" else "010"
    jobs = {
        "mark": (t, j), "cross": (commands(other)[-1][0], j),
        "birth": (skip[0], j), "skip": (skip[0], skip[2]), "write": (write[0], write[2]),
    }
    return tuple(jobs[name] for name in test.split("+"))


def replay(word, test=None, n=0):
    """Return pre-edit levels, station retreat, delay and first report time."""
    if word not in WORDS or n < 0:
        raise ValueError("unsupported tape or negative station")
    low, target = preparation()
    x = low | upper(word) << (2*T)
    samples = []
    date = 0
    for t, j in changes(word, test):
        x = walk(x, t-date)
        samples.append(x >> (2*T+j) & 1)
        x ^= 1 << (2*T+j)
        date = t
    x = walk(x, T-date)
    if x % (1 << (SPAN+EXTRA)) != target:
        raise AssertionError("terminal western field mismatch")
    x >>= SPAN
    k, phase = 0, PHASE
    for d in range(900):
        while True:
            if phase == 11 and x & 65535 == PACKET:
                return tuple(samples), k, d, T+d+129*(K+n-k)
            if not phase and x & 2047 in SAFE:
                return tuple(samples), k, d, None
            bit = CLOCK >> phase & 1
            if bit or not x & 1:
                break
            if k >= 2:
                raise AssertionError("no qualifying station")
            x = x << 41 | sum((COLUMNS[40-i] >> phase & 1) << i for i in range(41))
            k, phase = k+1, (phase+1) % 13
        x, phase = tick(x, bit), (phase+1) % 13
    raise AssertionError("neither packet nor lock")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", choices=WORDS)
    parser.add_argument("--extra", type=int, default=0)
    args = parser.parse_args()
    verify_safe()
    print("Launches before release", commands(args.word))
    for test in (None,)+TESTS if args.word in TIMES else (None,):
        samples, k, d, report = replay(args.word, test, args.extra)
        print(test or "ordinary", "read", samples, "B minus", 41*k,
              "at", T+d, "first 01" if report else "lock", report)
