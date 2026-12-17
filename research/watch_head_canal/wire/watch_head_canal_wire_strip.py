"""Replay the Wire packed strip and audit the raw header and moving data taps."""
from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE, tick, verify_safe
from research.watch_head_canal.lane.watch_head_canal_lane import hop

T = 14689
K = 14708
SPAN = 16013
WORDS = tuple("".join(bits) for bits in product("01", repeat=3))
TIMES = {"110": 1912038, "111": 1912025}


def upper(word):
    if word not in WORDS:
        raise ValueError("expected three bits in program, first, second order")
    p, a, b = map(int, word)
    return 0x1D8E724ED38 | (p << 37) | (a << 33) | (b << 27)


def walk(z, steps):
    for _ in range(steps):
        z = hop(z)
    return z


def commands(word):
    """Return (date, logical tape, moving offset, physical bit) at each launch."""
    z = upper(word)
    p, tape = word[0], word[1:]
    if (walk(z, 8) ^ z) >> 36 or (walk(z, 7) >> 37 & 1) != int(p):
        raise AssertionError("header disagreement")
    records = []
    for i, (_, current) in enumerate(Program((p, "", "")).states(tape, 4)):
        if not current:
            return tuple(records)
        t = 8*(launch(3*i, current)-launch(0, tape))
        j = (walk(z, 8 << (3*i+1)) ^ z).bit_length()-1
        bit = walk(z, t) >> j & 1
        if bit != int(current[0]):
            raise AssertionError("physical head disagrees with symbol")
        records.append((t, current, j, bit))
    raise AssertionError("no terminal empty tape")


@lru_cache(maxsize=1)
def preparation():
    file = REPO_ROOT.joinpath("Rule30")/"WatchHeadCanalWire.lean"
    match = re.search(r"^def initial : Nat := forkNat% (0x[0-9a-f]+)$", file.read_text(), re.M)
    if not match:
        raise AssertionError("missing packed word")
    x = int(match[1], 16)
    if x >> (2*T) != upper("110"):
        raise AssertionError("reference field")
    target = sum((COLUMNS[(SPAN-1-i) % 533] >> 7 & 1) << i for i in range(SPAN))
    return x % (1 << (2*T)), target | 1 << SPAN


def changes(word, test):
    if test is None:
        return ()
    if test == "raw":
        return ((7, 37),)
    if word not in TIMES:
        raise ValueError("this diagnostic needs an ordinary positive")
    t, _, j, _ = commands(word)[-1]
    if test == "mark":
        return ((t, j),)
    if test == "birth":
        return ((3080, j),)
    if test == "second":
        return ((3080, 27),)
    if test == "twice":
        t, _, j, _ = commands("111" if word == "110" else "110")[-1]
        return (3080, 27), (t, j)
    raise ValueError("unknown diagnostic")


def replay(word, test=None, n=0):
    """Return bits read before edits, station retreat, delay and first report."""
    if n < 0:
        raise ValueError("negative station")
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
    if x % (1 << (SPAN+1)) != target:
        raise AssertionError("terminal western field mismatch")
    x >>= SPAN
    k, phase = 0, 7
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
    print("Launches", commands(args.word))
    for test in (None, "raw", "birth", "mark", "second", "twice"):
        if test not in (None, "raw") and args.word not in TIMES:
            continue
        samples, k, d, report = replay(args.word, test, args.extra)
        print(test or "ordinary", "read", samples, "B minus", 41*k,
              "at", T+d, "first 01" if report else "lock", report)
