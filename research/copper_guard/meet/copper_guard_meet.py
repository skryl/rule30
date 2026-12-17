"""Two genuine generated Queue heads at site 31 on tick 444.

The only variable initial cell is -413. Its input is the second source
bit, defaulting to zero. Each replay evolves the whole input afresh.
"""

from functools import lru_cache

from research.copper.pad.copper_pad import PATTERN, predecessor
from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, WALL

PROGRAM = Program(("11", "", "01"))
INPUT = ("1", "110")
TARGET = 0x16447D810D0C7
TOUCH = 444
EMPTY = 604
PIN = 31-TOUCH
START = -41*(TOUCH+9)+1
STOP = 49-TOUCH


def source(word):
    """Compute the independent tag states and launch ticks up to command 5."""
    if word not in INPUT:
        raise ValueError("expected 1 or 110")
    initial = age(0, word)
    return tuple((4*(age(i, w)-initial), w)
                 for i, (_, w) in enumerate(PROGRAM.states(word, 5)))


def terminal():
    """The quiet target in the same moving interval as the initial patch."""
    bits = [COLUMNS[-i % 533] >> 4 & 1 for i in range(START+TOUCH, 1)]
    bits.extend(TARGET >> i & 1 for i in range(49))
    return bits


@lru_cache(maxsize=1)
def baseline():
    bits = terminal()
    for _ in range(TOUCH):
        bits = predecessor(bits)
    if not bits[PIN-START]:
        raise AssertionError("wrong standby bit")
    return "".join(map(str, bits))


def install(word):
    if word not in INPUT:
        raise ValueError("expected 1 or 110")
    b = word[1:2] or "0"
    data = baseline()
    pos = PIN-START
    return Row(data[:pos]+b+data[pos+1:], START, WALL)


def replay(word, backend="auto", *, edit=False):
    """Test every tick through the clean halt. An edit is diagnostic only."""
    row = install(word)
    ticks = [(t, 0, len(PATTERN)) for t in range(EMPTY+1)]
    taps = [(0, PIN, 19), (64, PIN+64, 19), (TOUCH, 31, 1)]
    target = (TOUCH, START+TOUCH, STOP-START+1)
    words = sorted(ticks+taps+[target])
    mode, data = sample(row, words, backend, flip=(TOUCH, 31) if edit else None)
    reads = dict(zip(words, data, strict=True))
    a, b, at = [reads[q] for q in taps]
    if a[15:] != "1101" or int(a[::-1], 2) ^ int(b[::-1], 2) != 1:
        raise AssertionError("header or rank-four tap failed")
    if source(word)[3] != (TOUCH, at+"1"):
        raise AssertionError("the generated command missed the contact")
    if word == "110" and reads[target] != "".join(map(str, terminal())):
        raise AssertionError("quiet plate failed to recover")
    hits = tuple(t for t, i, n in ticks if reads[t, i, n] == PATTERN)
    return mode, at, hits


if __name__ == "__main__":
    for w in INPUT:
        print(w, source(w))
        print("clean", replay(w))
        print("edit", replay(w, edit=True))
