"""Recurring five-value readout with a single-column Rule 30 detector."""

from research.coupler.dual.coupler_dual import advance
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PULSE = "020200"+"1"*10
DRIVER = 0x47FF
RING = 0x1556069DA732D529C53D1599499725CDDB377FB5067DC119FFD28DCEC51E714C5CC206A91DAF1D9B1C
REPORT = "0"*11+"1"


def recover():
    """Find the period and the shifted time slice from the ternary recurrence."""
    words = []
    w = PULSE
    while w not in words:
        words.append(w)
        w = advance(w+w[:1])
    if w != PULSE:
        raise AssertionError("ternary transient")
    n = len(words)
    return n, sum((s[6] == "0") << ((-i-2) % n) for i, s in enumerate(words))


def bit(i):
    return RING >> (i % 325) & 1


def prepare(word="", tail=None):
    """Site 0 is the output. The supplied word starts at site 1."""
    left = "".join(str(bit(-j-1)) for j in range(325))
    if tail is None:
        tail = "".join(str(bit(1+len(word)+j)) for j in range(325))
    return Row("0"+word, 0, left, tail)


def level(word):
    if len(word) != 5 or set(word)-set("01"):
        raise ValueError("expected five input bits")
    if word[0] == "1":
        return 0
    if word[1:3] == "00":
        return 1
    if word[1:3] == "01":
        return 3
    if word[1:3] == "11" and "1" in word[3:]:
        return 4
    return 2


def note(v):
    return "01"*v + "0"*(12-2*v) + "1110"


def reports(lines):
    column = "".join(line[1] for line in lines)
    return [t for t in range(11, len(lines)) if column[t-11:t+1] == REPORT]


def replay(row, rounds, backend="auto"):
    if rounds < 1:
        raise ValueError("positive number of rounds required")
    used, lines = sample(row, [(t, -1, 7) for t in range(16*rounds+1)], backend)
    levels = []
    for k in range(rounds):
        block = lines[16*k:16*(k+1)]
        levels.append(level(block[0][2:]))
        if "".join(line[0] for line in block) != f"{DRIVER:016b}"[::-1]:
            raise AssertionError(("driver", k))
        if "".join(line[1] for line in block) != note(levels[-1]):
            raise AssertionError(("port", k, levels[-1]))
    times = reports(lines)
    if lines[-1][1] != "0" or times != [16*k+12 for k, v in enumerate(levels) if v == 0]:
        raise AssertionError(("detector", times))
    return used, levels, times


def flip(row, k, backend="auto"):
    """Compare a control and an intervention at a single sampled site."""
    t = 16*k
    windows = [(s, -1, 3) for s in range(t, t+17)]
    used, ordinary = sample(row, windows, backend)
    _, edited = sample(row, windows, backend, flip=(t, 1))
    if reports(ordinary)+reports(edited) != [12]:
        raise AssertionError("exactly one arm must report")
    if ordinary[-1][1] != "0" or edited[-1][1] != "0":
        raise AssertionError("port not restored")
    return used, bool(reports(ordinary)), bool(reports(edited))
