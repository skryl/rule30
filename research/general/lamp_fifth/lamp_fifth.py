"""Trace late low alarms to a one-tick change of site five."""

import argparse
from dataclasses import dataclass

from research.general.lamp_lag.lamp_lag import alarm, clocked, gate, observe, require
from research.general.orbits import orbits
from research.quick.activity.quick_activity import seed


def select(initial, second):
    """Rows start at −6. A low pair selects immediately, a high pair at tick 2."""
    if initial[7] == "0":
        a, b, c, d = (initial[6+j] == "1" for j in (4, 5, 6, 8))
        if a:
            return 1 if b else 4
        return 3 if d and not c else 7
    a, b, c, d = (second[6+j] == "1" for j in (2, 3, 5, 6))
    if a:
        return 5
    if b:
        return 4 if c != d else 7
    return (4 if d else 3) if c else 7


def hits(word, through, backend="auto"):
    """Every qualifying hit, found by the stationary three-site test alone."""
    if through < 0:
        raise ValueError("negative horizon")
    return [t for t, row in enumerate(observe(word, 0, through+1, backend))
            if t >= 23 and alarm(row)]


def trial(word, start, length, edits, backend="auto"):
    """Substitutions at site 5. Include each substitution on its edited row."""
    windows = ((t, -6, 20) for t in range(start, start+length))
    flips = tuple((start+d, 5) for d in edits)
    rows = orbits.sample(seed(word), windows, backend, flips=flips)[1]
    for d in edits:
        r = rows[d]
        rows[d] = r[:11]+str(1-int(r[11]))+r[12:]
    return rows


def compare(real, other):
    """Check both gate words and the instruction pattern every tick."""
    require(alarm(real[23]) and gate(other[23]) == "001", 23, "gate result")
    for t in range(23):
        require(gate(real[t]) == gate(other[t]), t, "gate mismatch")
    for t in range(25):
        require(clocked(real[t]) == clocked(other[t]), t, "start mismatch")
    for t in (8, 16):
        require(real[t][7:9] == other[t][7:9] in ("00", "11"), t, "register mismatch")
    require(real[24][7:9] == "00" and other[24][7:9] == "11", 24, "register decision")
    require(not clocked(real[25]) and clocked(other[25]) and clocked(real[33]),
            25, "next instruction")


@dataclass(frozen=True)
class Pulse:
    alarm: int
    written: int
    old: str
    new: str
    intervening: tuple
    real_start: int
    alternate_start: int


def replay(word, hit, backend="auto"):
    if hit < 23:
        raise ValueError("the comparison requires two complete preceding rounds")
    start = hit-23
    rows = observe(word, start, 34, backend)
    require(alarm(rows[23]), hit, "expected a real low transfer")
    t = select(rows[0], rows[2])
    copy = trial(word, start, 26, (t,), backend)
    require(rows[:t] == copy[:t] and copy[t][11] == rows[t-1][11], t, "stale value")
    compare(rows, copy)
    return Pulse(hit, start+t, rows[t-1][11], rows[t][11],
                 (rows[8][7:9], rows[16][7:9]), hit+10, hit+2)


def advance(x, begin=0, end=8):
    for k in range(begin, end):
        x = (2*x | int(k != 7)) ^ (x | (x >> 1))
    return x


def replacements(x, j=5, extra=False):
    """Accept only comparisons preserving all required writes and the wall."""
    y = advance(x)
    actual = y & 3
    valid = set()
    u = x
    for t in range(1, 8):
        old, u = u, advance(u, t-1, t)
        bit = 1 << (j-1)
        if not extra and not (u ^ old) & bit:
            continue
        v = advance(u ^ bit, t, 7)
        if v & 1:
            continue
        w = advance(v, 7)
        if w & 3 != actual or w & 7 not in (0, 3, 7):
            continue
        z = advance(w)
        if z & 3 != 3 or z & 31 == 19:
            continue
        if not extra or advance(z) & 31 != 19:
            valid.add(t)
    return valid


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", type=lambda x: int(x, 0), default=3)
    parser.add_argument("--through", type=int, default=160)
    args = parser.parse_args()
    for tick in hits(args.word, args.through):
        print(replay(args.word, tick))
