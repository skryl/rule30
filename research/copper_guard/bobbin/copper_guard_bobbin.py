"""Finite Bobbin source replay and a *synthetic* square-wave clock test.

The Lean proofs supply actual Rule 30 calibration, station and
all-time behavior. This script does not simulate the physical row.
"""

from dataclasses import dataclass

from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program, binary

X = "01000"
Y = "00100"
SOURCE = Program(("10000", Y, X, "0", "00110"))
Q = 1 << 25


@dataclass(frozen=True)
class Result:
    records: int
    rank: int
    renewal: int
    contact: int
    launch: int
    stop: int | None


def replay(w, h=3, a=1):
    """Replay the actual five-rule source and test arithmetic envelopes."""
    binary(w)
    if not 0 <= a < h:
        raise ValueError("require 0 <= a < h")
    m = len(w)
    front, tail = m+1+a, h-a+4*m+2
    hand = "".join(b*5 for b in "0"*front+w)
    page = hand+"0"*(5*tail+3)
    n = len(page)
    k = 10*n+1
    end = k+n
    word = "".join((X, Y)[int(b)] for b in page)+"0"
    origin = age(0, X*n+"0")
    start = age(0, word)
    increase = age(0, "".join((X, Y)[int(b)]*5 for b in w))-age(0, X*(5*m))
    if not 0 <= increase <= 1 << (25*m+2) or start != origin+Q**front*increase:
        raise AssertionError("wrong arithmetic offset")
    states = list(SOURCE.states(word, end))
    if len(states) != end+1:
        raise AssertionError("early exhaustion")
    turns = [v for _, v in states]
    cut = 5*n+1
    if turns[cut] != "".join(Y if b == "0" else X for b in page):
        raise AssertionError("first sweep")
    if turns[k] != "".join("0" if b == "0" else X for b in page):
        raise AssertionError("second sweep")
    if not turns[k].startswith("0") or len(turns[k]) != n+20*w.count("1"):
        raise AssertionError("command K")
    for j, b in enumerate(hand):
        expected = (X, Y, "0") if b == "0" else (Y, X, X)
        for i, v, u in ((5*j, *expected[:2]), (cut+5*j, *expected[1:])):
            if not turns[i].startswith(v) or turns[i+5] != turns[i][5:]+u:
                raise AssertionError("unmatched read and rewrite")

    # A synthetic trace with a single transition per half-period. This
    # easy witness tests stride factorization and modular retiming only.
    p = 1 if h == 1 else 1+Q
    half = 2 << k
    t = ((half-1)*pow(p, -1, 2*half)) % (2*half)
    stride = (1 << 15)*p
    contact = stride*(age(k, "0"*n)-origin+t)
    due = contact+72+129*(4*(contact//17)+17)
    phase = p*(start+contact//stride)-(1 << k)
    high = (phase//half) % 2 == 0
    if high != ("1" in w):
        raise AssertionError("synthetic phase")

    def date(i):
        return stride*(age(i, turns[i])-start)

    renewal = date(cut+5*len(hand))
    if renewal >= contact:
        raise AssertionError("late renewal")
    stop = None if turns[end] else date(end)
    if "1" in w:
        if stop is not None or due >= date(k):
            raise AssertionError("late arm")
    elif stop is None or not date(k) <= contact < date(k+2) < stop < due:
        raise AssertionError("drain arm")
    return Result(n, k, renewal, contact, date(k), stop)


if __name__ == "__main__":
    for word in ("", "00", "01", "10", "11"):
        r = replay(word)
        print(repr(word), r.records, r.rank, r.launch <= r.contact, r.stop is not None)
