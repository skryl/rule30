"""Bobbin's two independent fields. Replay the ordinary source exactly.

The station test uses a synthetic square wave, not a Rule 30 replay.
The real calibration and the all-time alarm are verified in Lean.
"""

from dataclasses import dataclass

from research.copper_guard.bobbin.copper_guard_bobbin import Q, SOURCE, X, Y
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import binary


@dataclass(frozen=True)
class Result:
    records: int
    rank: int
    begins: int
    head: str
    launch: int
    stop: int | None
    contact: int


def records(x, y, a, h):
    binary(x)
    binary(y)
    if not 0 <= a < h:
        raise ValueError("require 0 <= a < h")
    n = len(y)
    early = "".join(b*(n+1) for b in x)
    late = early.translate(str.maketrans("01", "10"))+y+"1"*(5*(n+1))
    r = 25*len(early)+2
    inner = "".join(b*5 for b in early)+"0"*(5*(r+1))
    inner += "".join("0"+b*5+"0000" for b in late)
    page = "0"*(5*a)+inner+"0"*(5*(h-a)+3)
    return r, page, early, late


def replay(x, y, a=1, h=3):
    """Check through the possible exhaustion command and every OR copy."""
    r, page, early, late = records(x, y, a, h)
    word = "".join(Y if b == "1" else X for b in page)+"0"
    n = len(page)
    u = len(y)
    maximum = len(early)+u+5*(u+1)
    c = maximum-u+y.count("1")
    third = 11*n+1+20*c
    j = 11*n+1+20*maximum+1
    end = third+5*c
    start = age(0, word)
    origin = age(0, X*n+"0")
    increment, carry = divmod(start-origin, Q**a)
    residue = increment % (2 << r)
    hazard = "1" in x
    if carry or residue > 1 << r or bool(residue) != hazard:
        raise AssertionError("input fields")

    # The bare synthetic clock is one on [0, half) and zero on
    # [half, 2*half). The upper lanes are V apart. The lower
    # multiplier 1 already flattens every lane in this example.
    half = 2 << j
    v = half >> r
    p = 1+(v >> (25*a))
    t = ((half-v)*pow(p, -1, 2*half)) % (2*half)
    if (start-origin) >= v or p % 4 != 1:
        raise AssertionError("synthetic lane spacing")
    bound = 5*n+31*j+6
    target = ((1 << (bound+2))+3) << j
    contact = target-origin+t
    phase = (p*((start+contact) % (2*half))-(1 << j)) % (2*half)
    if (phase < half) != hazard:
        raise AssertionError("synthetic contact")

    launch = None
    count = 0
    pending = None
    for i, (phase, tape) in enumerate(SOURCE.states(word, end)):
        if pending is not None and pending != tape:
            raise AssertionError("generated write")
        pending = None
        if i == third:
            if tape != X*(5*early.count("1"))+"0"*(5*late.count("1")):
                raise AssertionError("third sweep")
        if j <= i <= j+5*(u+4) and (i-j) % 5 == 0:
            if phase or tape[0] != str(int(hazard)):
                raise AssertionError("wrong generated head")
            pending = tape[1:]+(SOURCE.rules[0] if hazard else "")
            count += 1
            if i == j:
                launch = age(j, tape)-start
    if i != end or bool(tape) != hazard or count != u+5:
        raise AssertionError("wrong source duration")
    if not 0 < launch < contact or age(end, tape)-start >= contact:
        raise AssertionError("contact capacity")
    return Result(n, j, third, str(int(hazard)), launch, None if tape else end, contact)


if __name__ == "__main__":
    for w in ("00", "01", "10", "11"):
        for z in ("00", "01", "10", "11"):
            event = replay(w, z)
            print(w, z, event.begins, event.rank, event.head, event.stop)
