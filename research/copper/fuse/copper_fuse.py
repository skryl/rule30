"""A common physical launch for all four generated head pairs.

The calendar is computed from n and the two fixed code words.
The ordinary contact and diagnostic replays use finite terminal
cones only. The full installation is proved in CopperFuseResult.
"""
from itertools import product

from research.copper.flag.copper_flag import CELL, MARK, PROGRAM, STAMP
from research.copper.twice.copper_twice import age
from research.coupler.nand.coupler_nand import key
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row


HIGH = ((2, 5, 12, 19, 26, 33, 37, 43, 51, 54, 62), (2, 6, 14, 21))


def stem(n, b):
    first = "".join("1" if i in HIGH[b] else "0" for i in range(70))
    return first + "1000000"*n + "0000"


def record(a, b):
    return str(int(a)) + ("110" + CELL*2 if b else "00000100011110110")


def calendar(n):
    """Compute the two odd factors without selecting a or b."""
    k = 92+14*n
    e, f = [age(k, record(0, b) + CELL*n) - age(0, stem(n, b)) for b in (0, 1)]
    modulus = 1 << (k+1301)
    g = -pow(e*f, -1, modulus) % modulus
    return (128*g*f, 128*g*e), 128*(1+g*e*f)


def source(n, a, b):
    """Check the entire tag run through exhaustion or a verified return."""
    if n < 0 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected nonnegative index and two bits")
    x = stem(n, b)
    j = len(x)
    m = 18+7*n
    k = j+m
    x += ("1" + "0"*(m-1))*a
    if MARK in x or int(x[5]) != 1-b or int((x[j:]+"0")[0]) != a:
        raise AssertionError("invalid original tape or pins")
    states = list(PROGRAM.states(x, k+m+200))
    if states[j] != (4, x[j:] + record(1, b) + CELL*n):
        raise AssertionError("wrong first pass")
    if states[k] != (1, record(a, b) + CELL*n):
        raise AssertionError("wrong generated operands")
    marked = next((i for i, (_, w) in enumerate(states) if MARK in w), None)
    if a and b:
        if marked is not None or states[k+m] != (5, "0001111") or states[k+m] != states[k+m+7]:
            raise AssertionError("expected a quiet productive cycle")
        end = None
    else:
        end = k+m+(2 if b else 184 if a else 65)
        if marked != (j+3 if b else 63) or len(states) != end+1 or states[-1][1]:
            raise AssertionError("wrong first generation or exhaustion")
    if not a:
        for z in range(n):
            i = j+18+7*z+6
            tail = CELL*(n-z-1) + record(0, b) + CELL*z
            if states[i:i+2] != [(0, "1"+tail), (1, tail+CELL)]:
                raise AssertionError("missing copy")
    elapsed = 0
    for i, (phase, tape) in enumerate(states[:k]):
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        value = sum((1+int(d)) << h for h, d in enumerate(emit))
        elapsed += ((1 if high else 3) << i) + (value << (i+1+len(tape)))
    strides, ticks = calendar(n)
    if (elapsed != age(k, states[k][1])-age(0, x)
            or 128 + strides[b]*elapsed != ticks or ticks % (128 << (k+1301))):
        raise AssertionError("bad calendar")
    return x, marked, k, states[k][1], end, ticks


def replay(a, b, tail, backend="auto", *, retarget=None, force=False):
    """Optionally intervene on either input at S, or the low wire at S+2."""
    row = Row(f"{key(a, b):031b}"[::-1] + tail, 1, wall(2))
    u, v = retarget if retarget is not None else (a, b)
    if u not in (0, 1) or v not in (0, 1) or (force and (not a or not b or retarget)):
        raise ValueError("the wire edit requires a quiet copy with no input edits")
    flips = [(0, j) for j, x in ((31, a != u), (29, b != v)) if x]
    if force:
        flips.append((2, 29))
    mode, rows = sample(row, [(t, -510, 542) for t in range(388)], backend, flips=flips)
    contacts = (int(rows[0][541]), int(rows[0][539]))
    wire = int(rows[2][539])
    first = next((i for i, w in enumerate(rows) if w.startswith(STAMP)), None)
    if contacts != (a, 1-b) or wire != int(not (u and v)):
        raise AssertionError("invalid taps or NAND result")
    if first != (74 if force or wire else None):
        raise AssertionError("wrong first word")
    if first is None and int(rows[44][511:522][::-1], 2) not in LOCKS[46 % 13]:
        raise AssertionError("missing lock")
    return mode, wire, first


if __name__ == "__main__":
    for a, b in product((0, 1), repeat=2):
        x, marked, k, y, end, ticks = source(0, a, b)
        print(a, b, "first 0110", marked, "head", k, y[:2], "empty", end,
              "contact bits", ticks.bit_length(), replay(a, b, ""))
    print("raised wire", replay(1, 1, "", force=True))
