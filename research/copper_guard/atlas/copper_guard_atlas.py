"""Independent source and Duet checks for the fixed eight-rule lookup.

The raw tag trace uses literal finite queues. The physical replay
uses the corresponding three-state program through its outlet.
They omit the immense combined queue clock and alarm scaffold.
"""
from collections import deque
from dataclasses import dataclass
from itertools import product

from research.copper_guard.duet.copper_guard_duet import outlet
from research.copper_guard.track.copper_guard_track import replay as follow
from research.general.rule30.rule30 import binary
from research.track.signal.track_signal import encode, table

P = "10110"


@dataclass(frozen=True)
class Trial:
    expanded_at: int
    rank: int
    revival: int
    first_empty: int | None
    repeat: int | None


def width(bits, x):
    n = len(binary(x))
    if len(binary(bits)) != 1 << n:
        raise ValueError("expected one table bit for each possible assignment")
    return 2*n+10


def program(bits, x):
    width(bits, x)
    ops = []
    for ys in product("01", repeat=len(x)):
        ops.extend("0123" if a == b else "2122" for a, b in zip(x, ys))
        mark = bits[int("".join(ys[::-1]) or "0", 2)]
        ops.append("1100" if mark == "1" else "0100")
    return ops


def code(bits, x, h=None):
    """None selects the actual Lean dimensions. A short test may
    reduce h to replay the source truth table on a smaller tape.
    """
    height = width(bits, x)
    m = 1 << (height if h is None else h)
    votes = ""
    for a in x[::-1]:
        votes = a+"".join(b*2 for b in votes)
    n = len(votes)
    if 10*n+8 > 2*m:
        raise ValueError("insufficient room")
    front = "".join(b*2 for b in votes)
    menu = "".join("0100" if b == "1" else "1000" for b in bits[::-1])
    rear = front.translate(str.maketrans("01", "10"))
    sheet = "0"*(2*m-10*n)+front+menu+rear+"0"*(3*m-10*n-8)
    return "".join("00"+a+"0" for a in sheet)+"0", sheet


def replay(bits, x, h=None):
    w, sheet = code(bits, x, h)
    rules = table(P)
    q = deque(encode(w))
    step = 0
    for _ in range(4):
        for _ in range(len(q)):
            if q.popleft() == "1":
                q.extend(rules[step % 8])
            step += 1
    expanded = "".join(P if a == "1" else "0" for a in sheet)
    k = 120*len(sheet)+40+32*(3*(len(bits)-1)+1)
    if step != k or step % 8 or "".join(q) != encode(expanded):
        raise AssertionError("incorrect expansion")
    run = follow(P, expanded)
    value = bits[int(x[::-1] or "0", 2)]
    if run.chosen == value:
        raise AssertionError("wrong branch")
    return Trial(step, step+run.rank, step+run.revival,
                 None if run.first_empty is None else step+run.first_empty,
                 None if run.repeat is None else step+run.repeat)


def controller(bits, x, backend="auto"):
    mode, state, out = outlet(program(bits, x), backend=backend)
    if state != int(bits[int(x[::-1] or "0", 2)]):
        raise AssertionError("incorrect physical evaluation")
    return mode, state, out
