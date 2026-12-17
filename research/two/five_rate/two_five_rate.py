"""Two unbounded transfers selected by a live Rule 30 Y-zero test."""
from __future__ import annotations

import argparse
from typing import NamedTuple

from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import compact
from research.two_feedback.five.two_feedback_five import PACKETS, SEAL, SLOTS, DETECTOR
from research.two.five_maps.two_five_maps import codes


KEYS = {"A": (0, 0), "D": (6, 1), "C": (5, 0),
        "E": (2, 1), "M": (1, 3), "N": (3, 1)}
# Bits 6,7,8 of the first 19-bit command, least significant first.
SYMBOL = {5: "A", 3: "D", 1: "C", 7: "E", 2: "M", 0: "N"}


def tape(x: int, y: int) -> str:
    if x < 0 or y < 0:
        raise ValueError("counters must be natural")
    r = max(0, y-1)
    return "A"*x + "D" + "C"*(x+r) + "E"*x + "D" + "M"*(x+r) + "N"*x + "A"


def seed(x: int, y: int) -> Row:
    """Use only repeated unary input blocks. No source trace is supplied."""
    body = tuple(q for c in tape(x, y) for q in codes(KEYS[c]))
    program = SLOTS[int(y != 0)] + body + SEAL + (280326,)*41
    n = len(program)
    d = 8*((7*n+47)//48)
    while True:
        data = compact(program, d, 1)
        if data is not None:
            return Row(data+f"{PACKETS[2]:08b}"[::-1], -66*(n+d), "10")
        if d >= 2048*n:
            raise AssertionError("guard failed")
        d = min(2048*n, 2*d)


class State(NamedTuple):
    pc: str
    x: int
    y: int


class Header(NamedTuple):
    tick: int
    site: int
    word: str
    mode: int
    tag: int
    zero: int


class Launch(NamedTuple):
    tick: int
    site: int
    state: State
    zero: int


class Trace(NamedTuple):
    first: int
    headers: tuple[Header, ...]
    launches: tuple[Launch, ...]
    hits: tuple[int, ...]
    date: int


# Ordinary unit instructions, with nonzero exit before zero exit.
PROGRAM = {
    "start": ("decY", "fast", "slow"),
    "slow": ("decX", "pay1", "even"),
    "fast": ("decX", "pay2", "even"),
    "pay1": ("incY", "slow"),
    "pay2": ("incY", "extra"),
    "extra": ("incY", "fast"),
    "even": ("decY", "addOdd", "stop"),
    "odd": ("decY", "addEven", "sink"),
    "addOdd": ("incX", "odd"),
    "addEven": ("incX", "even"),
    "sink": ("decY", "sink", "sink"),
    "stop": ("halt",),
}


def step(s: State) -> State:
    pc, x, y = s
    cmd, *args = PROGRAM[pc]
    if cmd == "halt":
        return s
    if cmd == "incX":
        return State(args[0], x+1, y)
    if cmd == "incY":
        return State(args[0], x, y+1)
    if cmd == "decX":
        return State(args[x == 0], max(0, x-1), y)
    return State(args[y == 0], x, max(0, y-1))


def decode(headers: tuple[Header, ...]) -> State:
    """Read from the current cursor. Only header triples and two taps needed."""
    tag = headers[0].tag
    mode = headers[0].mode
    s = "".join(h.word for h in headers)
    outgoing = s[0] == "A" or (s[0] == "D" and s[1] in "CED")
    n = 0
    if outgoing:
        n = len(s)-len(s.lstrip("A"))
        if s[n] != "D":
            raise ValueError("missing turn")
        s = s[n+1:]
    m = len(s)-len(s.lstrip("C"))
    s = s[m:]
    e = len(s)-len(s.lstrip("E"))
    s = s[e:]
    if s[0] != "D" or s[-1] != "A":
        raise ValueError("missing stock")
    s = s[1:-1]
    base = len(s)-len(s.lstrip("M"))
    extra = len(s)-base
    if s != "M"*base + "N"*extra:
        raise ValueError("malformed stock")
    if outgoing:
        if (m, e) != (base, extra):
            raise ValueError("inconsistent transfer tape")
        return State(("slow", "fast")[tag], n, base+tag*extra-(1+tag)*n)
    y = m+mode*e
    return State(("even", "odd")[mode ^ tag], base+mode*extra-y, y)


def replay(row: Row, edit: bool = False) -> Trace:
    """Follow one physical light cone up to the permanent pinning bound.

    Flip the single computed Y-zero cell at tick 9 if edit is true.
    Neither the observer nor the edit controls any later evolution.
    """
    turns, rem = divmod(len(row.data)-8, 72)
    if rem or row.start != -66*turns or row.left != "10" or row.right != "0":
        raise ValueError("invalid layout")
    horizon = 13*turns+27
    lo, hi = -64-horizon, 72+horizon
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    hits, headers = [], []
    ends = 0
    scan = True
    for t in range(horizon+1):
        if t == 9:
            j = 6*turns-1-lo-t
            first = (z >> j) & 1
            if edit:
                z ^= 1 << j
        if scan and t >= 39:
            n, dt = divmod(t-39, 52)
            center = 6*turns-18-24*n
            j = center-lo-t
            if dt == 0:
                word = SYMBOL[(z >> (j-13)) & 7]
                mode, tag = (z >> (j+2)) & 1, (z >> (j+7)) & 1
            if dt == 5:
                headers.append(Header(t-5, center-1, word, mode, tag, (z >> (j-1)) & 1))
                if word == "D":
                    ends += 1
                if word == "A" and ends == 2:
                    scan = False
        if (z >> (-64-lo-t)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    if scan:
        raise AssertionError("unterminated record")
    headers = tuple(headers)
    visits = []
    for n, h in enumerate(headers):
        s = decode(headers[n:])
        visits.append(Launch(h.tick, h.site, s, h.zero))
        if s.pc in ("odd", "even") and h.zero:
            break
    return Trace(first, headers, tuple(visits), tuple(hits), 13*turns+4)


def verify(trace: Trace, x: int, y: int, edit: bool = False) -> None:
    """Check actual launches against the separate two-counter program."""
    assert trace.first == (y == 0)
    s = step(State("start", x, y))
    if edit:
        s = State("slow" if s.pc == "fast" else "fast", s.x, s.y)
    for a in trace.launches:
        assert a.state == s
        assert a.zero == ((s.x if s.pc in ("slow", "fast") else s.y) == 0)
        s = step(s)
        while s.pc in ("pay1", "pay2", "extra", "addOdd", "addEven"):
            s = step(s)
    assert s.pc in ("stop", "sink")
    assert trace.hits == ((trace.date,) if s.pc == "stop" else ())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", action="store_true")
    args = parser.parse_args()
    seen = replay(seed(args.x, args.y), args.edit)
    verify(seen, args.x, args.y, args.edit)
    print("Tick 9, Y zero", seen.first)
    for item in seen.launches:
        print(item)
    print("Detector hits", seen.hits)
