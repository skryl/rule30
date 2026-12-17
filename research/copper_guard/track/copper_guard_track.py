"""Replay the Track installation's raw source and its Duet light cone.

The two replays are independent. The complete combined orbit and
the all-time detector are checked in Lean, not enumerated here.
"""
from collections import deque
from dataclasses import dataclass

from research.copper_guard.duet.copper_guard_duet import outlet
from research.track.signal.track_signal import encode, table


@dataclass(frozen=True)
class Trial:
    rank: int
    chosen: str
    revival: int
    first_empty: int | None
    repeat: int | None
    reads: tuple[int, ...]


def power(w):
    m, r = divmod(len(w), 5)
    if not m or r or m & (m-1):
        raise ValueError("expected a word of length 5 times a power of two")
    return m.bit_length()-1


def replay(p, w):
    s, h = power(p), power(w)
    if p[2 << s] != "1":
        raise ValueError("program does not satisfy the recurrence condition")
    rules = table(p)
    tape = deque(encode(w))
    tick = 0
    reads = []

    def advance(target):
        nonlocal tick
        while tick < target:
            if not tape:
                raise AssertionError("early exhaustion")
            if tape.popleft() == "1":
                tape.extend(rules[tick % 8])
            tick += 1

    for i in range(h+2):
        start = tick
        advance(start+8)
        reads.append(tick)
        b = w[1 << i]
        phase = 4 if i == h+1 else 0
        if tick % 8 != phase or tape[0] == b:
            raise AssertionError("wrong second X")
        advance(start+16)
        packet = rules[phase+int(b)]
        if not "".join(tape).endswith(packet):
            raise AssertionError("missing write")
        if i <= h:
            advance(start+20*(len(w) >> i))
            if "".join(tape) != encode(w[::2 << i]):
                raise AssertionError("bad thinning round")
    tail = w[::2 << h]
    advance(reads[-1]-8+24+sum(len(rules[4+int(a)]) for a in tail))
    revival = tick
    if tick % 8 or "".join(tape) != encode(p if b == "1" else "0"):
        raise AssertionError("bad selected output")
    if b == "0":
        advance(tick+40)
        if tape:
            raise AssertionError("remaining live")
        return Trial(reads[-1], b, revival, tick, None, tuple(reads))
    for _ in range(s+2):
        advance(tick+len(tape))
        advance(tick+len(tape))
    if tick % 8 or "".join(tape) != encode(p):
        raise AssertionError("failed to return")
    return Trial(reads[-1], b, revival, None, tick, tuple(reads))


def controller(w, backend="auto"):
    """Count earlier second-X values modulo four. Preserve their
    parity at the outlet along with the final selected complement.
    """
    h = power(w)
    letters = [int(w[1 << i]) for i in range(h+2)]
    fs = [("0123", "1230")[b] for b in letters[:-1]]
    fs.append(("1313", "0202")[letters[-1]])
    mode, state, cells = outlet(fs, backend=backend)
    if state != 1-letters[-1]+2*(sum(letters[:-1]) % 2):
        raise AssertionError("wrong final registers")
    return mode, state, cells
