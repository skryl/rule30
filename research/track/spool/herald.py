"""Replay a miniature last low turn with a literal eight-rule queue.

The short words satisfy the local hypotheses of Herald.early. They
are not programs compiled via the 719-label universal interpreter.
"""
from collections import deque
from dataclasses import dataclass

from research.track.spool.switch import rules
from research.track.spool.track_spool import X


SIGNAL = "1" + "0"*10 + "1" + "0"*6 + "1"


def update(mode, phase):
    if mode == "hit":
        return mode
    if phase % 4 >= 2:
        return "armed"
    if phase < 4:
        return "clear"
    if mode == "armed":
        return "first"
    return "hit" if mode == "first" and phase == 4 else "clear"


@dataclass(frozen=True)
class Trace:
    start: int
    length: int
    head: str
    mode: str
    pair: bool


def replay(h=1, k=3, *, live=False):
    if h < 0 or k < 1:
        raise ValueError("use h >= 0 and k >= 1")
    n = (4*k+1) << h
    if n > 1_000_000:
        raise ValueError("literal example exceeds one million input letters")
    word = [0]*n
    word[0] = 1
    word[2 << h] = int(live)
    table = rules("1000")
    tape = deque("".join(X[b] for b in word))
    start = sum(20*(n >> i) for i in range(h)) + 8*(4*k+1) + 48*k + 2
    mode = "clear"
    bits = []
    for i in range(start+19):
        if i == start:
            length = len(tape)
        b = tape.popleft()
        if i >= start:
            bits.append(b)
        if b == "1":
            mode = update(mode, i % 8)
            tape.extend(table[i % 8])
    seen = "".join(bits)
    pair = start % 8 == 2 and seen[0] == seen[18] == "1"
    assert length == 10+16*k
    assert (seen == SIGNAL) == pair == (not live) == (mode == "hit")
    return Trace(start, length, seen, mode, pair)


if __name__ == "__main__":
    for live in (True, False):
        print("live" if live else "stop", replay(live=live))
