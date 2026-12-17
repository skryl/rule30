"""Diagnostic flip at the first measured clock loss, after emission.

The six-sample recognizer sees raw ordinary Rule 30 traces. The compact
Quiet fixture from track_chime_short is independent of the Lean schedule
for the universal source. All ordinary observations are made before any
diagnostic edit and no tap is computed.
"""
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.track_chime.short.track_chime_short import WINDOW, board, loss, replay


@dataclass(frozen=True)
class Reading:
    start: int
    partner: int
    primary: int
    secondary: int
    edited: int
    backend: str


def verify(x, command, missed_first=0, missed_second=0, backend="auto"):
    if missed_first < 0 or missed_second < 0:
        raise ValueError("the numbers of missed probes must be nonnegative")
    ordinary, _ = replay(x, command+1, backend)
    row, _ = board(x)
    base = ordinary[-1]
    q = 128 << (command+1)
    first = base.start+140*q*missed_first
    second = base.partner+140*q*(missed_first+missed_second)
    windows = [(t+u, t-1, 1) for t in (first, second) for u in range(WINDOW)]
    name, raw = sample(row, windows, backend)
    a, b = loss(raw[:WINDOW]), loss(raw[WINDOW:])
    if max(a, b) >= WINDOW or (a < b) != base.high:
        raise AssertionError("failed to recover the physical head")
    # Alter just the first clock endpoint, whose coordinate is known
    # after reading the first trace. Leave the second probe untouched.
    _, changed = sample(row, windows[WINDOW:], backend, flip=(first+a, first-1))
    c = loss(changed)
    if c != min(a, b) or (c < b) != base.high:
        raise AssertionError("unexpected causal response")
    if raw[WINDOW:WINDOW+a] != changed[:a] or raw[WINDOW+a] == changed[a]:
        raise AssertionError("wrong first changed sample")
    return Reading(first, second, a, b, c, name)


if __name__ == "__main__":
    for fixture in range(2):
        print(f"X{fixture}, command 0 after omissions", verify(fixture, 0, 3, 7))
        print(f"X{fixture}, generated command 10", verify(fixture, 10))
