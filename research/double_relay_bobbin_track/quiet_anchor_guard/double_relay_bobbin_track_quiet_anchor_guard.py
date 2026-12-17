"""Seven causal copies of the X marker, sampled from west to east.

The lock fixture uses one initial X digit and an empty write table.
Each edited cell is changed in the evolving row before its own sample.
No later sample is replaced or restored.
"""
from functools import lru_cache
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, number
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.track.beacon.track_beacon import distance, walk


class Cell(NamedTuple):
    k: int
    tick: int
    site: int
    before: bool
    high: bool


@lru_cache(maxsize=128)
def phase(k, i):
    if not 0 <= i < 7 or k < 0:
        raise ValueError("invalid visit index or ray")
    d = distance(k+8-i)

    @lru_cache(maxsize=None)
    def high(t):
        return (walk(3, t << (k+1)) >> d) & 1

    return next(t for t in range(384) if high(t) and not high(t+1) and not high(t+2))


class Orbit:
    def __init__(self, word):
        tape = encode(word)
        self.row = walk(3, age(0, tape))
        self.extent = len(tape)
        self.k = self.elapsed = self.last = 0

    def sample(self, t, k, flip=False):
        if t <= self.last:
            raise ArithmeticError("noncausal visit")
        d = distance(k+1)
        self.row = walk(self.row, t-self.last)
        self.last = t
        value = bool((self.row >> d) & 1)
        self.row ^= int(flip) << d
        return Cell(k, t, t-d, value, bool((self.row >> d) & 1))

    def group(self, slot, edits=()):
        k = self.k
        return tuple(self.sample(
            self.elapsed + ((1021 + 1024*i + 2*phase(k, i) + 8192*slot) << k),
            k+7-i, i in edits) for i in range(7))

    def command(self, slot, rules):
        i = self.k
        t = self.elapsed + ((8197 + 8192*slot) << i)
        cell = self.sample(t, i)
        app = rules[i % 8] if cell.high else ""
        self.elapsed += ((1 if cell.high else 3) << i) + (number(app) << (self.extent+1))
        self.extent += len(app)
        self.k += 1
        return cell


def locked(edits=range(6)):
    """Start with a genuine X digit, then cross the exhausted boundary."""
    station = Orbit("0")
    initial = station.group(0)
    commands = tuple(station.command(0, ("",)*8) for _ in range(8))
    first = station.group(1, edits)
    next_group = station.group(2)
    return initial, commands, first, next_group


def active(i, word="0"):
    """Single reversal on a live Track visit, through its first changed command."""
    if not 0 <= i < 7:
        raise ValueError("choose one of seven diagnostics")
    rules = track("00100").program.rules
    normal, altered = Orbit(word), Orbit(word)
    a, b = normal.group(0), altered.group(0, {i})
    x = tuple(normal.command(0, rules) for _ in range(8-i))
    y = tuple(altered.command(0, rules) for _ in range(8-i))
    if (normal.extent, normal.elapsed) == (altered.extent, altered.elapsed):
        raise AssertionError("clock did not change")
    return a, b, x, y


def main():
    first, _, failed, later = locked()
    for cells in (first, failed, later):
        print("".join(str(int(p.high)) for p in cells), cells[-1])
    for i in range(7):
        _, _, x, y = active(i)
        print(i, x[-1], y[-1])


if __name__ == "__main__":
    main()
