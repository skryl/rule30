#!/usr/bin/env python3
"""One direction pin, a signed three-bit register and two infinite counter orbits."""

from argparse import ArgumentParser
from dataclasses import dataclass, field
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import _bits
from research.double_tape.overview.double_tape import _natural
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row

# Pre-pin eastern material, payloads indexed by value and physical period.
MODES = {
    "fast": (4760702, (15, 6, 11, 3, 14, 7, 10, 2), 256),
    "steady": (1869054, (13, 4, 9, 0, 12, 5, 8, 1), 1024),
    "alternate": (1956830, (13, 4, 10, 0, 12, 5, 11, 1), 1024),
}


def _step(word):
    return word ^ (word >> 1 | word >> 2)


def _input(mode, plus, value):
    _natural(value)
    if mode not in MODES or plus not in (False, True) or value >= 8:
        raise ValueError("expected a mode, a direction and a three-bit digit")
    header, digits, _ = MODES[mode]
    return header << 6 | (0 if plus else 32) | 16 | digits[value]


def seed(mode, plus, value=0):
    return Row(_bits(_input(mode, plus, value), 29), -6)


def _pair(word):
    return (word >> 3 & 1) + 2*(word >> 2 & 1)


def _digit(word, mode):
    pair = _pair(word)
    mask = (pair == 1) if mode == "fast" else (pair in (1, 2))
    return pair + 4*((word & 1) ^ mask)


@dataclass(frozen=True)
class Transfer:
    tick: int
    plus: bool
    value: int
    low: int
    result: int


def replay(mode, plus, value, count, *, commands=None, backend="auto"):
    """Read an exact full cone. Commands, if provided, intervene solely at t-1 on tick t."""
    _natural(count)
    row = seed(mode, plus, value)
    period = MODES[mode][2]
    if commands is not None and (len(commands) != count or set(commands)-{0, 1}):
        raise ValueError("one direction bit per visit")
    edits, windows, inputs = [], [], []
    current = plus
    for i in range(count):
        t = period*i
        b = current if commands is None else commands[i]
        if b != current:
            edits.append((t, t-1))
        inputs.append(bool(b))
        current = bool(b) ^ (mode == "alternate")
        windows.extend(((t+1, t-5, 6), (t+3, t-3, 6)))
    last = period*count
    windows.append((last+1, last-5, 6))
    words = [packed(s) for s in sample(row, windows, backend, flips=edits)[1]]
    out = []
    for i, b in enumerate(inputs):
        u, v, w = words[2*i:2*i+3]
        result = (value + (1 if b else -1)) % 8
        if (u >> 4 != 3*b or _digit(u, mode) != value
                or _pair(v) != result % 4 or _digit(w, mode) != result):
            raise AssertionError("invalid signed transfer")
        out.append(Transfer(i*period, b, value, _pair(v), result))
        value = result
    return tuple(out)


@dataclass(frozen=True)
class Counter:
    mode: str
    plus: bool
    width: int
    start: int
    taps: tuple
    states: tuple = field(repr=False)

    def _phase(self, word):
        pin = word >> (-1-self.start) & 1
        if pin == self.plus:
            raise ValueError("wrong direction for this calibration")
        low = _digit(_step(word) >> (-6-self.start), self.mode)
        return (low if self.plus else -low) % 8

    def read(self, word):
        """Use the direction and payload now present and one ray per additional bit."""
        phase = self._phase(word)
        for i, j in enumerate(self.taps[:-1]):
            if (word ^ self.states[phase]) >> (j-self.start) & 1:
                phase += 8 << i
        return (phase if self.plus else -phase) % (1 << self.width)

    def screen(self, word):
        """Read the low digit and the local spacetime window at the next tap."""
        if self._phase(word):
            return False
        j = self.taps[-1]
        q, odd = divmod(-7-j, 2)
        bit = 1 << (j-self.start)
        for _ in range(q):
            new = _step(word)
            if (word ^ new) & bit:
                return False
            word = new
        return not (odd and word & (bit << 1))

    def word(self, row):
        """Extract the current suffix from a finite physical preload."""
        return packed(sample(row, [(0, self.start, 23-self.start)], "python")[1][0])


@lru_cache(maxsize=8)
def calibrate(mode, plus, width):
    """Discover rightmost changes under doubling on a pure signed orbit."""
    _natural(width)
    if width < 3 or mode == "alternate":
        raise ValueError("choose at least three bits and a persistent mode")
    u = _input(mode, plus, 0)
    period = MODES[mode][2]
    size = 2*width+10
    while True:
        x = u << size
        states = [x]
        for _ in range(1 << width):
            for _ in range(period):
                x = _step(x)
            states.append(x)
        shifts = [(states[8 << i] ^ states[0]).bit_length()-1 for i in range(width-2)]
        if min(shifts) >= 0:
            break
        size *= 2
    start = -6-size
    taps = tuple(start+j for j in shifts)
    if any(i <= j for i, j in zip((-6,)+taps, taps)):
        raise AssertionError("the physical taps must descend")
    return Counter(mode, bool(plus), width, start, taps, tuple(states))


def load(mode, plus, width, value, backend="auto"):
    """Install a finite advancing or descending orbit at the requested residue."""
    _natural(width, value)
    if mode == "alternate" or width < 3 or value >= 1 << width:
        raise ValueError("choose an in-range value and a persistent mode")
    row = seed(mode, plus)
    n = value if plus else (1 << width)-value
    t = n*MODES[mode][2]
    # At tick t, ray -6-2t is physical site -6-t.
    data = sample(row, [(t, -6-t, 29+2*t)], backend)[1][0]
    return Row(data, -6-2*t)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=MODES)
    p.add_argument("value", type=int)
    p.add_argument("visits", type=int)
    p.add_argument("--down", action="store_true")
    p.add_argument("--width", type=int, default=6)
    args = p.parse_args()
    for visit in replay(args.mode, not args.down, args.value, args.visits):
        print(visit)
    if args.mode != "alternate":
        c = calibrate(args.mode, not args.down, args.width)
        print("rays", c.taps)
        print("zero visits from signed seed", [i for i, s in enumerate(c.states) if c.screen(s)])


if __name__ == "__main__":
    main()
