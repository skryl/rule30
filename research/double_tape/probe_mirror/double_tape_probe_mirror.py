#!/usr/bin/env python3
"""Clocked pin reversal with chronological calibration and physical zero events."""

from argparse import ArgumentParser
from dataclasses import dataclass, field

from research.double_tape.overview.double_tape import _natural
from research.double_tape.probe_drive.double_tape_probe_drive import _digit, _input, _step, seed
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed

TICK = 256


class _Widen(Exception):
    """The next observed first change lies outside the simulated suffix."""


@dataclass(frozen=True)
class Reading:
    start: int
    k: int
    plus: bool
    taps: tuple
    wait: int
    value: int
    extra: bool

    @property
    def period(self):
        return 8 << self.k

    @property
    def event(self):
        return self.start+self.period+self.wait


@dataclass(frozen=True)
class Transfer:
    before: Reading
    plus: bool
    old: Reading | None
    new: Reading | None
    end: int
    low: int

    @property
    def visits(self):
        return self.end-self.before.start

    @property
    def pin(self):
        return None if self.old is None else self.old.event*TICK-1


@dataclass
class Trace:
    start: int
    transfers: list = field(default_factory=list)
    reads: list = field(default_factory=list, repr=False)
    edits: list = field(default_factory=list)
    final: Reading | None = None

    def confirm(self, backend="auto"):
        """Recompute sampled windows in a single cone including the exact pin edits."""
        windows = [(t, t+self.start, 23-self.start) for t, _ in self.reads]
        row = seed("fast", True)
        used, result = sample(row, windows, backend, flips=self.edits)
        for (t, expected), raw in zip(self.reads, result):
            if packed(raw) != expected:
                raise AssertionError(f"full-cone discrepancy at tick {t}")
        return used


class _Clock:
    def __init__(self, size):
        self.x = _input("fast", True, 0) << size
        self.size = size
        self.visits = 0
        self.trace = Trace(-6-size)

    def advance(self, count):
        word = self.x
        for _ in range(TICK*count):
            word = _step(word)
        self.x = word
        self.visits += count

    def observe(self, k):
        """Calibrate from one full pass. Stop when a later sample is physically zero."""
        start = self.visits
        origin = self.x
        plus = not (origin >> (self.size+5) & 1)
        period = 8 << k
        taps = []
        history = []

        def measure():
            self.trace.reads.append((TICK*self.visits, self.x))
            history.append((self.x, _digit(_step(self.x) >> self.size, "fast")))

        def zero(t, i):
            word, low = history[t]
            return low == 0 and all(not (word >> j & 1) for j in taps[:i])

        measure()
        for t in range(1, period+1):
            self.advance(1)
            measure()
            if t == 8 << len(taps):
                j = (origin ^ self.x).bit_length()-1
                if j < 0:
                    raise _Widen
                if j >= (taps[-1] if taps else self.size):
                    raise AssertionError("wrong ordering of active rays")
                taps.append(j)
        for delay in range(period):
            if zero(period+delay, k):
                break
            if delay+1 < period:
                self.advance(1)
                measure()
        else:
            raise AssertionError("no zero in a complete turn")

        # The same observed history recovers each binary digit separately.
        def high(i):
            n = 8 << i
            at = next(t for t in range(n, 2*n) if zero(t, i))
            bit = history[at][0] >> taps[i] & 1
            return bit == (plus and not zero(0, i))

        value = history[0][1] + sum((8 << j)*high(j) for j in range(k))
        if value != ((-delay if plus else delay) % period):
            raise AssertionError("timing and measured digits disagree")
        return Reading(start, k, plus, tuple(j+self.trace.start for j in taps),
                       delay, value, high(k))

    def transact(self, k, plus):
        first = self.observe(k)
        # high(k) alone selects the extra pass. Reversal uses only the two zero waits.
        self.advance(first.period*(1+first.extra)-first.wait)
        old = new = None
        if plus or first.wait:
            if first.plus != plus:
                old = self.observe(k+1)
                t = TICK*self.visits
                self.trace.edits.append((t, t-1))
                self.x ^= 1 << (self.size+5)
                # sample() reads before the edit. The next observation starts after it.
                before = len(self.trace.reads)
                new = self.observe(k+1)
                del self.trace.reads[before]
                self.advance(old.wait)
                if old.value != first.value:
                    raise AssertionError("the widening passes changed the value")
            pre = _digit(_step(self.x) >> self.size, "fast")
            if pre != first.value % 8:
                raise AssertionError("reflection changed the low register")
            self.advance(1)
        low = _digit(_step(self.x) >> self.size, "fast")
        result = Transfer(first, plus, old, new, self.visits, low)
        if not 2*first.period <= result.visits < 13*first.period:
            raise AssertionError("outside the physical time budget")
        self.trace.transfers.append(result)


def replay(initial, commands, *, size=32):
    """Mixed + and saturating - requests. The clock samples and intervenes externally."""
    _natural(initial, size)
    if not size or set(commands)-set("+-"):
        raise ValueError("use a positive strip width and a string of + or -")
    k = max(0, initial.bit_length()-3)
    while True:
        clock = _Clock(size)
        try:
            clock.advance(initial)
            for i, c in enumerate(commands):
                clock.transact(k+i, c == "+")
            # Final read, outside the last operation, takes its own observation pass.
            clock.trace.final = clock.observe(k+len(commands))
            return clock.trace
        except _Widen:
            size *= 2


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("initial", type=int)
    p.add_argument("commands")
    p.add_argument("--confirm", action="store_true")
    args = p.parse_args()
    trace = replay(args.initial, args.commands)
    for op in trace.transfers:
        print("visit", op.before.start, "value", op.before.value, "command", "+" if op.plus else "-",
              "duration", op.visits, "pin site", op.pin)
    print("final", trace.final)
    if args.confirm:
        print("full cone", trace.confirm())


if __name__ == "__main__":
    main()
