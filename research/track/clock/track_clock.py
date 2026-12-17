"""Detect halting from unlabelled command dates on the eight-phase Queue.

The source replay computes the exact schedule used by the external Walker
on a genuine Queue. It does not generate a physical stream of clock pulses.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program
from research.track.signal.track_signal import encode, table


def accepted(ticks):
    return ticks % 7 in (0, 1, 2, 4)


class Listener:
    """Pulse-only receiver. The 20 remembered bits initialize to zero."""

    def __init__(self):
        self.timer = None
        self.past = 0
        self.alarm = False

    def wait(self, ticks=1):
        if ticks < 0:
            raise ValueError("negative time")
        if self.timer is not None:
            self.timer = (self.timer + ticks) % 7

    def pulse(self):
        """Return whether this pulse completes a triple. Also latch it."""
        event = False
        if self.timer is not None:
            bit = int(accepted(self.timer))
            event = bool(bit and self.past & (1 << 9) and self.past & (1 << 19))
            self.past = ((self.past << 1) | bit) & ((1 << 20)-1)
            self.alarm |= event
        self.timer = 0
        return event


class Wheel(Listener):
    """Aligned variant. Three status bits and the eight-command phase."""

    def __init__(self):
        self.timer = None
        self.phase = 0
        self.a = self.b = self.z = self.alarm = False

    def pulse(self):
        event = False
        if self.timer is not None:
            x = accepted(self.timer)
            if self.phase == 2:
                self.z = x
            elif self.phase == 4:
                self.a, self.z = self.z, self.a and x
            elif self.phase == 6:
                event = self.b and x
                self.b, self.z = self.z, False
                self.alarm |= event
            self.phase = (self.phase+1) % 8
        self.timer = 0
        return event


def detect(dates, *, aligned=False):
    """Replay pulses. Counting starts on the first one, at any time."""
    receiver = Wheel() if aligned else Listener()
    previous = None
    for i, date in enumerate(dates):
        if date < 0 or previous is not None and date <= previous:
            raise ValueError("dates must be nonnegative and strictly increasing")
        receiver.wait(date if previous is None else date-previous)
        if receiver.pulse():
            yield i-1
        previous = date



@dataclass(frozen=True)
class Pulse:
    launch: int
    read: int
    head: str


def clock(payload, word, commands=256):
    """Evaluate the external clock through the first empty launch at most."""
    yield from schedule(Program(table(payload)), word, commands)


def schedule(program, word, commands=256):
    """Time an eight-rule program on X-encoded input, up to an empty launch."""
    if len(program.rules) != 8:
        raise ValueError("expected eight rules")
    if commands < 0:
        raise ValueError("negative command limit")
    period = Board(0, header(program)).P
    queue = deque(encode(word))
    extent, elapsed, scale = 3*len(queue), 0, 1
    widths = [body(r) for r in program.rules]
    for i in range(commands+1):
        bit = queue[0] if queue else ""
        yield Pulse(period*elapsed, period*(elapsed+3*scale), bit)
        if not bit or i == commands:
            break
        queue.popleft()
        if bit == "1":
            addition = program.rules[i % 8]
            elapsed += scale + (widths[i % 8] << extent)
            extent += 3*len(addition)
            queue.extend(addition)
        else:
            elapsed += 3*scale
        scale <<= 3


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("payload")
    ap.add_argument("word")
    ap.add_argument("--commands", type=int, default=256)
    ap.add_argument("--aligned", action="store_true", help="use the three-bit listener")
    args = ap.parse_args()
    last = None
    receiver = Wheel() if args.aligned else Listener()
    for i, pulse in enumerate(clock(args.payload, args.word, args.commands)):
        elapsed = 0 if last is None else pulse.read-last
        receiver.wait(elapsed)
        if receiver.pulse():
            print(f"pulse {i} confirms gaps {i-21}, {i-11}, {i-1}")
        last = pulse.read
    print(f"commands {i}, empty {not pulse.head}, alarm {receiver.alarm}")


if __name__ == "__main__":
    main()
