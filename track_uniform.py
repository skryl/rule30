"""A fixed-delay triplet clock for distinct literal Rule 30 inputs.

The unbounded Walker times are calculated by external integer arithmetic.
An interval replaces each expensive ray coordinate. Every position in
the interval gives the same delivery phase, and the intervals are ordered.
There is no implemented wire between the orbits.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from compass_queue import body
from compass_tally import Board
from rule30 import binary
from track_clock import schedule
from track_clock_repeat import latch
from track_origin import initial, prefixes
from track_signal import encode
from track_triplet import reports

BLOCK = 1 << 21
TURN = 35 * BLOCK


def pack(word):
    """A self-delimiting prefix pads len(pack)+1 to a multiple of twelve."""
    return "0" * ((10 - len(binary(word))) % 12) + "1" + word


@dataclass(frozen=True)
class Contact:
    command: int
    head: str
    tick: int
    west: int
    east: int

    def arrival(self, site, lag=0):
        """Model a constant-speed return. A lag adds complete clock turns."""
        if not self.west <= site <= self.east or lag < 0:
            raise ValueError("site outside contact interval or negative lag")
        return self.tick + TURN - 1 + TURN * (site + lag)


def visits(payload, word, commands=320):
    if not word:
        raise ValueError("expected a nonempty Latch input")
    p, packed = latch(payload), pack(word)
    width = len(packed)+1
    period = Board(0, initial(p, packed).data[1:-1]).P
    launch = period * (1 + body(encode(word)))
    for i, pulse in enumerate(schedule(p, word, commands)):
        step = period << (3*i)
        t = launch + (pulse.read << width) + 140*step + 1
        yield Contact(i, pulse.head, t, t - 4*step + 1, t - 1)


def alarms(contacts, lag=0):
    """Use the lower position bound to compute each correct clock residue."""
    seq = [c for c in contacts if c.head == "1"]
    dates = (c.arrival(c.west, lag) for c in seq)
    return [seq[i].command for i in reports(dates, offset=0)]


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--payload", default="010")
    ap.add_argument("--word", default="00000")
    ap.add_argument("--commands", type=int, default=320)
    ap.add_argument("--lag", type=int, default=0)
    ap.add_argument("--backend", default="auto")
    opts = ap.parse_args()
    p, v = latch(opts.payload), pack(opts.word)
    events = list(visits(opts.payload, opts.word, opts.commands))
    mode, rows = prefixes(p, v, (0, 32, 1024), opts.backend)
    print(mode, "physical widths", [len(x) for x in rows])
    print("Padding and delimiter", len(v)-len(opts.word), "cells")
    print("First selected date has", events[0].tick.bit_length(), "bits")
    print("Reports under the proposed return delay", alarms(events, opts.lag))


if __name__ == "__main__":
    main()
