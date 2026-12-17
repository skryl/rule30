"""Factored replay of a loss-tolerant eight-phase sender and fixed Strike word.

The very long dates and moving reads are symbolic. --raw checks all fourteen
actual local Strike contacts. The East pickup times are an interface only.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import total_ordering

from research.compass_queue.overview.compass_queue import body
from research.track.aria.track_aria import MARK, UNIT, S, RATIO, contacts
from research.track.clock.track_clock import schedule
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode


def index(r):
    return r**3+8*r


@total_ordering
@dataclass(frozen=True)
class Date:
    """Time (sixteenths/16)·T(rank) + blocks·B. Keep powers of two factored."""
    rank: int
    sixteenths: int
    blocks: int

    def __lt__(self, other):
        # Legal pulses lie in the rank interval between its previous finish
        # and its next finish. |blocks| <= 6 and T >= 7*2^40*B.
        return (self.rank, self.sixteenths, self.blocks) < (
            other.rank, other.sixteenths, other.blocks)

    def slot(self):
        """Residue of the return-block number modulo seven."""
        return self.blocks % 7

    def tick(self, add=0, limit=100000):
        """Expand only the small test cases."""
        exponent = 6*index(self.rank)
        if exponent + self.sixteenths.bit_length() > limit:
            raise ValueError("keep large dates factored")
        return ((self.sixteenths*(S//16)) << exponent)+self.blocks*UNIT+add


def background(r):
    """Independent of table, initial tape, command index and input status."""
    return Date(r, 4*16, 3), Date(r, RATIO*16, 6), Date(r+1, 16, -3)


def spare(count, f):
    return {i+40*f(i) for i in range(count) if i+40*f(i) < count}


def intervals(program, tape, count, delay):
    """Use the exact ray recurrence for each head measurement."""
    age, extent = body(tape)+1, 3*len(tape)
    offset = len(tape)+max(map(len, program.rules))
    for r in range(offset):
        yield None, background(r)
    for k in range(count):
        r = offset+k
        scale = 1 << (3*k)
        relative, rem = divmod(age, scale)
        assert not rem and relative >= 5 and relative % 2 == 1
        assert relative.bit_length() <= 3*(r*r+r)+1
        turns = (relative-3)//2
        head = int(turns % 2 == 0)
        pulses = background(r)
        d = delay(k)
        if d is not None:
            if not isinstance(d, int) or not 0 <= d <= 16:
                raise ValueError("delay is None or 0..16 sixteenths of the local span")
            pulses += (Date(r, 16*relative+d, 5),)
        yield head, pulses
        addition = program.rules[k % len(program.rules)] if head else ""
        age += (1 if head else 3)*scale+(body(addition) << extent)
        extent += 3*len(addition)


def check(payload, word, count, active, delay=lambda _: 0):
    if not word or count < 0:
        raise ValueError("expected nonempty word and nonnegative command count")
    program = latch(payload)
    ref = schedule(program, word, count)
    marks, previous, kept, k = [], None, 0, -1
    for head, pulses in intervals(program, encode(word), count, delay):
        if head is not None:
            k += 1
            assert str(head) == next(ref).head
            kept += int(len(pulses) == 4)
        for date in sorted(pulses):
            assert not previous or previous < date
            gap = (date.slot()-(previous.slot() if previous else 0)) % 7
            if active[gap]:
                marks.append((k, date))
            previous = date
    return kept, marks


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--raw", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--count", type=int, default=500)
    args = parser.parse_args()
    channels = contacts(args.raw, args.backend)
    print("Strike contacts", "raw" if args.raw else "symbolic", channels)
    survivors = spare(args.count, lambda i: i)
    for name, rule in [("all", lambda _: 0), ("every 41st", lambda i: 16 if i in survivors else None),
                       ("none", lambda _: None)]:
        for w in ("00000", "00100"):
            retained, hits = check("010", w, args.count, channels, rule)
            print(name, w, retained, "retained,", len(hits), "matches, first indices",
                  [k for k, _ in hits[:8]])
