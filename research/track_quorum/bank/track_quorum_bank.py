"""One measured site for the Queue diagonal receiver.

The eastern half-line is updated by the receiver, using the fixed header
and site 0. The finite toy replays here have the same pulse, meter and
clock arithmetic as TrackQuorumBankWitness.lean. Direct implements the
header comparator in TrackQuorumBankMaster.lean. The universal tables
are too large to run directly. The boot coefficient is the body of the
first production, which is 39268272548 on the eight-rule compiler.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, encode, header
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program
from research.track_lyric.station.track_lyric_station import calibrate, read
from research.track_lyric.west.track_lyric_west import width


def flux(u):
    return u ^ ((u >> 1) | (u >> 2))


def initial(program):
    return flux(int((header(program) + "1")[::-1], 2))


def update(bit, east):
    return flux(bit | (east << 1))


def sweep(bit, neighbor, a, b, cap):
    """Parallel prefix XOR of the lower diagonal, clipped to d <= cap."""
    x = bit | ((a | b) << 1)
    step = 1
    while step <= cap:
        x ^= x << step
        step *= 2
    mask = (1 << (cap + 1)) - 1
    return x & mask, (neighbor | (a << 1)) & mask


def top(a, b):
    return max(0, (a | b).bit_length() - 1)


def parse(h):
    """First odd digit of h - 1, with an overflow bit for double occupancy."""
    r = max(0, h - 1)
    odd = r & ((1 << (3 * width(h))) // 7)
    k = max(0, (max(0, odd - 1) ^ odd).bit_length() - 1) // 3
    digit = (r >> (3 * k)) & 15
    return k, None if digit == 1 else int(digit in (7, 13))


@dataclass(frozen=True)
class Event:
    address: int
    rank: int
    head: int | None
    marker: bool
    delay: int | None

    @property
    def accepted(self):
        return self.head is None and self.marker


class Meter:
    """Live one-site receiver with a startup survey."""

    def __init__(self, program):
        if not program.rules[0]:
            raise ValueError("first production must be nonempty")
        self.period = Board(0, header(program)).P
        self.book = tuple(map(body, program.rules))
        self.east = initial(program)
        self.a = self.b = 0
        self.date = self.j = 0
        self.boot = None
        self.wait = 0

    def push(self, bit):
        """The only input is one raw observation at site zero."""
        if bit not in (0, 1) or self.wait is None:
            raise ValueError("need a bit and an active device")
        previous = top(self.a, self.b)
        cap = self.date if self.date is not None else previous + 1
        self.a, self.b = sweep(bit, self.east & 1, self.a, self.b, cap)
        full = bit | (self.east << 1)
        self.east = flux(full)
        if self.date is not None:
            if self.boot is None:
                self._survey(bit, full)
            if self.date != self.boot:
                self.date += 1
                return None
            self.date = self.boot = None
        if self.wait:
            self.wait -= 1
            if self.wait:
                return None
        h = max(0, 2 * top(self.a, self.b) - 2) // self.period
        k, head = parse(h)
        marker = bool(self.a & (1 << previous))
        self.wait = None
        if head is not None:
            pop = (1 if head else 3) << (3 * k)
            write = (self.book[k % len(self.book)] << (3 * width(h))) if head else 0
            self.wait = self.period * (pop + write)
        return Event(k, h, head, marker, self.wait)


class Receiver(Meter):
    """Finite calibration budget for a prefix of an unknown-length word.

    Use a nonempty first production and an input beginning with 1. The
    number of survey rounds is a resource cap, never a supplied length.
    """

    def __init__(self, program, rounds=3):
        super().__init__(program)
        self.q = 0
        self.first = None
        self.cal = calibrate(program, rounds)

    def _survey(self, bit, full):
        taps = self.cal.taps[self.j]
        if self.date == taps[0].date:
            self.first = bit
        if self.date != taps[1].date:
            return
        low, last = read(taps, self.j, self.q, (self.first, bit))
        if self.j == 0 and low:
            raise ValueError("first symbol must be 1")
        if last:
            self.boot = self.period * (1 + (self.book[0] << (3 * self.j)))
            if self.boot <= self.date:
                raise ValueError("startup window too short")
            self.cal = self.first = self.q = self.j = None
            return
        self.q += (1 + 2 * low) << (3 * self.j)
        self.j += 1
        if self.j == len(self.cal.taps):
            raise ValueError("increase survey budget")


class Direct(Meter):
    """Startup with one auxiliary fixed header and no calibration.

    As in the theorem, the first bit of the word must be 1. To leave
    time for the header check, use a first production of length >= 2.
    No input length, symbols, candidate words or source steps are used.
    """

    def __init__(self, program):
        super().__init__(program)
        if len(program.rules[0]) < 2:
            raise ValueError("need a first production of length at least two")
        self.master = int(("1" + header(program) + "1")[::-1], 2)
        self.trial = 8 * self.period
        self.pending = None

    def _survey(self, bit, full):
        if self.date == self.trial:
            n = max(0, top(self.a, self.b) - self.date // 2 - 1) // self.period
            if n <= 8 ** self.j:
                delta = self.period * n + 1
                self.pending = (self.date + delta, delta, full)
            else:
                self.j += 1
                self.trial *= 8
        if self.pending is not None and self.date == self.pending[0]:
            _, delta, frozen = self.pending
            ok = (self.master >> (self.date + delta)) == frozen
            self.pending = None
            if ok:
                self.boot = self.period * (1 + (self.book[0] << (3 * self.j)))
                self.master = self.trial = self.j = None
                return
            self.j += 1
            self.trial *= 8
        self.master = (self.master << 2) ^ ((self.master << 1) | self.master)


def orbit(row, steps):
    """Independent physical rows, yielding the entire half-line from site 0."""
    if row.start > 0 or row.left != "0" or row.right != "0":
        raise ValueError("need a finite row beginning at or west of zero")
    x = int(row.data[::-1], 2)
    for t in range(steps):
        yield x >> (t - row.start)
        x = (x << 2) ^ ((x << 1) | x)


def replay(program, word, steps, rounds=3, flip=None, direct=False):
    """The input is used by the orbit, never by the receiver."""
    sensor = Direct(program) if direct else Receiver(program, rounds)
    result = []
    row = encode(program, word, "python")
    for t, east in enumerate(orbit(row, steps)):
        event = sensor.push((east & 1) ^ (t == flip))
        if event is not None:
            result.append((t, event))
            if event.head is None:
                break
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true",
                        help="run the longer no-calibration demonstration")
    args = parser.parse_args()
    for production, steps in ([("00", 260000)] if args.direct else [("0", 4000), ("1", 4000)]):
        print("rule", production, "word 1")
        for date, event in replay(Program((production,)), "1", steps, direct=args.direct):
            print(date, event)
