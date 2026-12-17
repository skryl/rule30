"""Locate the next raw Rail decision by a local comparison on each hold.

The receiver sees neither the current time nor the index of the hold.
The replay harness uses exact returns of clipped ordinary Rule 30 rows.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, encode, header
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import Observer, Orbit, decode
from research.double_relay_bobbin_track.retry_sparse_single.double_relay_bobbin_track_retry_sparse_single import address
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Report:
    answer: str | None


class Receiver:
    """One integer and a pending bit or vacancy, excluding fixed table data."""

    __slots__ = ("period", "payload", "value", "pending")

    def __init__(self, program, value=0, pending=None):
        if value < 0 or pending not in (None, 0, 1):
            raise ValueError("invalid memory")
        self.period = Board(0, header(program)).P
        self.payload = tuple(map(body, program.rules))
        self.value = value
        self.pending = pending

    def rank(self):
        return 3*address(self.value)[0]+(1 if self.pending is None else 2)

    def offsets(self):
        """Two relative ticks known before measuring either bit."""
        n, passed = address(self.value)
        scale = 1 << (3*n)
        extension, low = divmod(self.value, scale)
        if self.pending is None:
            turns = extension//2
            due = scale
        else:
            turns = 0 if extension % 4 else extension//4
            due = 3*scale
        rank = self.rank()
        start = self.value if passed else low+(turns << rank)
        half = self.period << rank
        a = (self.period*(start+due)) % (2*half)
        return a, a+half

    def push(self, x, y):
        """Return no report while looking, Report(None) for an empty decision."""
        if x not in (0, 1) or y not in (0, 1):
            raise ValueError("need two raw bits")
        if x == y:
            return None
        if self.pending is None:
            self.pending = x
            return None

        n, passed = address(self.value)
        scale = 1 << (3*n)
        extension, low = divmod(self.value, scale)
        head, late = self.pending, x
        self.pending = None
        answer = None
        if not passed:
            a = extension//2
            b = 0 if extension % 4 else extension//4
            answer = decode(head ^ (a & 1), late ^ (b & 1))
        initial = answer is not None
        if not initial:
            answer = decode(head, late)
        stride = {"1": 1, "0": 3, None: 7}[answer]*scale
        write = 0
        if answer == "1":
            write = self.payload[n % len(self.payload)] << extension.bit_length()
        if initial:
            self.value = low+stride+8*scale*(extension+write)
        else:
            self.value += stride+scale*write
        return Report(answer)


@dataclass(frozen=True)
class Hold:
    index: int
    rank: int
    value: int
    pending: int | None
    ticks: tuple[int, int]
    bits: tuple[int, int]
    report: Report | None


def scan(program, measure):
    """Present two bits after each hold, starting at the second one.

    Absolute times and positions are used only to obtain and log raw bits.
    The count and target rank provided to the simulation are not feedback.
    """
    path = Observer(program)
    reader = Receiver(program)
    k = 2
    while True:
        start = path.block(k)
        ticks = tuple(start+d for d in reader.offsets())
        if ticks[1] >= path.block(k+1):
            raise ValueError("inconsistent stream exceeds this block")
        rank = reader.rank()
        bits = tuple(measure(t, t-k, rank) for t in ticks)
        yield Hold(k, rank, reader.value, reader.pending, ticks, bits, reader.push(*bits))
        k += 1


def replay(program, row, commands, *, flip=None):
    """Replay through the given number of complete command reports."""
    if commands < 0:
        raise ValueError("negative command count")
    orbit = Orbit(row, Observer(program), flip)
    stream = scan(program, orbit.at)
    events = []
    while commands:
        event = next(stream)
        events.append(event)
        commands -= event.report is not None
    return events


if __name__ == "__main__":
    p = Program(("0",))
    x = encode(p, "1")
    for change in (None, (15936, 15899)):
        print("edit", change)
        for event in replay(p, x, 3, flip=change):
            if event.bits[0] != event.bits[1]:
                result = event.report
                print("hold", event.index, "rank", event.rank, "bits", event.bits,
                      "store" if result is None else result.answer or "empty")
