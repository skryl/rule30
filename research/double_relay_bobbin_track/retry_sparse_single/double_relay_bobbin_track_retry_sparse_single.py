"""One persistent integer for two sparse readings at one Rule 30 site.

Only the read-only panel, table dimensions and column are fixed.
A push receives exactly two bits and updates the one integer.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header
from research.compass.tally.compass_tally import Board, calibration
from research.double_relay_bobbin_track.retry_west.double_relay_bobbin_track_retry_west import moving
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


def address(value):
    """The trailing run of odd octal digits also records the input boundary."""
    if value < 0:
        raise ValueError("negative register")
    n, passed = 0, False
    while value & 1:
        passed |= (value & 7) == 7
        value >>= 3
        n += 1
    return n, passed


@dataclass(frozen=True)
class Visit:
    register: int
    ticks: tuple[int, int]
    bits: str
    answer: str | None


class Reader:
    __slots__ = ("q", "site", "size", "value")

    def __init__(self, program, site=0):
        if site < 0:
            raise ValueError("negative column")
        self.q = Board(0, header(program))
        self.site = site
        self.size = len(program.rules)
        self.value = 0

    def dates(self):
        n, _ = address(self.value)
        return tuple(self.site+self.q.distance(3*n+i) for i in (1, 2))

    def _compare(self, n, t, bits):
        scale = 1 << (3*n)
        phase = 9*scale-t % (8*scale)
        for offset, (actual, answer) in enumerate(zip(bits, "10"), 1):
            distance = self.q.distance(3*n+offset)
            expected = calibration(self.q.header, distance, self.q.P*phase+1+distance+self.site)
            if actual != str(expected):
                return answer
        return None

    def push(self, bits):
        if len(bits) != 2 or any(b not in "01" for b in bits):
            raise ValueError("two raw bits required")
        n, passed = address(self.value)
        scale = 1 << (3*n)
        high, low = divmod(self.value, scale)
        answer = None if passed else self._compare(n, low, bits)
        initial = answer is not None
        if not initial:
            answer = self._compare(n, self.value, bits)
        step = {"1": 1, "0": 3, None: 7}[answer]*scale
        write = 0
        if answer == "1":
            width = len(self.q.data)//self.size
            start = width*(n % self.size)
            payload = 2*int(self.q.data[start:start+width][::-1], 2)
            write = payload << high.bit_length()
        if initial:
            self.value = low+step+8*scale*(high+write)
        else:
            self.value += step+scale*write
        return answer


def replay(program, row, count, *, site=0, flip=None, full=False, backend="auto"):
    """The register itself selects each pair of fixed-site measurement dates."""
    if count < 0:
        raise ValueError("negative command limit")
    if flip is not None and (flip[0] < 0 or flip[1] >= site):
        raise ValueError("expected an upstream intervention")
    receiver = Reader(program, site)
    events = []
    for _ in range(count):
        ticks = receiver.dates()
        probes = [(t, site, 1) for t in ticks]
        active = flip if flip is not None and flip[0] < ticks[-1] else None
        raw = (sample(row, probes, backend, flip=active)[1] if full
               else moving(row, probes, active))
        bits = "".join(raw)
        events.append(Visit(receiver.value, ticks, bits, receiver.push(bits)))
    return events


if __name__ == "__main__":
    p = Program(("0",))
    for event in replay(p, encode(p, "1"), 4):
        print("octal register", format(event.register, "o"), "ticks", event.ticks,
              "bits", event.bits, "head", event.answer or "empty")
