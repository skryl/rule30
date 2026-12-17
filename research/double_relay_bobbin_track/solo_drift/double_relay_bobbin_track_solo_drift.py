"""Two stationary apertures recover both timing and live Queue data.

The small demonstration evolves full finite Rule 30 rows from the seed.
The optional edit changes exactly one cell on the earlier moving read.
Only the stationary column is passed to the receiver.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board, calibration
from research.double_relay_bobbin_track.locator.double_relay_bobbin_track_locator import _next
from research.double_relay_bobbin_track.origin.double_relay_bobbin_track_origin import prior, rank, start
from research.double_relay_bobbin_track.solo.double_relay_bobbin_track_solo import DARK, Sample, Solo, terminated
from research.general.rule30.rule30 import Program, binary


def pack(word):
    return int(binary(word)[::-1] or "0", 8)


@dataclass(frozen=True)
class Reading:
    ticks: tuple[int, int]
    timing_bit: int
    data: Sample


class Drift:
    """The two changing integers are the Solo register and the low delay."""

    def __init__(self, program, end):
        self.solo = Solo(program, end)
        self.g = len(self.solo.q.data)+1
        self.r = 0

    def dates(self):
        if self.solo.z != DARK:
            n = rank(self.solo.z)
            return tuple(self.g+self.solo.q.distance(3*n+j) for j in (0, 1))

    def push(self, timing, data):
        if self.solo.z == DARK:
            return None
        if any(bit not in (0, 1, "0", "1") for bit in (timing, data)):
            raise ValueError("expected two bits")
        n, w = rank(self.solo.z), prior(self.solo.z)
        q = self.solo.q
        t, u = self.dates()
        clock = calibration(q.header, t-self.g, q.P*(launch(0, w)+self.r)+1+t)
        bit = int(timing) ^ clock
        self.r += bit << (3*n)
        # The raw data bit came from tick u relative to the first high.
        # Evaluate the reference only with the recovered lower digits.
        scale = 1 << (3*n)
        base = self.solo.z if self.solo.end(w) else self.solo.z % scale
        phase = 9*scale-base % (8*scale)
        raw = calibration(q.header, u-self.g, q.P*(self.r+phase)+1+u)
        return Reading((t, u), bit, self.solo.measured(int(data) ^ raw, u))


def monitor(receiver, column):
    """Consume a raw column from an arbitrary start before the first high."""
    start_at, due, first = None, None, None
    for t, bit in enumerate(column):
        if start_at is None:
            if int(bit):
                start_at = t
                due = receiver.dates()
            continue
        if t-start_at == due[0]:
            first = bit
        if t-start_at == due[1]:
            yield receiver.push(first, bit)
            due = receiver.dates()
            if due is None:
                return


@dataclass(frozen=True)
class Experiment:
    release: int
    sent: int
    received: int
    edit_site: int
    physical: int
    plain: tuple[int, ...]
    edited: tuple[int, ...]


def fixture(word="1", timing="1001", n=2, last=39):
    """Full uncompressed replay for the one-rule 1 -> 1 test family."""
    if not terminated(word) or n < len(word):
        raise ValueError("expected 0^k 1 and a generated command")
    p = Program(("1",))
    core, age = start(p, word)
    q = Board(0, header(p))
    g = len(core)-1
    delay = q.P*pack(timing)
    release = age+delay
    # Every generated queue in this fixture has tape 1. Its first high
    # decision occurs one 8^n strobe interval after the opening.
    sent = q.P*(launch(3*n, "1") + (1 << (3*n))) + 1
    received = release+g+q.distance(3*n+1)
    if sent >= received or received > release+last:
        raise ValueError("target is outside the post-emission window")
    site = sent-received
    origin = release+g
    x = y = int(core[::-1], 2)
    a, b = [], []
    for t in range(release+last+1):
        if t == sent:
            source = origin+t+site
            physical = (x >> source) & 1
            y ^= 1 << source
        a.append((x >> (origin+t)) & 1)
        b.append((y >> (origin+t)) & 1)
        x, y = _next(x), _next(y)
    return Experiment(release, sent, received, site, physical, tuple(a), tuple(b))


if __name__ == "__main__":
    trial = fixture()
    print("emit", trial.sent, "site", trial.edit_site, "bit", trial.physical)
    print("first high", trial.release, "first difference", trial.received)
    for column in (trial.plain, trial.edited):
        reader = Drift(Program(("1",)), terminated)
        readings = list(monitor(reader, column))
        print("measured", [(a.ticks, a.timing_bit, a.data.answer) for a in readings],
              "register", reader.solo.z)
