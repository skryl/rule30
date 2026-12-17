"""One stationary sample and one persistent integer per Queue command.

The clock calculation is external. A prefix-free end code replaces a supplied
input length. The demonstration uses tiny framed streams so that at least one
test can replay the raw stationary measurements with ordinary Rule 30.
"""

from dataclasses import dataclass
from typing import Callable

from research.compass_queue.overview.compass_queue import body, header, launch
from research.compass.tally.compass_tally import Board, calibration
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch
from research.double_relay_bobbin_track.origin.double_relay_bobbin_track_origin import prior, rank
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.rule30.rule30 import Program, binary


@dataclass(frozen=True)
class End:
    """A bounded Weave frame recognizer as in Solo.End.Code.

    At the first underlying high, next_frame maps the count of preceding
    zeros to (terminal, remaining_weave_bits_in_frame).
    """
    prelude: int
    limit: int
    next_frame: Callable[[int], tuple[bool, int]]

    def __post_init__(self):
        if self.limit < 7 or not 0 <= self.prelude <= self.limit:
            raise ValueError("invalid frame limits")

    def __call__(self, prefix):
        j, wait = 0, self.prelude
        for x in binary(prefix):
            if wait:
                wait -= 1
            elif j is None:
                return False
            elif x == "1":
                j, wait = min(self.limit, j+1), 7
            else:
                last, size = self.next_frame(j)
                if size < 0:
                    raise ValueError("negative number of bits remaining")
                j, wait = None if last else 0, min(size, self.limit)
        return j is None and wait == 0


def terminated(word):
    """Tiny raw fixture. Admit any sequence of lows and one final high."""
    return word.endswith("1") and "1" not in word[:-1]


# One frame, ending two underlying cells after its first high.
PADDED = End(0, 23, lambda j: (True, 23))
DARK = 2


@dataclass(frozen=True)
class Sample:
    index: int
    answer: int
    after_input: bool
    report: bool
    tick: int | None
    moving: int | None


class Solo:
    """Only z changes. The program, station and recognizer are fixed."""

    def __init__(self, program, end, site=0):
        if site < 0:
            raise ValueError("negative station")
        self.site = site
        self.end = end
        self.q = Board(0, header(program))
        self.payloads = tuple(map(body, program.rules))
        self.z = 0

    def date(self):
        """None once the receiver has been permanently disarmed."""
        if self.z != DARK:
            return self.site+self.q.distance(3*rank(self.z)+1)

    def push(self, x):
        """Read one raw bit. The reference uses only the fixed header."""
        if self.z == DARK:
            return None
        if x not in (0, 1, "0", "1"):
            raise ValueError("expected a bit")
        n, t = rank(self.z), self.date()
        d = 1 << (3*n)
        base = self.z if self.end(prior(self.z)) else self.z % d
        phase = 9*d-base % (8*d)
        clock = calibration(self.q.header, t-self.site, self.q.P*phase+1+t)
        return self.measured(int(x) ^ clock, t)

    def measured(self, bit, tick=None):
        """Arithmetic layer after calibration. No call to a CTS simulator."""
        z = self.z
        if z == DARK:
            return None
        if bit not in (0, 1):
            raise ValueError("expected a calibrated bit")
        n, late = rank(z), self.end(prior(z))
        d = 1 << (3*n)
        high, low = divmod(z, d)
        stride = 1 if bit else 3
        payload = self.payloads[n % len(self.payloads)] if bit else 0
        block = payload << high.bit_length()
        if late:
            new = z + d*(stride+block)
        else:
            new = low + d*(stride+8*(high+block))
        if rank(new) != n+1 or (late and high % 8 + stride != 7):
            new = DARK
        self.z = new
        alarm = new != DARK and late and n % 8 == 0 and high == 9_586_982
        return Sample(n, bit, late, alarm, tick, self.q.P*z if late else None)


def compare(word, count, *, flip=None):
    """Feed genuine CTS heads to the arithmetic layer on a compact latch.

    This separately checks the arithmetic without trying to generate the
    astronomical physical Queue column for the eight-rule example.
    """
    p = latch("010").program
    w = encode(word)
    if not PADDED(w):
        raise ValueError("expected a frame of form 0^k 1 b c")
    r, hits = Solo(p, PADDED), []
    for i, (_, tape) in enumerate(p.states(w, count)):
        if not tape:
            raise AssertionError("unexpected empty tape")
        record = r.measured(int(tape[0]) ^ (i == flip))
        if flip is not None and i >= flip:
            if r.z != DARK:
                raise AssertionError("expected a generated-bit intervention")
            continue
        if record.after_input != (i >= len(w)):
            raise AssertionError("bad boundary")
        if record.after_input:
            actual = r.q.P*(launch(3*i, tape)-launch(0, w))
            if record.moving != actual:
                raise AssertionError("wrong opening date")
        if record.report != (i % 8 == 0 and tape == encode("0")):
            raise AssertionError("wrong singleton decision")
        if record.report:
            hits.append(i)
    return tuple(hits)


def small():
    """Replay one generated-symbol intervention on an actual Rule 30 row."""
    from research.double_relay_bobbin_track.witness.double_relay_bobbin_track_witness import replay

    trial = replay()
    p = Program(("1",))
    for column in trial.columns:
        r = Solo(p, terminated, site=3)
        readings = []
        while r.date() is not None and r.date() < len(column):
            readings.append(r.push(column[r.date()]))
        print("dates", [s.tick for s in readings], "answers", [s.answer for s in readings],
              "register", r.z)
    print("stationary edit", trial.date, "moving tick", trial.moving_date,
          "moving bits", trial.moving_bits)


if __name__ == "__main__":
    small()
    for word in ("0100", "00100", "000100"):
        print("calibrated head replay", word, compare(word, 320))
    print("with a generated edit at rank 200", compare("0100", 320, flip=200))
