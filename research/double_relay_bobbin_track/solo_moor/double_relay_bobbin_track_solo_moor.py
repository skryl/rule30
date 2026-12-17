"""Same western edge, variable silence and an earlier generated contact."""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, header, launch
from research.compass.tally.compass_tally import Board, calibration
from research.double_relay_bobbin_track.locator.double_relay_bobbin_track_locator import _row
from research.double_relay_bobbin_track.origin.double_relay_bobbin_track_origin import prior, rank, start
from research.double_relay_bobbin_track.solo.double_relay_bobbin_track_solo import DARK, Solo
from research.double_relay_bobbin_track.solo_drift.double_relay_bobbin_track_solo_drift import Reading, monitor, pack
from research.general.rule30.rule30 import Program


def bias(n, word, r):
    return r + (4 << (3*n)) - 2*body(word)


class Moor:
    """Persistent state consists of the Solo register and low address."""

    def __init__(self, program, end):
        self.solo = Solo(program, end)
        self.g = len(self.solo.q.data)+1
        self.r = 0

    def dates(self):
        if self.solo.z != DARK:
            n = rank(self.solo.z)
            return tuple(self.g+self.solo.q.distance(3*n+j) for j in (0, 1))

    def push(self, marker, data):
        if self.solo.z == DARK:
            return None
        if any(bit not in (0, 1, "0", "1") for bit in (marker, data)):
            raise ValueError("expected two bits")
        z, q = self.solo.z, self.solo.q
        n, prefix = rank(z), prior(z)
        t, u = self.dates()
        scale = 1 << (3*n)
        a = bias(n, prefix, self.r)
        phase0 = launch(0, prefix)+a
        bit = int(marker) ^ calibration(q.header, t-self.g, q.P*phase0+1+t)
        self.r += scale*bit
        base = z if self.solo.end(prefix) else z % scale
        phase1 = 9*scale-base % (8*scale) + bias(n, prefix, self.r)
        head = int(data) ^ calibration(q.header, u-self.g, q.P*phase1+1+u)
        return Reading((t, u), bit, self.solo.measured(head, u))


PROGRAM = Program(("0", "1"))
ADDRESS = "10001"


@dataclass(frozen=True)
class Trial:
    western: int
    tape: int
    release: int
    emission: int
    arrival: int
    edit_site: int
    moving_bit: int
    plain: bytes
    edited: bytes
    east: bytes


def fixture(word, address=ADDRESS):
    """Evolve the entire prepared board, then retain every ray that can
    affect the chosen column through command 2. All ranks use the same
    column. The comparison run flips just the earlier emitted cell.
    """
    if word not in ("01", "11"):
        raise ValueError("expected 01 or 11")
    q = Board(0, header(PROGRAM))
    g = len(q.data)+1
    core, age = start(PROGRAM, word)
    row = _row(core, age)
    delay = q.P*(pack(address)-2*body(word))
    west = -delay-g-2*age
    # These two input words leave respectively 1 and 01 after two
    # commands. Only the independent comparison edit uses this fact.
    queue = "1" if word == "01" else "01"
    emitted = q.P*(launch(6, queue)-launch(0, word)+(1 << 6))
    received = delay+g+q.distance(7)
    if emitted >= received:
        raise ValueError("address too short for a post-emission edit")
    shift = -west-received
    if shift < 0:
        raise ValueError("need a longer prepared board")
    # Index 0 is the ray received last. Western cells can never affect it.
    x = y = row >> shift
    a, b, east = (bytearray(received+1) for _ in range(3))
    for t in range(received+1):
        if t == emitted:
            moving_bit = x & 1
            y ^= 1
        a[t] = (x >> (received-t)) & 1
        b[t] = (y >> (received-t)) & 1
        east[t] = (x >> (received-t+33)) & 1
        x ^= (x >> 1) | (x >> 2)
        y ^= (y >> 1) | (y >> 2)
    return Trial(west, row, delay, emitted, received, emitted-received,
                 moving_bit, bytes(a), bytes(b), bytes(east))


def first_bit(center, east):
    """Report once precisely if site 0 is high at the first high on 33."""
    for i, (bit, trigger) in enumerate(zip(center, east)):
        if trigger:
            return i if bit else None
    return None


def two(column):
    """The tiny demonstration uses exactly two initial bits."""
    r = Moor(PROGRAM, lambda word: len(word) == 2)
    return tuple(monitor(r, column)), r.solo.z


if __name__ == "__main__":
    for word in ("11", "01"):
        t = fixture(word)
        print(word, "west", t.western, "first high", t.plain.index(1))
        print("moving", t.emission, t.edit_site, t.moving_bit, "arrives", t.arrival)
        for column in (t.plain, t.edited):
            visits, z = two(column)
            print("raw", column[-1], "decoded", [r.data.answer for r in visits],
                  "register", z)
