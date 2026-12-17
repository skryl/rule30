"""A fixed three-low alarm at site 11, with a programmable light-speed wire.

Only finite instances are expanded. The demonstration removes whole moving
clock cycles to keep the two generated launches small. The longer calendar
and every intervening tick of its full installation are covered by Lean.
"""

from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import command
from research.general.rule30.rule30 import Program, Row, binary

SITE = 11
SOURCE = Program(("1", "01"))


def flash(j):
    return int(j % 10 != 9)


def _column(a, b, mask):
    """Moving return history for a new low ray when it starts at zero."""
    z = ((a | b) << 1) & mask
    shift = 1
    while shift < mask.bit_length():
        z ^= (z << shift) & mask
        shift *= 2
    return z


def _pilot(prefix, east, end, ticks):
    """Append the quiet pilot, returning only strict-past moving pins."""
    binary(prefix)
    binary(east)
    if end < len(prefix) or ticks <= end:
        raise ValueError("pilot must precede the launch")
    mask = (1 << ticks) - 1
    a = b = 0
    for bit in reversed(east):
        a, b = _column(a, b, mask) ^ (mask if bit == "1" else 0), a
    result = list(prefix)
    for d in range(end + 1):
        trial = _column(a, b, mask)
        if d < len(prefix):
            bit = int(prefix[d])
        else:
            bit = flash(d - len(prefix)) ^ (trial >> d & 1)
            result.append(str(bit))
        a, b = trial ^ (mask if bit else 0), a
    return "".join(result), (a, b)


def control(tick, hops, pins, *, announce=False):
    """Use tick pin pairs. With announce, reserve a low two ticks before receipt."""
    if not 2 <= hops <= tick or len(pins) != 2:
        raise ValueError("need two traces and at least two hops")
    if any(x < 0 or x.bit_length() > tick for x in pins):
        raise ValueError("pins must end strictly before the launch")
    a, b = pins
    a |= 1 << tick  # hypothetical high, independent of the actual data bit
    depth = tick - hops
    receipt = tick + hops
    mask = (1 << (receipt + 2)) - 1
    bits = []
    for d in range(depth + 1, receipt + 2):
        trial = _column(a, b, mask)
        if d >= receipt:
            target, wanted = d, 0
        elif (d - depth) % 2 == 0:
            target, wanted = d, int(not announce or d + 2 < receipt)
        else:
            target, wanted = tick + (d - depth - 1) // 2, 0
        bit = wanted ^ (trial >> target & 1)
        bits.append(str(bit))
        a, b = trial ^ (mask if bit else 0), a
    return "".join(bits)


@dataclass(frozen=True)
class Flight:
    tick: int
    hops: int
    pins: tuple[int, int]

    @property
    def receipt(self):
        return self.tick + self.hops

    @property
    def site(self):
        return SITE + self.hops


@dataclass(frozen=True)
class Board:
    row: Row
    flights: tuple[Flight, ...]
    through: int
    start: int


def assemble(east, stages, prefix=""):
    """Append (pilot length, hop count) stages, ordered by ordinary time."""
    flights = []
    start = len(prefix)
    for margin, hops in stages:
        if margin < 1 or hops < 2:
            raise ValueError("expect a nonempty pilot and two or more hops")
        depth = len(prefix) + margin - 1
        tick = depth + hops
        prefix, pins = _pilot(prefix, east, depth, tick)
        prefix += control(tick, hops, pins)
        flights.append(Flight(tick, hops, pins))
    if not flights:
        raise ValueError("no flights")
    prefix, _ = _pilot(prefix, east, len(prefix) + 1, len(prefix) + 2)
    return Board(Row(prefix[::-1] + east, SITE + 1 - len(prefix)),
                 tuple(flights), len(prefix) - 1, start)


@dataclass(frozen=True)
class Trace:
    column: str
    hits: tuple[int, ...]
    launches: tuple[int, ...]
    changes: tuple[int, ...]


def replay(board, flip=None):
    """Direct Rule 30 in the east-moving frame. Inspect every tick at 11."""
    if flip is not None and flip not in range(len(board.flights)):
        raise ValueError("unknown intervention")
    row = board.row
    x = int(row.data[::-1], 2)
    frame = SITE - row.start
    samples = []
    launches = []
    changes = []
    n = 0
    for t in range(board.through + 1):
        samples.append(str(x >> (frame - t) & 1))
        if n < len(board.flights):
            f = board.flights[n]
            if t == f.tick:
                j = f.site - row.start - t
                if flip == n:
                    x ^= 1 << j
                launches.append(x >> j & 1)
                changes.append(0)
                prior = launches[-1]
            if f.tick <= t <= f.receipt:
                j = f.site - row.start - t - (t - f.tick)
                now = x >> j & 1
                changes[-1] += int(prior != now)
                prior = now
                if flip is None or n <= flip:
                    if t < f.receipt and x >> (j - 1) & 1:
                        raise AssertionError("closed predecessor")
                    if t == f.receipt and now == launches[-1]:
                        raise AssertionError("wrong final polarity")
                if t == f.receipt:
                    n += 1
        x ^= (x >> 1) | (x >> 2)
    column = "".join(samples)
    hits = tuple(t for t in range(len(column) - 2) if column[t:t + 3] == "000")
    upto = len(board.flights) if flip is None else flip + 1
    expected = tuple(board.flights[j].receipt - 1 for j in range(upto) if launches[j])
    end = board.flights[upto - 1].receipt - 1
    tested = tuple(t for t in hits if t >= board.start and (flip is None or t <= end))
    if tested != expected:
        raise AssertionError((tested, expected))
    return Trace(column, hits, tuple(launches), tuple(changes))


@lru_cache(maxsize=2)
def generated(word):
    """Rank two of one live source, using a whole-cycle advance of the read."""
    if word not in ("1", "11"):
        raise ValueError("expected 1 or 11")
    east = "0" + word
    prefix, _ = _pilot("", east, 300, 301)
    pilot = Row(prefix[::-1] + east, SITE - 300)
    current = list(SOURCE.states(word, 2))[2][1]
    launch = command(pilot, 1, 2, current)
    scale = 128
    tick = scale * (body(current) // 2 + 2 + pilot[launch.tap])
    if (launch.tick - tick) % (2 * scale):
        raise AssertionError("unaligned short launch")
    depth = SITE - launch.tap
    board = assemble(east, ((depth + 1, tick - depth),))
    if board.row.data[-len(east)-depth-1:] != pilot.data[-len(east)-depth-1:]:
        raise AssertionError("changed moving tap")
    return current, board


if __name__ == "__main__":
    for s in ("1", "11"):
        queue, fixture = generated(s)
        f = fixture.flights[0]
        for edit in (None, 0):
            trace = replay(fixture, edit)
            print(s, queue, f.tick, f.site, f.receipt, edit, trace.launches,
                  trace.changes, trace.hits)
