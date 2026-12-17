"""One raw Rule 30 bit per ordinary tick for a fixed cyclic tag table.

The sampler computes address(program, t) independently of the input and
of all measurements. Reader consumes only the resulting binary stream.
The clock uses the packed calculation from track_pair_read_clock.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.track_flag.walk.track_flag_walk import date, offer, ticket
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import base, panel
from research.track_pair_read.shift.track_pair_read_shift import previous


def offset(period, e):
    """Number of dropped label bits modulo three, using integer arithmetic."""
    if 5 <= e % 16 <= 7:
        return e % 16-5
    scale = 16*(period+1)
    n = max(0, (e//scale).bit_length()-1)//4
    x = e//(scale << (3*n))
    mark = (1 << n) + (x & ((1 << n)-1))
    k = ((mark ^ (mark-1))+1).bit_length()-1
    return min(n, k) % 3


def span(period, e):
    return 6*(e+1)+2*offset(period, e)


def ray_at(period, e, j, enabled=True):
    """Relative position x(t)-t within epoch e, with j=t-T."""
    m = span(period, e)
    jump = 2*(span(period, e+1)-m)
    pauses = int(enabled and j >= -3)+max(0, j-(m+1))
    return -2-2*m-min(jump, pauses)


def address(program, tick):
    if tick < 0:
        raise ValueError("negative tick")
    c = clock(program)
    e = max(0, ((tick//c.period).bit_length()-1)//16-1)
    request = offer(c, e)
    j = tick-date(c, e, request)
    return tick+ray_at(c.period, e, j, request is not None)


@dataclass
class Reader:
    """States 0..2 cold, 3..36 live, 37..38 pending a closing pair."""
    state: int = 0

    def read(self, bit):
        if bit not in (0, 1):
            raise ValueError("expected one bit")
        s = self.state
        if s < 3:
            self.state = (3 if s == 2 else 0) if bit else min(2, s+1)
        elif s < 37:
            if bit:
                self.state = 37 if s == 35 else 3 if s >= 5 else 0
            else:
                self.state = 35 if s == 36 else s+1
        elif bit:
            self.state = 0
        elif s == 37:
            self.state = 38
        else:
            self.state = 5
            return True
        return False

    def silence(self, count):
        """Feed count zeros. Return the zero-based indices of any replies."""
        if count < 0:
            raise ValueError("negative run")
        # Every state is fixed or on a silent two-cycle after 36 lows.
        steps = count if count <= 36 else 36+count % 2
        return tuple(i for i in range(steps) if self.read(0))


def trial(program, word, label, *, epoch=None):
    c = clock(program)
    b = base(c.period, label)
    e = b if epoch is None else epoch
    if ticket(c.period, e) != b:
        raise ValueError("the specified epoch carries a different label")
    request = offer(c, e)
    if request is None:
        raise ValueError("disabled trial")
    delay, height = request
    return e, span(c.period, e), body(word)+1+delay-height


def replay(program, word, label, backend="auto"):
    """Sample every tick from T-4 through F+3 on the reduced orbit.

    For small trials only. The work and storage grow with m, so a long
    history or table may already be too large for a physical replay.
    """
    e, m, delta = trial(program, word, label)
    q = panel(program)
    lo = ray_at(q.P, e, m+3)
    row = reduced_row(q, lo, delta, backend)
    windows = ((j+4, j+4+ray_at(q.P, e, j), 1) for j in range(-4, m+4))
    name, views = sample(row, windows, backend)
    reader = Reader()
    hits = tuple(j for j, b in enumerate(views, -4) if reader.read(int(b)))
    return name, "".join(views), hits


def reduced_row(q, lo, delta, backend):
    """Moving-frame suffix at relative time -4, with a blank east."""
    if delta < 0:
        raise ValueError("replay requires a nonnegative phase residue")
    width = len(q.header)-lo
    age = q.P*delta-3
    if age >= 0:
        _, (bits,) = sample(Row(q.header), [(age, lo+age, width)], backend)
    else:
        row = int(q.header[::-1], 2) << -lo
        for _ in range(-age):
            row = previous(row, width)
        bits = f"{row:0{width}b}"[::-1]
    return Row(bits, lo)


def opening(header, r):
    """Read T-4..T-1 in a trial with zero phase residue.

    Undo three ticks from the right. Each of the three inverse passes
    needs its last two output bits. Once west of the seed, the 64 possible
    carry tuples let us skip arbitrarily many zero input columns.
    """
    if r >= 0:
        raise ValueError("expected a negative ray")
    carries = [0, 0, 0]

    def column(bit):
        result = [bit]
        for k, old in enumerate(carries):
            bit ^= bool(old)
            carries[k] = (old << 1 | bit) & 3
            result.append(bit)
        return result

    for b in reversed(header):
        column(int(b))
    left = -r-1
    seen = {}
    while left:
        key = tuple(carries)
        if key in seen:
            left %= seen[key]-left
            break
        seen[key] = left
        column(0)
        left -= 1
    for _ in range(left):
        column(0)
    east, west = column(0), column(0)
    return "".join(map(str, (east[3], west[2], west[1], west[0])))


def compressed(program, word, label):
    """Replay a zero-residue trial from T-4 through F+3 in run lengths.

    This reduction uses the known phase to prepare a test fixture. Neither
    the sampling clock nor the detector needs the word or this shortcut.
    """
    e, m, delta = trial(program, word, label)
    if delta:
        raise ValueError("expected a zero phase residue")
    q = panel(program)
    first = opening(q.header, ray_at(q.P, e, -4))
    # T..F is west of the front. Retain four cells at the western
    # edge and iterate the exact local rule to sample F+1..F+3.
    x = int(q.header[:4][::-1], 2)
    seen = {}
    todo = m+2
    while todo:
        if x in seen:
            todo %= seen[x]-todo
            if not todo:
                break
        seen[x] = todo
        x = (x << 2 ^ (x << 1 | x)) & 15
        todo -= 1
    last = ""
    for i in (1, 2, 3):
        last += str(x >> i & 1)
        x = (x << 2 ^ (x << 1 | x)) & 15
    reader = Reader()
    hits = [j for j, b in enumerate(first, -4) if reader.read(int(b))]
    hits.extend(reader.silence(m+1))
    hits.extend(j for j, b in enumerate(last, m+1) if reader.read(int(b)))
    return (first, m+1, last), tuple(hits)


if __name__ == "__main__":
    p = Program(("0",))
    for w, h in (("", ""), ("0", "0"), ("1", "10")):
        for k in range(3):
            z = "0"*k+"1"+h
            print(repr(w), z, compressed(p, w, z))
