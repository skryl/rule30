"""Delayed last-zero or exhaustion contact for the Drain program."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.flare_dispatch.compass_queue_flare_dispatch import PULSE, packet
from research.compass_queue.flare_focus.compass_queue_flare_focus import Origin, _inverse, tap, upper
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quick_stop.binary.quick_stop_binary import age
from research.general.rule30.rule30 import Program, Row


PROGRAM = Program(("10", "0"))
SEED = Origin(Row("1", 9, LEFT), 9, 10, 1)


def tape(n, active):
    if n < 0:
        raise ValueError("negative size")
    return "01"*(2*n)+("1" if active else "10")


@dataclass(frozen=True)
class Plan:
    offset: int
    step: int
    due: int
    pin: int
    alarm: int

    def front(self, t):
        return 142+72*self.due+32*t


def plan(n, empty):
    w = tape(n, True)
    i = 6*n+3+int(empty)
    t = 11*(age(i, "" if empty else "0")-age(0, w))
    return Plan(4*n+2, i, t, 159+104*t, 314+209*t)


def steps(n, active):
    w = tape(n, active)
    return [(11*(age(i, v)-age(0, w)), p, v)
            for i, (p, v) in enumerate(PROGRAM.states(w, 6*n+12))]


def check(n):
    yes, no = steps(n, True), steps(n, False)
    p, q = plan(n, False), plan(n, True)
    h = 6*n+1
    if len(yes) != h+4 or yes[h][1:] != (1, "10") or yes[-1][2]:
        raise AssertionError("missing finite trajectory")
    if [v for _, _, v in yes[h+1:]] != ["00", "0", ""]:
        raise AssertionError("missing last generated zero")
    if any((p0, v) != ((0, "10") if k % 2 == 0 else (1, "010"))
           for k, (_, p0, v) in enumerate(no[h+1:])):
        raise AssertionError("lost productive cycle")
    for row in (yes, no):
        for j in range(2*n):
            _, phase, contents = row[2*j+1]
            if (phase, contents[0]) != (1, "1") or row[2*j+2][2] != contents[1:]+"0":
                raise AssertionError("not an actual write")
        if row[h+1][0] >= p.due:
            raise AssertionError("early delivery")
    if yes[-2][0] != p.due or yes[-1][0] != q.due or p.alarm <= q.due:
        raise AssertionError("gate did not line up")
    if not no[h+1][0] < p.due < q.due < no[h+2][0]:
        raise AssertionError("quiet crossing")
    return p, q


@lru_cache(maxsize=32)
def calibration(k, rank):
    """One calibration for both input ages on the one-tick origin."""
    phase = 3 << (rank-1)
    def raw(a):
        return upper(SEED, rank, a+phase) & 1
    a = 0
    for j in reversed(range(k, rank)):
        mid = a+(1 << j)
        if raw(mid) == raw(a):
            a = mid
    if not raw(a):
        a += 1 << rank
    return a


def ray(n, empty, active):
    s = plan(n, empty)
    rank = s.step+1
    total = age(0, tape(n, True))+s.due
    lead = (3 << (rank-1))+(total << (rank+1))-total
    phase = calibration(s.offset, rank)+lead+age(0, tape(n, active))
    x = upper(SEED, rank, phase)
    if (evolve(x, s.due % (2 << rank)) & 1) != active:
        raise AssertionError("wrong transmitting bit")
    return x


@lru_cache(maxsize=8)
def encode(n, empty, active):
    """Materialize the finite installation. Its width scales exponentially."""
    s = plan(n, empty)
    x = ray(n, empty, active)
    width = s.pin-s.due-9
    y = x
    above = bytearray()
    for _ in range(s.due):
        above.append(y & 3)
        y = evolve(y, 1)
    z = int(packet(width)[::-1], 2)
    for value in reversed(above):
        z = _inverse(z, width, value)
    size = width+10-tap(SEED, s.step+1)
    return Row(f"{z | x << width:0{size}b}"[::-1], 9, LEFT)


def verify(n, empty, active, flip=False, through=False, backend="auto"):
    s = plan(n, empty)
    x = encode(n, empty, active)
    pos = s.pin-s.due+9-tap(SEED, s.step+1)
    header = [(t, pos+t, 3) for t, _, _ in steps(n, active) if t <= s.due]
    opening = (s.due, s.pin-17, 18)
    column = [(t, 2, 1) for t in range(s.alarm+1)] if through else []
    probes = sorted(header+[opening]+column)
    mode, out = sample(x, probes, backend, flip=(s.due, s.pin) if flip else None)
    obs = dict(zip(probes, out, strict=True))
    if any(obs[q] != "100" for q in header):
        raise AssertionError("lost table")
    if obs[opening] != packet(17)+str(int(active)):
        raise AssertionError("missing key or wrong polarity")
    if through:
        seen = next((t for t, q in enumerate(column) if obs[q] != PULSE[t % 11]), None)
        if seen != (s.alarm if active != flip else None):
            raise AssertionError(("wrong alarm", seen))
    return mode, len(x.data), obs[opening]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=0)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    print(check(args.n))
    if args.replay:
        for mode in (False, True):
            for bit in (False, True):
                for toggle in (False, True):
                    print(mode, bit, toggle, verify(args.n, mode, bit, toggle, True))
