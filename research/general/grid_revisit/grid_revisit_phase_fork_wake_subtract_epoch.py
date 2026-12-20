"""Select a serial program with an unspent Rule 30 count on the same orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_distance as distance
from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_route as route
from research.general.grid_revisit import grid_revisit_phase_fork_wake_table as table
from research.general.grid_revisit import grid_revisit_phase_fork_xor as xor
from research.general.lamp_stop import borrow, borrow_dock as dock, borrow_script as script
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


def start(n):
    return distance.nominal(n)+2667


def wall(n, r):
    return 2*(12326+36720*r+4131*(11*n+1))+73


def shift(n, d):
    return table.point(11*n+1)+2*start(n)-dock.origin(d)


@lru_cache(maxsize=8)
def layer(n, digits):
    """Eastern clock inversion depends only on width and the serial script."""
    clocks = table.receiver()[1]
    phase = -(distance.nominal(n)+2438)
    pulses = route._clock([clocks[(phase+i) % 68] for i in range(68)], start(n))
    return route._rewind(pulses, borrow.fit(digits))


def install(a, b, c, r, jobs, *, alarm=False):
    """Build the full stationary receiver, or just through the last serial state.

    The shorter option omits the post-program adapter and the unused west.
    The eastern exterior is always zero above the finite support.
    """
    if r < 0:
        raise ValueError("negative address")
    n, ops = len(a), distance.program(a, b, c)
    u = script.code(jobs)
    d = start(n)+len(u)+1
    if alarm:
        u += (f"{dock.post(d, 1)[0]:02b}",)
    q = "0"*(4*r)+"1"
    front = table.connect(xor.install(q, q, ops), 24+85*len(ops), distance.nominal(n)+2438, 0)
    data = layer(n, u)+cone(front, front.start+32, wall(n, r))
    left = dock.origin(d)-2*(start(n)+len(u))
    if left+len(data) != wall(n, r)-shift(n, d):
        raise AssertionError("unexpected cropped extent")
    return dock.assemble(d, data) if alarm else Row(data, left)


@dataclass(frozen=True)
class Trace:
    engine: str
    first_tick: int
    control_site: int
    comparisons: tuple[int, ...]
    states: tuple[int, ...]
    remaining: tuple[int, ...]
    payload: int
    reports: tuple[int, ...] | None


def replay(a, b, c, r=0, jobs=(), *, alarm=False, flip=False, backend="auto"):
    """A flip is a diagnostic replacement of the first raw test after sampling.

    With alarm=True, observe the 193-cell detector at the scheduled date
    and its two nearest neighbors in time. The all-time claim is in Lean.
    """
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying this installation")
    jobs = tuple(jobs)
    row = install(a, b, c, r, jobs, alarm=alarm)
    n = len(a)
    first = start(n)
    d = first+sum(job.ticks() for job in jobs)+1
    i = dock.origin(d)-first+1
    k = 135*r+sum(x != y for x, y in zip(a, b, strict=True))
    # Only probe positions depend on runtime arithmetic.
    taps = []
    t, bit = 12326+36720*r, 1
    for j, digit in enumerate(distance.program(a, b, c)):
        if j % 11 == 2:
            taps.append((t, t-675-5511*j-shift(n, d), 1))
        t += 4097+34*(1-bit)
        bit ^= int(digit)
    serial = [(first, i, 1)]
    for job in jobs:
        t, s, _ = serial[-1]
        serial.append((t+job.ticks(), s-job.ticks(), 1))
    count = [(first+272*m, i+272*m, 1) for m in range(k+1)]
    end = (first+272*k+14, i+272*k+14, 1)
    markers = []
    if alarm:
        markers = [(t, dock.SITE, len(dock.MARKER)) for t in range(dock.date(d)-1, dock.date(d)+2)]
    windows = sorted(set(taps+serial+count+[end]+markers))
    engine, values = sample(row, windows, backend, flip=(first, i) if flip else None)
    seen = dict(zip(windows, values, strict=True))

    def bits(probes):
        return tuple(int(seen[x]) for x in probes)

    hits = tuple(m[0] for m in markers if seen[m] == dock.MARKER) if alarm else None
    return Trace(engine, first, i, bits(taps), bits(serial), bits(count), int(seen[end]), hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a")
    parser.add_argument("b")
    parser.add_argument("c", type=int, choices=(0, 1))
    parser.add_argument("jobs", nargs="*", type=script.parse, help="low-first bits or opcode:literal")
    parser.add_argument("--r", type=int, default=0)
    parser.add_argument("--alarm", action="store_true", help="include large stationary detector")
    parser.add_argument("--flip", action="store_true", help="diagnostic edit after first test")
    args = parser.parse_args()
    print(replay(args.a, args.b, args.c, args.r, args.jobs, alarm=args.alarm, flip=args.flip))
