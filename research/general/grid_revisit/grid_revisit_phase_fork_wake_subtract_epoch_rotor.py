"""A repeated Rule 30 decrement with literal carries on a moving register."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_epoch as epoch
from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_loop as loop
from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_route as route
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row

AGES = {"command": 0, "units": 16, "high": 17}


def seed(value):
    if value not in range(8):
        raise ValueError("expected a three-bit initial value")
    return 0x29F00 + (value >> 2) + (value & 2) + ((1 ^ (value & 1)) << 4)


def value(word):
    return 4*(word & 1)+(word & 2)+(1 ^ ((word >> 4) & 1))


@lru_cache(maxsize=32)
def stock(first, v):
    clock = epoch.table.receiver()[1]
    east = route._clock([clock[(25-first+i) % 68] for i in range(68)], first)
    return "1"+route._rewind(east, f"{seed(v):018b}"[::-1])


def install(a, b, c, v, d=0):
    """Use a finite seed with blank exteriors. Count = 135*d + Hamming(a,b)."""
    if d < 0:
        raise ValueError("negative address")
    ops = epoch.distance.program(a, b, c)
    request = "0"*(4*d)+"1"
    core = epoch.xor.install(request, request, ops)
    front = epoch.table.connect(core, 24+85*len(ops), epoch.distance.nominal(len(a))+2438, 0)
    j = front.start+32
    return Row(stock(epoch.start(len(a)), v)+cone(front, j, epoch.wall(len(a), d)), j-19)


def open_row(c, v, k=None):
    """Run forever, or clear one eastern pin for a terminal packet after 135*k epochs."""
    row = loop.install(k, c, 0)
    return Row(stock(55318, v)+row.data[44:], route.J-19, right=row.right)


@dataclass(frozen=True)
class Step:
    tick: int
    word: str
    more: int
    units: int
    high: int

    @property
    def before(self):
        return value(int(self.word[:18][::-1], 2))

    @property
    def result(self):
        return 2*self.high+self.units

    @property
    def command(self):
        return int(self.word[4])


@dataclass(frozen=True)
class Replay:
    engine: str
    steps: tuple[Step, ...]
    taps: tuple[int, ...]
    windows: tuple[str, ...]
    payload: int | None


def run(row, first, last, *, terminal=True, flip=None, width=128, backend="auto", changes=()):
    """Measure one physical run. A flip is applied immediately after its pin is read.

    windows[n][i] is indexed westward from the port. Taps are derived by
    comparing these windows at powers of two with the initial window.
    """
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast for the complete orbit")
    if last < 0 or width < 18:
        raise ValueError("nonnegative epoch limit and at least 18 rays required")
    j = row.start+19
    times = [first+272*m for m in range(last+1)]
    change = None
    if flip is not None:
        m, pin = flip
        if pin not in AGES or not 0 <= m < last:
            raise ValueError("expected a live epoch and a command, units or high pin")
        t = times[m]
        change = (t+AGES[pin], j+t-(14 if pin == "command" else 1))
    probes = []
    for t in times:
        probes.extend(((t, j+t-width, width+2), (t+16, j+t-1, 1), (t+17, j+t-1, 1)))
    end = times[-1]+14
    if terminal:
        probes.insert(-2, (end, j+end+1, 1))
    engine, data = sample(row, probes, backend, flip=change, flips=changes)
    payload = int(data.pop(-3)) if terminal else None
    windows = tuple(s[:width][::-1] for s in data[::3])
    steps = tuple(Step(t, w[width-18:width], int(w[-1]), int(q), int(z))
                  for t, w, q, z in zip(times, data[::3], data[1::3], data[2::3], strict=True))
    taps = []
    for i in range(last.bit_length()):
        a = next((p for p, (x, y) in enumerate(zip(windows[0], windows[1 << i])) if x != y), None)
        if a is None:
            break
        taps.append(a)
    return Replay(engine, steps, tuple(taps), windows, payload)


def cancel(row, ref, m, i):
    """Changes for a diagnostic restoration of only the source band at the midpoint."""
    if min(i, m) < 0 or i+1 >= len(ref.taps) or m+(2 << i) >= len(ref.steps):
        raise ValueError("need an observed destination tap and a complete carry interval")
    lo, hi = ref.taps[i:i+2]
    mid = m+(1 << i)
    t = ref.steps[mid].tick
    return [(t, row.start+18+t-p) for p in range(lo, hi) if ref.windows[m][p] != ref.windows[mid][p]]


def adjacent(row, ref, m, i, backend="auto"):
    """Cancel the next higher output by flipping just one neighboring site.

    This diagnostic uses the natural trajectory to choose a time. It does
    not participate in loading the counter, its ordinary run or its cutoff.
    """
    if min(i, m) < 0 or i+1 >= len(ref.taps) or m+(2 << i) >= len(ref.steps):
        raise ValueError("need an observed destination tap and a complete carry interval")
    q = row.start+18-ref.taps[i+1]
    begin, end = ref.steps[m].tick, ref.steps[m+(2 << i)].tick
    span = 16
    while end > begin:
        lo = max(begin, end-span)
        windows = [(t, q+t+2, 1) for t in range(lo, end)]
        _, values = sample(row, windows, backend)
        for t, value_at_t in zip(range(end-1, lo-1, -1), reversed(values)):
            if value_at_t == "0":
                return [(t, q+t+1)]
        end = lo
        span *= 2
    raise AssertionError("an even interval with a net toggle must contain a zero")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("v", type=int, choices=range(8))
    parser.add_argument("--payload", type=int, choices=(0, 1), default=0)
    parser.add_argument("--words", nargs=2, metavar=("A", "B"))
    parser.add_argument("--address", type=int, help="set one request pin")
    parser.add_argument("--last", type=int, default=16, help="last epoch to observe for a perpetual input")
    parser.add_argument("--width", type=int, default=128)
    diagnostic = parser.add_mutually_exclusive_group()
    diagnostic.add_argument("--flip", nargs=2, metavar=("EPOCH", "PIN"))
    diagnostic.add_argument("--adjacent", type=int, nargs=2, metavar=("EPOCH", "STAGE"))
    diagnostic.add_argument("--cancel", type=int, nargs=2, metavar=("EPOCH", "STAGE"))
    args = parser.parse_args()
    if args.words:
        a, b = args.words
        row = install(a, b, args.payload, args.v, args.address or 0)
        first = epoch.start(len(a))
        last = 135*(args.address or 0)+sum(x != y for x, y in zip(a, b))
        terminal = True
    else:
        row = open_row(args.payload, args.v, args.address)
        first = 55318
        terminal = args.address is not None
        last = 135*args.address if terminal else args.last
    flip = (int(args.flip[0]), args.flip[1]) if args.flip else None
    ref = run(row, first, last, terminal=terminal, width=args.width)
    print(ref.engine, "first distinguishing rays", ref.taps)
    changes = cancel(row, ref, *args.cancel) if args.cancel else []
    if args.adjacent:
        changes = adjacent(row, ref, *args.adjacent)
    if changes:
        print("diagnostic flips (tick, site)", changes)
    observed = run(row, first, last, terminal=terminal, flip=flip, width=args.width, changes=changes) \
        if changes or flip else ref
    print("tick   value  G  busy  Z'Q'  stages")
    for s, w in zip(observed.steps, observed.windows):
        bits = "".join(w[i] for i in ref.taps)
        print(f"{s.tick:6}  {s.before}      {s.command}  {s.more}     {s.high}{s.units}    {bits}")
    if terminal:
        print("payload", observed.payload)
