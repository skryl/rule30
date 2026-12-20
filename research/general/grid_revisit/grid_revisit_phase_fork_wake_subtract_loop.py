"""A recirculating two-bit decrement and one delayed conditional command."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract as gate
from research.general.grid_revisit.grid_revisit_phase_fork import query
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def install(k, c, v):
    """Set k=None to omit the single active-low request."""
    if v not in range(4):
        raise ValueError("expected a two-bit initial phase")
    row = gate.install(0 if k is None else k, 0, 0, c)
    data = list(row.data)
    data[:44] = f"{gate.layers()[(603+816*v)%1088]:044b}"[::-1]
    if k is None:
        data[query(0)-gate.RAY] = "1"
    return Row("".join(data), gate.RAY, right=row.right)


def tick_at(n):
    return 55141+272*n


@dataclass(frozen=True)
class Update:
    tick: int
    window: str
    after: int

    @property
    def before(self):
        return int(self.window[0])*2+int(self.window[2])


def replay(k, c, v, *, cycles=6, flip=None, backend="auto"):
    """Observe every decrement on one orbit. Optional flip=(cycle, bit)."""
    row = install(k, c, v)
    count = cycles if k is None else 135*k+1
    if count <= 0:
        raise ValueError("at least one cycle required")
    times = [tick_at(n) for n in range(count)]
    if k is not None:
        times.append(55362+36720*k)
    windows = []
    for t in times:
        i = gate.RAY+t
        windows.extend(((t, i, 6), (t+1, i+3, 1), (t+2, i+2, 1)))
    change = None
    if flip is not None:
        n, bit = flip
        if not 0 <= n < count or bit not in (0, 1):
            raise ValueError("flip requires an ordinary cycle and a bit number")
        t = times[n]
        change = (t, gate.RAY+t+(2 if bit == 0 else 0))
    engine, values = sample(row, windows, backend, flip=change)
    return engine, [Update(t, w, int(z)*2+int(q))
                    for t, w, q, z in zip(times, values[::3], values[1::3], values[2::3], strict=True)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("c", type=int, choices=(0, 1))
    parser.add_argument("v", type=int, choices=range(4))
    parser.add_argument("--k", type=int, help="command index multiplier (absent by default)")
    parser.add_argument("--cycles", type=int, default=6, help="cycles to observe without a request")
    parser.add_argument("--flip", nargs=2, type=int, metavar=("CYCLE", "BIT"))
    args = parser.parse_args()
    engine, updates = replay(args.k, args.c, args.v, cycles=args.cycles, flip=args.flip)
    print(engine)
    for u in updates:
        print(u.tick, u.window, u.before, "->", u.after)
