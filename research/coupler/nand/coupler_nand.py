"""An exact two-tick NAND wire on a phase-2 Canal sender.

The two taps are 31 and 29 (or 28). All higher cells are free.
A diagnostic flip at tick two can set the wire high to force a packet.
"""
from research.coupler.climb.coupler_climb import stage, successor
from research.coupler.causal.coupler_projection import column
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET

QUIET = 0x44FC14BE
RISE = 0x118B50C7
FLAT = 0x218B50C7


def key(a, b, second=29):
    if second not in (28, 29) or (a not in (0, 1) or b not in (0, 1)):
        raise ValueError("two bits and a choice of second tap required")
    return QUIET ^ (int(not a) << 30) ^ (int(not b) << (second-1))


def replay(a, b, second=29, tail="", backend="auto", *, raise_wire=False):
    """Check a finite contact cone. Monitor every tick from launch."""
    row = Row(f"{key(a, b, second):031b}"[::-1]+tail, 1, wall(2))
    dates = [(t, 0, 17) for t in range(204)]
    dates.insert(3, (2, 29, 1))
    flip = (2, 29) if a and b and raise_wire else None
    mode, rows = sample(row, dates, backend, flip=flip)
    wire = int(rows.pop(3))
    first = next((i for i, w in enumerate(rows) if w.startswith("01")), None)
    failure = next((i for i in range(13, len(rows))
                    if rows[i][0] != rows[i-13][0]), None)
    if first is not None and int(rows[first][1:][::-1], 2) != PACKET:
        raise AssertionError("wrong packet")
    return mode, wire, first, failure


def corridor(active):
    base, width = (RISE, 30) if active else (FLAT, 32)
    start = width, {base, base | 1 << (width-1)}
    steps = [start]
    for u in range(30 if active else 19):
        steps.append(successor(4+u, steps[-1]))
    return steps


def emit():
    for active, name, path in [(True, "rise", "lowerBit"), (False, "flat", "upperBit")]:
        initial, *steps = corridor(active)
        print(f"def {name} : Stage := " + stage(initial))
        print(f"def {name}Path : List Stage :=\n  [" + ",\n   ".join(map(stage, steps)) +
              f"] ++ Coupler.{path}Path.drop {len(steps)}\n")


if __name__ == "__main__":
    emit()
