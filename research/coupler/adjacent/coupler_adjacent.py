"""Two adjacent literal taps and a packet after 87 ordinary ticks."""
from research.coupler.climb.coupler_climb import stage, successor
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET

BASE = 0x7ECAF4DA


def key(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two input bits")
    return BASE | a << 33 | (1-b) << 32


def replay(a, b, tail="", backend="auto"):
    row = Row(f"{key(a,b):034b}"[::-1]+tail, 1, wall(2))
    mode, rows = sample(row, [(t, 0, 17) for t in range(223)], backend)
    t = next((i for i, r in enumerate(rows) if r.startswith("01")), None)
    failure = next((i for i in range(13, len(rows)) if rows[i][0] != rows[i-13][0]), None)
    if t is not None and int(rows[t][1:][::-1], 2) != PACKET:
        raise AssertionError("noncanonical packet")
    return mode, t, failure


def emit():
    for a, b, name, length in [(1, 1, "rest", 34), (1, 0, "top", 30),
                               (0, 1, "bottom", 31), (0, 0, "both", 31)]:
        base = key(a, b)
        if a and b:
            current = 34, {base}
            tail = "Coupler.upperBitPath"
        else:
            current = 35, {base, base | 1 << 34}
            tail = "Nand.risePath"
        print(f"def {name} : Stage := " + stage(current))
        items = []
        for t in range(length-1):
            current = successor(2+t, current)
            items.append(stage(current))
        print(f"def {name}Path : List Stage :=\n  [" + ",\n   ".join(items) +
              f"] ++ {tail}.drop {length-16}\n")


if __name__ == "__main__":
    emit()
