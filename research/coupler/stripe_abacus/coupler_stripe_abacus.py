"""Replay a moving phase-register addition in ordinary Rule 30."""

from functools import lru_cache

from research.coupler.stripe_halo.coupler_stripe_halo import history
from research.general.rule30.rule30 import Row

TAPS = (3, 8, 29, 400)
RESTORE = (36, 53, 40, 38, 39, 44, 35, 45)
TAGS = ("111", "101", "000", "010", "110", "001", "011", "100")


@lru_cache(None)
def register(width):
    """Generate the initial operand codebook by iterating the single seed."""
    if width not in (3, 4):
        raise ValueError("this finite replay covers widths 3 and 4")
    bound = max(112, TAPS[width-1])
    mask = (1 << (bound+1))-1
    epoch = 192+8*(TAPS[width-1]-1)*(1 << (width-1))

    def advance(x):
        return ((x << 2) ^ ((x << 1) | x)) & mask

    seed = 1
    for _ in range(epoch):
        seed = advance(seed)
    phases = []
    for _ in range(1 << width):
        phases.append(format(seed, f"0{bound+1}b")[::-1])
        seed = advance(seed)
    if int(phases[0][::-1], 2) != seed:
        raise AssertionError("phase code did not close")
    inverse = {"".join(p[k] for k in TAPS[:width]): v
               for v, p in enumerate(phases)}
    if len(inverse) != len(phases):
        raise AssertionError("failed to distinguish the input phases")
    return tuple(phases), inverse


def install(a, b, width):
    if min(a, b) < 0:
        raise ValueError("negative operand")
    phases, _ = register(width)
    phase = phases[a % len(phases)]
    origin = 2*b+3+b%2
    west = str(b%2) + "0"*(origin-2)
    edge = len(west)+len(phase)+1
    # Flip the alternating background once at the edge.
    return Row(west+phase+str(edge%2), start=1, left="10",
               right="10" if edge%2 else "01")


def decode(cells, width):
    """Use the restored row cut at the collision anchor. No timings or operands."""
    phases, inverse = register(width)
    raw = "".join(cells[j] for j in (18, 29, 34))
    r = TAGS.index(raw)
    elapsed = RESTORE[r]
    template = phases[(r+elapsed) % len(phases)]
    low = "".join(template[k] for k in TAPS[:3])
    high = "".join(cells[3-elapsed+k] for k in TAPS[3:width])
    return (inverse[low+high]-elapsed) % len(phases)


def observe(rows, width):
    """Locate the contact and repair events from raw cells alone."""
    t = next(t for t, cells in enumerate(rows) if cells[t+4] == "1")
    front = t+t%2
    local = [cells[front:] for cells in rows[t:]]
    first = next(j for j, s in enumerate(local) if s[1:3] == "01")
    second = next(j for j, s in enumerate(local[first:]) if s[3:5] == "01")
    restored = next(j for j, s in enumerate(local) if s.startswith("10"*8+"1"))
    value = decode(local[restored], width)
    return t, first, int(local[first][7]), second, restored, value


def replay(a, b, width=4, backend="auto"):
    field = install(a, b, width)
    engine, rows, ends = history(field, b+53, backend)
    answer = observe(rows, width)
    phases, _ = register(width)
    raw = (a+b) % len(phases)
    expected = (b, 4+4*(raw%2), 1-raw//2%2, 9-4*(raw//2%2),
                RESTORE[raw%8], raw)
    if answer != expected:
        raise AssertionError(("timing or readout", a, b, answer, expected))

    front = b+b%2
    gap = len(field.data)-2-b%2
    for delta in (0, 4):
        l, r = ends[b+delta]
        if (r-l == gap+delta) != (delta == 0 or raw%2 == 1):
            raise AssertionError(("spacing", a, b, delta, l, r))
    for delta in range(54):
        expected = phases[(raw+delta) % len(phases)]
        origin = front+3-delta
        if rows[b+delta][origin+104:origin+len(expected)] != expected[104:]:
            raise AssertionError(("lost retained interval", a, b, delta))
    return engine, answer


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("distance", type=int, nargs="?", default=16)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a in range(16):
        name, (b, first, pin, second, eighth, result) = replay(
            a, args.distance, 4, args.backend)
        print(f"{name}  a={a}  b={b}  repairs={first},{second}"
              f"  pin={pin}  restore={eighth}  sum mod 16={result}")
