"""Finite certificate and ordinary samples for the earliest Canal transfer."""
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET

FACE = 0x1aa38


def table():
    n, states = 18, {FACE, FACE + 2**17}
    rows = []
    for t in range(69):
        fixed = n-6
        prefix = min(states) % (1 << fixed)
        assert all(x % (1 << fixed) == prefix for x in states)
        tail = ",".join(map(str, sorted(x >> fixed for x in states)))
        rows.append(f"⟨{fixed},{prefix:#x},[{tail}]⟩")
        if t == 68:
            break
        c = CLOCK >> ((8+t) % 13) & 1
        assert c or all(x % 2 == 0 for x in states)
        s = {((2*y+c) ^ (y | y >> 1)) % (1 << n)
             for z in states for y in (z, z+(1 << n))}
        changes = 0
        bit = min(s)
        for y in s:
            changes |= bit ^ y
        if changes:
            n = min(n, max(6, (changes & -changes).bit_length()+2))
        states = {y % (1 << n) for y in s}
    return (f"def origin : Stage := {rows[0]}\n"
            "def path : List Stage :=\n  ["+",\n   ".join(rows[1:])+"]\n")


def arrivals(seed=PACKET, phase=11, count=4, limit=545, backend="auto"):
    wall = "".join(str(v >> phase & 1) for v in COLUMNS)
    row = Row(f"{seed:b}"[::-1], 1, wall)
    windows = [(t, -41*i, 2) for t in range(limit+1) for i in range(count+1)]
    mode, samples = sample(row, windows, backend)
    return mode, [next((t for t, s in enumerate(samples[i::count+1]) if s == "01"), None)
                  for i in range(count+1)]


if __name__ == "__main__":
    print(table())
    print(arrivals())
