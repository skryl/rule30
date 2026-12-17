"""Site 26 varies during every long wait of the site 3 oscillator."""
from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import SEED, pack, tick
from research.quick_stop.free.quick_stop_free import choose, install, operands, verify
from research.quick_stop.free_wave.quick_stop_free_wave import HOT, MISS


def menus(bit):
    """One seven-site menu per phase with an arbitrary site 28 each tick."""
    states = {z for z in MISS if z >> 5 & 1 == bit}
    for t in range(11):
        yield sorted(states)
        states = {tick(z | h << 7, 0x66F >> t & 1) & 127
                  for z in states for h in (0, 1)}


@lru_cache(None)
def even(n, j):
    """Addresses with a zero at index j among the n address bits."""
    step = 1 << j
    tiling = ((1 << (1 << n))-1) // ((1 << (2*step))-1)
    return tiling * ((1 << step)-1)


def pull(mask, n, west):
    """Upper windows with an accepted successor for some eastern bit."""
    size = 1 << n
    mask |= mask << size
    mask |= mask << (2*size)
    for j in reversed(range(n)):
        step = 1 << j
        fixed = even(n+2, j+1) & even(n+2, j+2)
        swap = even(n+2, j) & ~fixed
        mask = (mask & fixed) | ((mask & swap) << step) | ((mask >> step) & swap)
    mask |= mask >> (2*size)
    mask >>= west
    for j in range(n+1):
        if j:
            mask |= mask >> (1 << (j-1))
        mask &= even(n+1, j)
    return mask


def checkpoints(bit):
    """At each step retain all addresses from which the run can continue."""
    n, rounds = (11, 10) if bit else (13, 13)
    size = 1 << n
    phases = list(menus(bit))
    states = {z: (1 << size)-1 for z in phases[0]}
    yield pack(size, states.values())
    for _ in range(rounds):
        for t in reversed(range(11)):
            new = {}
            for z in phases[t]:
                c = 0x66F >> t & 1
                left = tick(z, c) & 127
                right = tick(z | 128, c) & 127
                p = pull(states.get(left, 0), n, z >> 6)
                q = pull(states.get(right, 0), n, z >> 6)
                new[z] = (p & even(n, 0)) | (q & (even(n, 0) << 1))
            states = new
        yield pack(size, states.values())


def validate():
    """Rebuild the Lean menus and intermediate masks and check extinction."""
    root = REPO_ROOT / "Rule30"
    table = (root / "QuickStopFreeFreshMask.lean").read_text()
    count = (root / "QuickStopFreeFreshCount.lean").read_text()
    assert all(choose(z ^ 32) == choose(z) for z in MISS+HOT)
    result = []
    for bit in (False, True):
        for t, words in enumerate(menus(bit)):
            slots = {z: i+1 for i, z in enumerate(words)}
            idx = pack(7, (slots.get(i, 0) for i in range(128)))
            text = f"⟨{len(words)},{hex(pack(7, words))},{hex(idx)}⟩"
            assert f"| {str(bit).lower()}, {t} => {text}" in table
        rows = tuple(checkpoints(bit))
        assert not rows[-1] and rows[-2]
        label = "high" if bit else "low"
        for k in ((5,) if bit else (4, 8)):
            assert f"def {label}Cut{k} : Nat := {hex(rows[k])}" in count
        result.append(tuple(row.bit_count() for row in rows))
    return tuple(result)


def board(a, b):
    """Literal site 26 is 1-a and site 253 is b. Higher sites start blank past 337."""
    z = SEED
    for t in range(308):
        z = tick(z, 0x7C3 >> (t % 11) & 1)
    return z ^ (int(a) << 25) ^ (int(b) << 252)


def replay(a, b, *, contact=False, backend="auto"):
    """Check either the autonomous gate or the separate later intervention."""
    if contact:
        z = SEED ^ (int(b) << 513)
        flip = (308, 26) if a else None
    else:
        z = board(a, b)
        flip = None
    windows = [(t, 0, 28) for t in range(11*160)]
    engine, rows = sample(install(z), windows, backend, flip=flip)
    if flip:
        # The sampling API returns the row just before the intervention.
        row = rows[308]
        assert row[26] == "1"
        rows[308] = row[:26] + "0" + row[27:]
    out = verify(engine, rows)
    values = list(operands(rows))
    assert values[28 if contact else 0] == (10 if a else 42)
    start = 31 if flip else 3
    end = out.launch if out.launch is not None else len(values)
    bits = [z >> 5 & 1 for z in values[start:end]]
    assert all(not all(bits[i:i+11]) for i in range(len(bits)-10))
    assert all(any(bits[i:i+14]) for i in range(len(bits)-13))
    if a and b:
        assert out.launch == (141 if contact else 114)
        assert out.operand == 125 and out.stop == (1583 if contact else 1286)
    else:
        assert out.stop is None
    return out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--validate", action="store_true")
    parser.add_argument("--contact", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.validate:
        low, high = validate()
        print("Low survivors", low)
        print("High survivors", high)
    for a, b in product((0, 1), repeat=2):
        print(a, b, replay(a, b, contact=args.contact, backend=args.backend))


if __name__ == "__main__":
    main()
