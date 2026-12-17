"""At every eligible boundary invert just site 10 on a separate run."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY, SEED, pack
from research.quick_stop.free.quick_stop_free import HITS, LATE, choose, install, verify
from research.quick_stop.free_map.quick_stop_free_map import choice, key, next_bit, record


def layers(short):
    states = {(key(i) ^ 512, 26) for i in range(64)
              if (choice(key(i)) == 2) == short}
    levels = [states]
    for t in range(22):
        d = min(26, 32-t)
        states = {(next_bit(z, w, t, b) % (1 << d), d)
                  for z, w in states for b in (0, 1)}
        levels.append(states)
    for k, v in enumerate((2, 20, 2 if short else 18)):
        assert {z >> 6 & 31 for z, _ in levels[11*k]} == {v}
    return levels


def address(short):
    indexes = {z: i for i, (z, w) in enumerate(sorted(layers(short)[0]))}
    return pack(7, (indexes.get(key(i) ^ 512, 0) for i in range(64)))


def hit(t, z):
    return t % 11 == 0 and z >> 6 & 31 in HITS


@lru_cache(None)
def _safe(t, z, w):
    if hit(t, z):
        return t in (44, 66, 88)
    if t == 88:
        return False
    return all(_safe(t+1, next_bit(z, w, t, b), w) for b in (0, 1))


def _smaller(t, z, w):
    assert _safe(t, z, w)
    while w > 11 and _safe(t, z % (1 << (w-1)), w-1):
        w -= 1
        z %= 1 << w
    return z, w


def course():
    """Stop propagating each state once the next five-cell trial succeeds."""
    states = layers(True)[0]
    path = [states]
    for t in range(88):
        states = {_smaller(t+1, next_bit(z, w, t, b), w)
                  for z, w in states if not hit(t, z) for b in (0, 1)}
        path.append(states)
    return path


def records():
    path = course()
    for t, states in enumerate(path):
        values = pack(45, (z | w << 39 for z, w in sorted(states)))
        routes = 0
        if t < 88:
            lookup = {v: j for j, v in enumerate(sorted(path[t+1]))}
            routes = pack(9, (0 if hit(t, z) else lookup[_smaller(t+1, next_bit(z, w, t, b), w)]
                              for z, w in sorted(states) for b in (0, 1)))
        yield len(states), values, routes


def validate():
    source = (REPO_ROOT.joinpath("Rule30") / "QuickStopFreeTenTable.lean").read_text()
    sizes = []
    for short in (False, True):
        levels = layers(short)
        sizes.append(sum(map(len, levels)))
        for t, (n, values, routes) in enumerate(record(levels)):
            line = f"  | {str(short).lower()}, {t} => ⟨{n},0x{values:x},0x{routes:x}⟩"
            assert line in source
        assert f"0x{address(short):x}" in source
    bounds = (REPO_ROOT.joinpath("Rule30") / "QuickStopFreeTenBounds.lean").read_text()
    total = 0
    for t, (n, values, routes) in enumerate(records()):
        assert f"  | {t} => ⟨{n},0x{values:x},0x{routes:x}⟩" in bounds
        total += n
    return tuple(sizes + [total])


@dataclass(frozen=True)
class Comparison:
    trial: int
    operand: int
    first_difference: int
    ordinary_bit: int
    edited_bit: int
    edited_stop: int


def replay(z=LATE, k=123, backend="auto"):
    """Run two full cones. Apply one diagnostic edit before sampling trial k."""
    if k < 0:
        raise ValueError("expected a nonnegative trial")
    x = install(z)
    cut = 11*k
    windows = [(t, 0, 28) for t in range(cut+154)]
    engine, rows = sample(x, windows, backend)
    base = verify(engine, rows)
    if base.launch is not None and base.launch < k:
        raise ValueError(f"trial {base.launch} already issued a signal")
    _, alt = sample(x, windows, backend, flip=(cut, 10))
    # The orbit sampler reports its row just before changing the given cell.
    assert rows[:cut+1] == alt[:cut+1]
    alt[cut] = rows[cut][:10] + str(1-int(rows[cut][10])) + rows[cut][11:]
    operand = int(rows[cut][21:28][::-1], 2)
    quick = int(choose(operand) == 2)
    low = [int(alt[cut+t][7:12][::-1], 2) for t in (0, 11, 22)]
    assert low == [2, 20, 2 if quick else 18]
    a, b = ("".join(row[3] for row in v) for v in (rows, alt))
    t = cut+32
    assert a[:t] == b[:t]
    assert (int(a[t]), int(b[t])) == (quick, 1-quick)
    stop = next(j for j, d in enumerate(b) if d != EARLY[j % 11])
    assert stop-cut in ((54, 76, 98) if quick else (32,))
    assert [j for j in range(4, len(b)) if b[j-4:j+1] == "11101"] == [stop]
    assert [j for j, v in enumerate(alt) if v[:5] == "11011"] == [stop]
    assert all(b[j:j+34] != b[j+11:j+45] for j in range(stop, len(b)-44))
    return Comparison(k, operand, t, int(a[t]), int(b[t]), stop)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=lambda s: int(s, 0), default=LATE)
    parser.add_argument("--neutral", action="store_true")
    parser.add_argument("--trial", type=int, default=123)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--validate", action="store_true")
    args = parser.parse_args()
    if args.validate:
        print("Cover sizes", validate())
    print(replay(SEED if args.neutral else args.seed, args.trial, args.backend))


if __name__ == "__main__":
    main()
