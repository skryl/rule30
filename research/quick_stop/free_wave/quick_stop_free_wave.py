"""The two surviving first-issue operands after three missed trials."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import SEED, pack
from research.quick_stop.free.quick_stop_free import ARMED, LATE, install, verify
from research.quick_stop.free_lead.quick_stop_free_lead import monitor
from research.quick_stop.free_map.quick_stop_free_map import choice, next_bit
from research.quick_stop.free_ten.quick_stop_free_ten import hit, replay as compare

MISS = (2, 10, 15, 23, 34, 42, 49, 55, 63, 74, 79, 87, 97, 98, 106, 111, 113, 119, 127)
HOT = (39, 125)


@lru_cache(None)
def _end(t, z, w):
    if hit(t, z):
        return frozenset((t,))
    if t == 66:
        return frozenset((-1,))
    return _end(t+1, next_bit(z, w, t, 0), w) | _end(t+1, next_bit(z, w, t, 1), w)


@lru_cache(None)
def _bit(t, z, w):
    if t == 9:
        return frozenset((z >> 19 & 1,))
    return _bit(t+1, next_bit(z, w, t, 0), w) | _bit(t+1, next_bit(z, w, t, 1), w)


@lru_cache(None)
def _safe(t, z, w):
    if t == 22 and choice(z):
        return _end(0, z ^ 512, w) <= {44, 66}
    if t == 33:
        u = z >> 20 & 127
        if choice(z):
            return u in HOT and _bit(0, z, w) == {int(u == 125)} and (
                _end(0, z ^ 512, w) == {66 if u == 39 else 44})
        return u in MISS
    if t % 11 == 0 and choice(z):
        return True
    return all(_safe(t+1, next_bit(z, w, t, b), w) for b in (0, 1))


def _start(z=ARMED, w=20):
    if w >= 27 and _safe(0, z, w):
        if not choice(z):
            yield z, w
        return
    assert w < 33
    for b in (0, 1):
        yield from _start(z | b << w, w+1)


def _trim(t, z, w, limit, accept):
    assert accept(t, z, w)
    while w > limit and accept(t, z % (1 << (w-1)), w-1):
        w -= 1
        z %= 1 << w
    return z, w


def _step(tag, t, z, w, b):
    if tag == -1:
        if t % 11 == 0 and choice(z):
            return None
        limit, accept = 27, _safe
    elif tag in (39, 125):
        limit = 20

        def accept(t, z, w):
            return _bit(t, z, w) == {int(tag == 125)}
    else:
        if hit(t, z):
            return None
        limit = 11

        def accept(t, z, w):
            return _end(t, z, w) <= ({tag} if tag else {44, 66})

    return _trim(t+1, next_bit(z, w, t, b), w, limit, accept)


def _path(tag, first, steps):
    states = set(first)
    path = [states]
    for t in range(steps):
        states = {_step(tag, t, z, w, b) for z, w in states for b in (0, 1)} - {None}
        path.append(states)
    return path


@lru_cache(None)
def covers():
    main = _path(-1, _start(), 33)
    result = {-1: main}
    for tag in (0, 44, 66, 39, 125):
        high = (39 if tag in (39, 66) else 125)
        src = {(z, w) for z, w in main[22 if tag == 0 else 33]
               if choice(z) and (tag == 0 or z >> 20 & 127 == high)}
        if tag not in HOT:
            src = {(z ^ 512, w) for z, w in src}
        result[tag] = _path(tag, src, 9 if tag in HOT else tag or 66)
    return result


def records(tag):
    levels = covers()[tag]
    for t, states in enumerate(levels):
        data = pack(45, (z | w << 39 for z, w in sorted(states)))
        route = 0
        if t+1 < len(levels):
            lookup = {v: i for i, v in enumerate(sorted(levels[t+1]))}
            lookup[None] = 0
            route = pack(10 if tag == -1 else 9,
                         (lookup[_step(tag, t, z, w, b)] for z, w in sorted(states) for b in (0, 1)))
        yield len(states), data, route


def entrance():
    root = covers()[-1][0]
    lookup = {}
    for j, (z, w) in enumerate(sorted(root)):
        for v in range(1 << (33-w)):
            lookup[(z | v << w) >> 20] = j
    return pack(11, (lookup.get(i, 0) for i in range(8192)))


def target(tag):
    result = covers()
    layer = result[-1][22 if tag == 0 else 33]
    lookup = {row: j for j, row in enumerate(sorted(result[tag][0]))}
    return pack(6, (lookup.get((z if tag in HOT else z ^ 512, w), 0)
                    for z, w in sorted(layer)))


def validate():
    """Cross-check all six finite covers against the Lean certificate."""
    folder = REPO_ROOT.joinpath("Rule30")
    initial = (folder / "QuickStopFreeWaveTable.lean").read_text()
    routes = (folder / "QuickStopFreeWaveRoute.lean").read_text()
    assert f"(0x{entrance():x} >>> (11*i))" in initial
    assert f"(0x{sum(1 << i for i in MISS):x}:Nat).testBit u" in routes
    sizes = []
    for tag in (-1, 0, 44, 66, 39, 125):
        total = 0
        lines = []
        for t, (n, data, links) in enumerate(records(tag)):
            label = str(t) if tag == -1 else f"{tag}, {t}"
            lines.append(f"  | {label} => ⟨{n},0x{data:x},0x{links:x}⟩")
            total += n
        assert "\n".join(lines) in (initial if tag == -1 else routes)
        if tag != -1:
            assert f"  | {tag}, i => (0x{target(tag):x} >>> (6*i))%64" in routes
        sizes.append(total)
    _bit.cache_clear()
    _end.cache_clear()
    _safe.cache_clear()
    return tuple(sizes)


@dataclass(frozen=True)
class Wave:
    launch: int | None
    operand: int | None
    warning: int | None
    bit: int | None
    stop: int | None
    edited_stop: int | None


def replay(z=LATE, cycles=160, backend="auto"):
    """Classify an ordinary finite run and test the edit at its first issue."""
    if cycles < 4:
        raise ValueError("expected at least four trials")
    engine, rows = sample(install(z), [(t, 0, 28) for t in range(11*cycles)], backend)
    base = verify(engine, rows)
    k, u = base.launch, base.operand
    for j in range(3, cycles if k is None else k):
        assert int(rows[11*j][21:28][::-1], 2) in MISS
    if k is None:
        return Wave(None, None, None, None, None, None)
    if k < 2:
        raise ValueError("the first two trials must miss")
    assert u in (7, 29, 39, 45, 93, 125)
    cut = 11*k
    word, lead, start = monitor(rows)
    assert (word, lead, start) == ("11100", cut+5, cut+32)
    comparison = compare(z, k, backend)
    assert comparison.edited_stop-cut in (54, 76)
    bit = int(rows[cut+9][20])
    if k >= 3:
        assert u in HOT
        assert bit == int(u == 125)
        assert comparison.edited_stop == cut+(54 if bit else 76)
    return Wave(k, u, lead, bit, base.stop, comparison.edited_stop)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=lambda s: int(s, 0), default=LATE)
    parser.add_argument("--cycles", type=int, default=160)
    parser.add_argument("--pair", action="store_true")
    parser.add_argument("--neutral", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--validate", action="store_true")
    args = parser.parse_args()
    if args.validate:
        print("Cover sizes", validate())
    seeds = (0x37FA5A8E, 0x3FFA5A8E) if args.pair else (SEED if args.neutral else args.seed,)
    for z in seeds:
        print(hex(z), replay(z, args.cycles, args.backend))


if __name__ == "__main__":
    main()
