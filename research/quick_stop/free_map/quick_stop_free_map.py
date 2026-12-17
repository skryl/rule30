"""Classify ten sites of the primed oscillator under arbitrary eastern continuations."""
from research import REPO_ROOT
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from pathlib import Path

from research.quick_stop.overview.quick_stop import cover, pack, tick
from research.quick_stop.free.quick_stop_free import ARMED, choose, install, verify
from research.general.orbits.orbits import sample

COLD = 682
SLOW = 960
NEUTRAL = sorted(cover(False)[0][1])


def key(i):
    if not 0 <= i < 1024:
        raise ValueError("expected a ten-bit profile")
    return ARMED | i << 20


def fill(i, y):
    return key(i) | y << 30


def choice(z):
    return choose(z >> 20 & 127)


def next_bit(z, w, t, b):
    return tick(z | b << w, 0x7C3 >> (t % 11) & 1) % (1 << w)


def launch(z, cycles=9):
    for k in range(cycles+1):
        d = choice(z)
        if d:
            return k, d, None
        lo = z % (1 << 35)
        if lo in NEUTRAL:
            return k, 0, NEUTRAL.index(lo)
        for t in range(11):
            z = tick(z, 0x7C3 >> t & 1)
    return None


def _cover(initial, width):
    states = {(z, width) for z in initial}
    levels = [states]
    for t in range(11):
        states = {(next_bit(z, w, t, b), w) for z, w in states for b in (0, 1)}
        levels.append(states)
    return levels


@lru_cache(None)
def forced():
    """Miss at the first boundary and unavoidable short trigger at the next."""
    indexes = []
    for i in range(1024):
        if not choice(key(i)):
            states = _cover({fill(i, 0), fill(i, 1)}, 31)[-1]
            if all(choice(z) == 2 for z, w in states):
                indexes.append(i)
    return tuple(indexes)


def kind(i):
    d = choice(key(i))
    if i == COLD:
        return "quiet"
    if d:
        return str(11*d+10)
    if i in forced():
        return "43"
    return "switch"


@lru_cache(None)
def pair(i):
    """Choose a short positive and a permanent negative with one bit changed."""
    if kind(i) != "switch":
        raise ValueError("outcome is fixed")
    found = None
    trials = []
    for y in range(1 << 14):
        trials.append(launch(fill(i, y)))
        for j in range(y.bit_length()):
            if not (y >> j & 1):
                continue
            p, q = y, y ^ (1 << j)
            if trials[p] is None or trials[q] is None:
                continue
            if not trials[p][1]:
                p, q = q, p
            k, d, _ = trials[p]
            n, g, tag = trials[q]
            if d == 2 and k <= 7 and not g:
                score = 100*max(k, n)+k+n
                if found is None or score < found[0]:
                    found = (score, (p, q, k, n, tag, j))
        if found and y >= 100:
            return found[1]
    raise AssertionError(i)


@lru_cache(None)
def _safe(t, z, w):
    if t % 11 == 0 and (z % (1 << 20) != ARMED or choice(z)):
        return False
    if t == 66:
        return True
    if w > 26+66-t:
        r = 26+66-t
        return _safe(t, z % (1 << r), r)
    return all(_safe(t+1, next_bit(z, w, t, b), w) for b in (0, 1))


def shrink(t, z, w):
    assert _safe(t, z, w)
    while w > 26 and _safe(t, z % (1 << (w-1)), w-1):
        w -= 1
        z %= 1 << w
    return z, w


def certificates():
    """Regenerate the three families of variable-width covers."""
    cold = _cover({fill(COLD, y) for y in range(32)}, 35)
    assert all(z in NEUTRAL for z, _ in cold[-1])
    second = _cover({fill(i, y) for i in forced() for y in (0, 1)}, 31)
    assert all(choice(z) == 2 for z, _ in second[-1])
    states = {shrink(0, fill(SLOW, j), 39) for j in range(512)}
    slow = [states]
    for t in range(66):
        states = {shrink(t+1, next_bit(z, w, t, b), w)
                  for z, w in states for b in (0, 1)}
        slow.append(states)
    return cold, second, slow


def record(levels, shorten=False):
    for t, level in enumerate(levels):
        states = sorted(level)
        values = pack(45, (z+(w << 39) for z, w in states))
        routes = 0
        if t+1 < len(levels):
            lookup = {p: j for j, p in enumerate(sorted(levels[t+1]))}
            dst = next(iter(levels[t+1]))[1]

            def address(z, w, b):
                v = next_bit(z, w, t, b)
                return lookup[shrink(t+1, v, w) if shorten else (v % (1 << dst), dst)]
            routes = pack(9, (address(z, w, b) for z, w in states for b in (0, 1)))
        yield len(states), values, routes


def _record_entry(i):
    if kind(i) != "switch":
        return 0
    p, q, k, n, tag, j = pair(i)
    assert p ^ q == 1 << j
    return p | j << 14 | k << 18 | n << 21 | tag << 25


def _address(w, first, i):
    table = {v: j for j, v in enumerate(sorted(first))}
    return pack(7, (table[shrink(0, fill(i, k), w) if w == 39 else (fill(i, k), w)]
                    for k in range(1 << (w-30))))


def validate():
    """Regenerate the packed proof data and compare the Lean sources."""
    folder = REPO_ROOT.joinpath("Rule30")
    proof = (folder / "QuickStopFreeMapLayers.lean").read_text()
    book = (folder / "QuickStopFreeMapBook.lean").read_text()
    reader = (folder / "QuickStopFreeMapWindow.lean").read_text()
    cold, second, slow = certificates()
    window = _cover({key(i) for i in range(512) if not choice(key(i))}, 29)
    for source, name, levels in ((proof, "cold", cold), (proof, "second", second),
                                 (proof, "slow", slow), (reader, "window", window)):
        lines = [f"def {name} : Nat → Cover"]
        for t, (n, values, routes) in enumerate(record(levels, name == "slow")):
            lines.append(f"  | {t} => ⟨{n},0x{values:x},0x{routes:x}⟩")
        assert "\n".join(lines) in source
    assert f"(0x{sum(1 << i for i in forced()):x}:Nat)" in proof
    assert f" 682 5 0x{_address(35, cold[0], COLD):x} " in proof
    assert f" 960 9 0x{_address(39, slow[0], SLOW):x} " in proof
    codes = sum(_address(31, second[0], i) << (14*i) for i in forced())
    assert f"(0x{codes:x} >>> (14*i))" in proof
    captured = pack(7, (NEUTRAL.index(z) for z, w in sorted(cold[-1])))
    assert f"(0x{captured:x} >>> (7*i.val))" in proof
    cells = {z: j for j, (z, w) in enumerate(sorted(window[0]))}
    lookup = pack(9, (cells.get(key(i), 0) for i in range(512)))
    assert f"(0x{lookup:x} >>> (9*i))" in reader
    pairs = pack(30, (_record_entry(i) for i in range(1024)))
    assert f"(0x{pairs:x} >>> (30*i))" in book
    return tuple(sum(map(len, s)) for s in (cold, second, slow, window))


def monitor(rows):
    """Compare the two external sampled tests against an exact finite run."""
    trials = rows[::11]
    fixed = None
    small = None
    initial = int(rows[0][21:31][::-1], 2)
    for k, row in enumerate(trials):
        profile = int(row[21:31][::-1], 2)
        if fixed is None and kind(profile) != "switch":
            name = kind(profile)
            fixed = (k, None if name == "quiet" else 11*k+int(name))
        if k and not choice(key(initial)) and row[22:26] in ("1100", "0110", "0111"):
            small = 11*k+32
            break
        if choice(key(profile)):
            break
    return fixed, small


def replay(i, y, backend="auto"):
    if y < 0:
        raise ValueError("expected a nonnegative suffix")
    x = install(fill(i, y))
    engine, rows = sample(x, [(t, 0, 36) for t in range(187)], backend)
    r = verify(engine, rows)
    fixed, small = monitor(rows)
    if r.stop is not None:
        assert fixed is not None and fixed[1] == r.stop
        if not choice(key(i)):
            assert small == r.stop
    if r.stop is None and int(rows[-11][1:][::-1], 2) in NEUTRAL:
        return "permanent waiting"
    return r.stop if r.stop is not None else "undetermined in this window"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("profile", nargs="?", type=int)
    parser.add_argument("--suffix", type=lambda s: int(s, 0))
    parser.add_argument("--validate", action="store_true")
    args = parser.parse_args()
    if args.validate:
        print("verified states", validate())
    if args.profile is None:
        print(Counter(kind(i) for i in range(1024)))
        return
    i = args.profile
    print(i, kind(i))
    if args.suffix is not None:
        print(args.suffix, replay(i, args.suffix))
    elif kind(i) == "switch":
        p, q, _, _, _, j = pair(i)
        print("changed site", 31+j)
        print(p, replay(i, p))
        print(q, replay(i, q))
    else:
        print(0, replay(i, 0))


if __name__ == "__main__":
    main()
