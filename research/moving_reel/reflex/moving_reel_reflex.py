"""Two X tests, with a generated first selection driving the second gate."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.moving_reel.needle.moving_reel_needle import frames as needle_frames, word
from research.moving_reel.nine.moving_reel_nine import encode, pair
from research.moving_reel.reed.moving_reel_reed import frame
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State, validate


EXAMPLE = (("decX", 1, 2), ("decX", 3, 4), ("decX", 5, 6),
           ("incY", 0), ("halt",), ("incX", 0), ("incX", 1))
MARK = f"{0x555554:023b}"[::-1]


def exits(program, label):
    op, *branches = program[label]
    if op != "decX":
        raise ValueError("the entry and both its exits must test X")
    return branches


def expand(program, g):
    if g == 0:
        return [0]
    if g == 1:
        return [1]*4
    n, z = exits(program, g-2)
    a, b = exits(program, n)
    c, d = exits(program, z)
    return [2+a, 2+c, 2+b, 2+d]


def frames(program, v):
    archive = [x for g in v for x in (None, g, None, None)]+[None]*4
    return archive+[x for g in v for x in expand(program, g)]


def install(slots, *, full=False):
    traces = [pair(0x1ed3fffffbeeed3da7b4 | (b << 32) | (c << 36) | (u << 42),
                   0x1080000000010821042, 77) for b, c, u in slots]
    lo = -17-2464*len(slots) if full else -120-77*len(slots)
    west = encode(traces, lo)
    assert all(west[j] == bit(246+j) for j in range(-17, 6))
    right = "".join(str(bit(263+j)) for j in range(143))
    return Row(west.data+"01010100011", lo, west.left, right)


def orbit(slots, backend="auto", *, full=False, edit=False):
    row = install(slots, full=full)
    windows = [(t, -17, 25) for t in range(77*len(slots)+78)]
    name, v = sample(row, windows, backend)
    dates = [t for t, s in enumerate(v) if s[:23] == MARK]
    assert dates == [77*i+44 for i in range(len(slots))]
    raw = [(int(v[t-12][22]), int(v[t-8][22]), int(v[t-2][22])) for t in dates]
    assert raw == slots
    early = "".join(v[t-3][23] for t in dates)
    late = "".join(v[t][23] for t in dates)
    assert early == "".join(str(int(b and not c)) for b, c, _ in slots)
    assert all(v[t-2][24] != v[t-3][23] for t in dates)
    assert late == "".join(b if not u else "0" for b, (_, _, u) in zip(early, raw))
    hits = {t for t in dates if v[t][23] == "1"}
    alarms = tuple(sorted(t for t in hits if t+77 in hits))
    if edit:
        # A separate diagnostic run changes only the selected bit at site 6.
        t = alarms[0] if alarms else min(hits)
        _, altered = sample(row, windows, backend, flip=(t-3, 6))
        assert altered[t][23] == "0"
        assert [j for j, s in enumerate(altered) if s[:23] == MARK] == dates
        assert {j for j in dates if altered[j][23] == "1"} == hits-{t}
    return name, early, late, alarms


class Pass(NamedTuple):
    backend: str
    frames: int
    ticks: int
    intermediate: tuple[int, ...]
    result: tuple[int, ...]
    alarms: tuple[int, ...]


def replay(program, s, backend="auto", *, full=False, edit=False):
    validate(program, s)
    seq = frames(program, word(s))
    stride = len(frame(program, None))
    slots = [(int(b), i % 2, (i//2) % 2)
             for i, g in enumerate(seq) for b in frame(program, g)]
    name, early, late, alarms = orbit(slots, backend, full=full, edit=edit)

    def read(bits):
        return tuple(int(bits[i+5:i+stride:2][::-1], 2) for i in range(0, len(bits), stride)
                     if bits[i+3] == "1")

    first, second = read(early), read(late)
    mid = s.step(program)
    v = word(mid)
    assert first == tuple(needle_frames(program, v)[2*len(v)+2:-2])
    after = mid.step(program)
    assert second == word(after)
    assert len(alarms) == int(program[after.pc][0] == "halt")
    return Pass(name, len(seq), 77*len(slots), first, second, alarms)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(EXAMPLE, State(0, args.x, args.y), full=args.full, edit=args.edit))
