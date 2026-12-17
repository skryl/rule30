"""Exact exclusion of padding for the compiled eight-rule Track source.

Use one bisection to find a quarter-XOR transition and another to
move that boundary. Neither search uses the tape or the halting date.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.track.singleton.track_singleton import Position, SCALE, tip, visits
from research.watch_head_canal.solo.watch_head_canal_solo import walk
from research.watch_head_canal.solo_tandem.watch_head_canal_solo_tandem import install
from research.watch_head_canal.solo_trident.watch_head_canal_solo_trident import configure


def bisect(f, order):
    if order < 0 or f(0) or not f(1 << order):
        raise ValueError("need a false start and true endpoint")
    i = 0
    for j in reversed(range(order)):
        m = i+(1 << j)
        if not f(m):
            i = m
    assert not f(i) and f(i+1)
    return i


def seek(read, order, depth):
    """Return phase and requested second bit. First bit must be zero."""
    if not 0 <= depth <= order:
        raise ValueError("invalid fraction of quarter period")
    d = 1 << order
    a = d >> depth

    def bit(t):
        return read(t) & 1

    def cross(t):
        return bit(t) ^ bit(t+d)

    def edge(t):
        return cross(t), cross(t+1)

    def pair(t):
        return bit(t), bit(t+1)

    i = bisect(lambda t: cross(t) != cross(0), order)
    j = bisect(lambda n: edge(i+a*n) != edge(i), depth)
    t = i+a*j
    if pair(t+a) == pair(t+2*d):
        t += d
    if not bit(t):
        t += 2*d
    p = 1-bit(t+1)
    if t >= 5*d or pair(t+2*d) != (0, p) or any(
            pair(t+r) == (0, p) for r in (0, d, a)):
        raise ValueError("inconsistent half-period complement")
    return t, p


def commands(pattern, word, count):
    """Check the actual low fields for every calibration on this stream.

    The exact padding assertion uses the compiled-stream hypothesis.
    A stream without that hypothesis could end in a different phase.
    """
    for k, tape, r, _ in visits(pattern, word, count):
        pos = Position(k)
        depth = {2: 12, 4: 12, 6: 24}.get(k % 8, 0)
        d = 1 << (r-1)
        a = d >> depth
        expected = 0 < len(tape) == pos.layout[1] and bool(tip(tape))
        for turn in range(4):
            anchor = (4*SCALE+1+turn*pos.unit) << (3*k)
            offset = (pos.age(tape, turn)-anchor) % (4*d)
            if offset not in (0, a, d, 2*d):
                raise ValueError("outside the compiled padding classes")
            assert expected == (offset == 2*d)
        yield k, r, ("hit" if expected else "padding" if offset == a < d else "miss")


class Report(NamedTuple):
    engine: str
    tick: int
    expected: str
    observed: str
    alias: int
    alarm: int | None


def fixture(which, rank=4, depth=3, backend="auto"):
    """A reduced physical clock with the same four classes and one station."""
    if which not in ("zero", "quarter", "padding", "hit") or not 0 <= depth < rank:
        raise ValueError("choose a class and a depth below the positive rank")
    seed = 3 << (2 << rank)
    tap = (walk(seed, 1 << rank) ^ seed).bit_length()-1
    origin = seed >> tap
    d = 1 << (rank-1)
    a = d >> depth
    spot, p = seek(lambda i: walk(origin, i), rank-1, depth)
    tick = spot+4*d
    width, prefix = configure(p, 1)
    advance = {"zero": 0, "quarter": d, "padding": a, "hit": 2*d}[which]
    row, j = install(walk(origin, advance), tick, seed=prefix, width=width)
    alias = tick+(2*d-advance)+4*d
    end = max(tick+400+65*((j+width+30)//19+2), alias+1)
    probes = [(s, 0, 1) for s in range(end+1)]
    probes.extend((t, j+width+t-tick, 2) for s in (tick, alias) for t in (s, s+1))
    engine, raw = sample(row, sorted(probes), backend)
    clock = "".join(s for s in raw if len(s) == 1)
    pairs = "".join(s[0] for s in raw if len(s) == 2)
    expected = "0"+str(p)
    assert pairs[2:] == expected
    alarm = next((i for i in range(137, len(clock)) if clock[i] != clock[i-137]), None)
    assert (pairs[:2] == expected) == (alarm is not None) == (which == "hit")
    return Report(engine, tick, expected, pairs[:2], alias, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    args = parser.parse_args()
    for word in ("00000", "00100"):
        path = list(commands("00100", word, 300))
        print("Track word", word, [item for item in path if item[2] != "miss"])
    for kind in ("zero", "quarter", "padding", "hit"):
        print("Physical", kind, fixture(kind, backend=args.backend))
