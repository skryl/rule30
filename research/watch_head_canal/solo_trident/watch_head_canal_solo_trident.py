"""Three classes on two consecutive moving Rule 30 samples.

Symbolic ages check the real Track stream. A separate small physical
clock replays all eight truth masks with the native exact runner.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import bits
from research.track.singleton.track_singleton import Position, SCALE, tip, visits
from research.watch_head_canal.solo.watch_head_canal_solo import walk
from research.watch_head_canal.solo_tandem.watch_head_canal_solo_tandem import install
from research.watch_head_canal.solo_triple.watch_head_canal_solo_triple import PROGRAMS, expand


def selector(p, m):
    """Encode four possible quarter offsets as two moving bits."""
    if p not in (0, 1) or not 0 <= m < 4:
        raise ValueError("need one polarity bit and a quarter index")
    return 2*(m >= 2)+(p ^ int(m in (1, 2)))


def configure(p, value):
    """Map a three-bit truth table to a receiver width and word."""
    if p not in (0, 1) or not 0 <= value < 8:
        raise ValueError("need one polarity bit and a three-bit mask")
    f = sum(((value >> min(m, 2)) & 1) << selector(p, m) for m in range(4))
    return PROGRAMS[0, expand(f)]


def seek(read, d):
    """One bisection over a quarter-period, then choose an orientation."""
    if d < 0:
        raise ValueError("need a nonnegative exponent")
    q = 1 << d

    def cross(i):
        return (read(i) ^ read(i+q)) & 1

    base = cross(0)
    if cross(q) == base:
        raise ValueError("half-period did not complement")
    i = 0
    for j in reversed(range(d)):
        if cross(i+(1 << j)) == base:
            i += 1 << j
    assert cross(i+1) != base
    rotation = (0, 3, 1, 2)[2*(read(i) & 1)+(read(i+q) & 1)]
    s = i+q*rotation
    p = read(s+1) & 1
    for m in range(4):
        t = s+q*m
        if 2*(read(t) & 1)+(read(t+1) & 1) != selector(p, m):
            raise ValueError("inconsistent four-quarter trace")
    return s, p


def classes(pattern, word, count):
    """Check every actual command at every possible low-field rotation."""
    for k, tape, r, b in visits(pattern, word, count):
        u = Position(k)
        q = 1 << (r-1)
        n = len(tape)
        goal = u.layout[1]
        m = None if 0 < n < goal else tip(tape)+int(n == goal > 0)
        if m is None:
            assert n <= 6 and not int(tape, 2)
        else:
            assert b == (m != 2)
            for turn in range(4):
                anchor = (4*SCALE+1+turn*u.unit) << (3*k)
                assert (u.age(tape, turn)-anchor) % (4*q) == q*m
                assert 64*q <= 1 << (3*k+96)
        yield k, r, m


class Report(NamedTuple):
    engine: str
    polarity: int
    tick: int
    pair: str
    alias: int
    alarm: int | None


def fixture(m, value, rank=4, backend="auto"):
    """One small physical installation, with no Track payload or header."""
    if not 0 <= m < 3 or rank < 1:
        raise ValueError("need class 0..2 and positive rank")
    seed = 3 << (2 << rank)
    tap = (walk(seed, 1 << rank) ^ seed).bit_length()-1
    origin = seed >> tap
    q = 1 << (rank-1)
    spot, p = seek(lambda t: walk(origin, t), rank-1)
    t = spot+4*q
    width, prefix = configure(p, value)
    source = walk(origin, m*q)
    row, j = install(source, t, seed=prefix, width=width)
    alias = t+(2-m)*q
    target = walk(origin, spot+2*q)
    probe = max(3, origin.bit_length())
    end = max(t+400+65*((j+width+30)//19+2), alias+53*q)
    windows = [(s, 0, 1) for s in range(end+1)]
    windows.extend((t+i, j+width+i, 2) for i in (0, 1))
    windows.extend((a, j+width+a-t, probe) for a in range(alias, alias+56*q, 4*q))
    engine, raw = sample(row, sorted(windows), backend)
    clock = "".join(s for s in raw if len(s) == 1)
    pair = "".join(s[0] for s in raw if len(s) == 2)
    copies = [s for s in raw if len(s) == probe]
    assert copies == [bits(target, probe)]*14
    assert int(pair, 2) == selector(p, m)
    alarm = next((i for i in range(137, len(clock)) if clock[i] != clock[i-137]), None)
    assert (alarm is not None) == bool(value >> m & 1)
    return Report(engine, p, t, pair, alias, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--mask", type=int, default=4)
    args = parser.parse_args()
    for word in ("00000", "00100"):
        path = list(classes("00100", word, 300))
        print("Track word", word, "class 2", [item[:2] for item in path if item[2] == 2],
              "short", [k for k, _, m in path if m is None])
    for m in range(3):
        print("Physical class", m, fixture(m, args.mask, backend=args.backend))
