"""Two physical cells inside one generated Track command.

The source check uses exact age arithmetic. The smaller independent
rail replay uses literal Rule 30, with both contacts on the same row.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import WEST_TAIL, bits, strip
from research.general.rule30.rule30 import Row, binary
from research.track.singleton.track_singleton import Position, SCALE
from research.track.sync.track_sync import SOURCE, TARGETS, check
from research.watch_head_canal.solo.watch_head_canal_solo import geometry, walk
from research.watch_head_canal.solo_armed.watch_head_canal_solo_armed import A, B, LOCKED

SEED = 0x4923bbb97f0ea9c7f2a


def classes(word):
    """Check the two half-period classes for every possible calibration."""
    k, b, _ = check(word)
    u = Position(k)
    v = TARGETS[b]
    for rotation in range(4):
        start = (4*SCALE+1+u.unit*rotation) << (3*k)
        phase = (u.age(v, rotation)-start) % (2 << u.rank)
        assert phase == (1-b) << u.rank
        written = SOURCE.rules[4] if int(v[0]) else ""
        for later in range(4):
            d = u.delay(len(v), int(v[0]), int(v[1]), written, rotation, later)
            assert d > (6 << u.rank)
    return k, u.rank, b


def seek(read, order, c):
    """One bisection. The two low bits of read(t) are the moving pair."""
    if order < 1 or c not in (0, 1):
        raise ValueError("need an even half-period and a requested bit")
    half = 1 << order
    start = 1+3*c*half
    base = read(start) & 1

    def striped(i):
        return (read(start+i) & 1) ^ base ^ ((1-c) & i)

    if striped(half) != 1:
        raise ValueError("missing opposite endpoint")
    m = 0
    for j in reversed(range(order)):
        mid = m+(1 << j)
        if not striped(mid):
            m = mid
    t = start+m
    if (read(t) >> 1) & 1 != c:
        t += 1
    if not read(t) & 1:
        t += half
    assert start <= t <= start+2*half and read(t) & 3 == 1+2*c
    return t


def install(source, tick, *, seed=SEED, width=78):
    """Reconstruct the finite adapter from its two source columns."""
    j = geometry(tick, 0)[0]-21
    near = far = 0
    x = source
    for i in range(tick):
        near |= (x & 1) << i
        far |= (x >> 1 & 1) << i
        x ^= (x >> 1) | (x >> 2)
    final = strip(-41*tick, 41*tick)+bits(seed, width)
    mask = (1 << tick)-1
    patch = bytearray(len(final))
    for i in reversed(range(len(final))):
        w = near | far
        shift = 1
        while shift < tick:
            w ^= w >> shift
            shift <<= 1
        if final[i] == "1":
            w ^= mask
        near, far = w, near
        patch[i] = 48+(w & 1)
    left = strip(0, j-42*tick)
    return Row(left+patch.decode()+bits(source, max(1, source.bit_length())), 0, WEST_TAIL), j


class Report(NamedTuple):
    engine: str
    visits: tuple
    chosen: int
    checks: tuple
    alarm: int | None
    decoy: tuple


def trace(row, j, b, c, times, half, backend="auto"):
    t = times[c]
    decoy = t+half*(2*(66//(2*half)+1)+1)
    end = max(max(times)+315+65*((j+24)//19+1), decoy)
    probes = [(s, 0, 1) for s in range(end+1)]
    probes.extend((s, j+78+s-t, 2) for s in times)
    probes.append((decoy, j+78+decoy-t, 3))
    probes.extend((t+11*k, j+k, 35) for k in (0, 6, 7, 8))
    engine, raw = sample(row, sorted(probes), backend)
    clock = "".join(word for word in raw if len(word) == 1)
    pairs = tuple(word for word in raw if len(word) == 2)
    checks = tuple(int(word[::-1], 2) for word in raw if len(word) == 35)
    alarm = next((i for i in range(137, len(clock)) if clock[i] != clock[i-137]), None)
    assert pairs == tuple(str(b)+str(d) for d in range(len(times)))
    assert checks[0] == B and (alarm is None) == bool(b)
    if b:
        assert checks[1] & 0xffffffff == LOCKED
    else:
        assert checks[2+c] == B | 4 << 32
        assert not c or checks[2] & 0xffffffff == A
    rogue = next(s[:2] for s in raw if len(s) == 3)
    assert rogue == str(1-b)+str(c) and t+66 < decoy
    return Report(engine, pairs, t, checks, alarm, (decoy, rogue))


def fixture(b, c, order=4, backend="auto"):
    """One period-one clock and one 78-cell receiver, with no Track header."""
    if order < 1 or b not in (0, 1) or c not in (0, 1):
        raise ValueError("need a positive order and two bits")
    seed = 3 << (2 << order)
    i = (walk(seed, 1 << order) ^ seed).bit_length()-1
    origin = seed >> i
    dates = tuple(seek(lambda t: walk(origin, t), order, d) for d in (0, 1))
    source = walk(origin, (1-b) << order)
    row, j = install(source, dates[c])
    return trace(row, j, b, c, dates, 1 << order, backend)


def local(b, c, site=137, suffix="", backend="auto"):
    if b not in (0, 1) or c not in (0, 1) or site < 137:
        raise ValueError("need two bits and site ≥137")
    row = Row(bits(SEED, 78)+str(b)+str(c)+binary(suffix), site, WEST_TAIL)
    probes = [(s, 0, 1) for s in range(315+65*((site+24)//19+1))]
    name, raw = sample(row, probes, backend)
    alarm = next((i for i in range(137, len(raw)) if raw[i] != raw[i-137]), None)
    assert (alarm is None) == bool(b)
    return name, alarm


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    args = parser.parse_args()
    for word in ("00000", "00100"):
        print("Track word, command, rank and bit", word, classes(word))
    for first in (0, 1):
        for second in (0, 1):
            print("Small physical clock", first, second, fixture(first, second, backend=args.backend))
            print("Local receiver", local(first, second, backend=args.backend))
