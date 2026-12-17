"""Six ordinary cells decide Bobbin's one-zero predicate on a fixed finite domain."""

from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_extra.hidden_tile_holly_apex_extra import PROBES as LONG
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board as bridge, geometry, station
from research.tag_relay_apex.overview.tag_relay_apex_lift import ARRIVE, supply as leave

OFFSET = (10, 11, 7, 4, 5, 2)
PINS = tuple(656+j for j in OFFSET)
TURN = ("S"*35,)
START, PERIOD = 1851, 20569
PROBES = LONG[:10]
KEY = 13837619
STAGES = ((1296228, 18), (6150899, 34), (11499847, 16))


def stamp(v):
    if v not in range(64):
        raise ValueError("expected six bits")
    return 81600754241+sum((v >> j & 1) << n for j, n in enumerate(OFFSET))


@lru_cache(maxsize=1)
def control():
    """Assemble the moving control without reference to any input."""
    high = ticks = width = 0
    for q, count in STAGES:
        for z in (q,)+(KEY,)*count:
            high = evolve(high << 24 | z, 18)
            ticks += 18
            width += 24
    for z in (495184,)+(431285,)*9:
        high = evolve(high << 19 | z, 13)
        ticks += 13
        width += 19
    if (ticks, width) != (1408, 1894):
        raise AssertionError((ticks, width))
    return word(high, width)


@lru_cache(maxsize=1)
def certificates():
    patch = int(preload(control(), 1408, (0,), "python")[::-1], 2)
    clock, z = 0, patch
    for t in range(1408):
        clock |= (z & 3) << (2*t)
        z ^= (z >> 1) | (z >> 2)
    return patch, clock


def capture(v):
    """Derive the early cell and landing by Rule 30, without running Bobbin."""
    patch, edges = certificates()
    z = patch | (stamp(v) << 1894)
    for t in range(1408):
        if (z & 3) != (edges >> (2*t) & 3):
            raise AssertionError(("boundary", t))
        if t == 679:
            answer = z >> 1031 & 1
        z ^= (z >> 1) | (z >> 2)
    phase = 4 if answer else 12
    shell = words()[0][phase]
    if word(z % (1 << len(shell)), len(shell)) != shell:
        raise AssertionError(("landing", v))
    return answer, phase


@lru_cache(maxsize=2)
def prefix(count, backend):
    if geometry(TURN) != (1609, PERIOD):
        raise AssertionError("station period")
    y = ""
    for _ in range(count):
        y = bridge(TURN, 0, y, backend=backend).data[:-WIDTHS[0]]
    z = preload(leave(y, backend)+control(), 1408, (0,), backend)
    if len(z) != 656+START+PERIOD*count:
        raise AssertionError("wire length")
    return z


def replay(v, count=4, *, right="110010", backend="auto"):
    """Sample the initial pins, physical output and all requested return frames."""
    if count < 1:
        raise ValueError("expected a positive visit count")
    z = prefix(count, backend)
    x = Row(z+word(stamp(v), 952), 656-len(z), right=right)
    answer, phase = capture(v)
    targets = [(0, j, str(v >> k & 1)) for k, j in enumerate(PINS)]
    targets.extend(((679, 472, str(answer)), (1408, 170, words()[0][phase])))
    i = ARRIVE[phase]
    for k in range(count):
        t = START+PERIOD*k
        targets.append((t, 0, word(PHASES[i], WIDTHS[i])))
        expected = "011100"+str(answer)+"1"*10
        targets.extend((t+2109+r, -884, bit)
                       for r, bit in zip((*range(7), *PROBES), expected, strict=True))
        i = station(TURN, i)
    name, seen = sample(x, [(t, j, len(w)) for t, j, w in targets], backend)
    for (t, j, bits), got in zip(targets, seen, strict=True):
        if bits != got:
            raise AssertionError((v, t, j, bits, got))
    return name, int(seen[6])


if __name__ == "__main__":
    for value in range(64):
        engine, out = replay(value)
        print(engine, word(value, 6), out)
