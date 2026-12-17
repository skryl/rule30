"""Bobbin's five X/Y inputs plus one zero, sensed every 42 pops after pop 56."""

from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_apex_extra.hidden_tile_holly_apex_extra import PERIOD, PROBES
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import CROSS, LIFT, board as bridge, geometry, station
from research.tag_relay_apex.overview.tag_relay_apex_lift import supply as leave
from research.tag_relay_apex.bridge import tag_relay_sixteen_switch as switch

LAND = (193544,)+(431285,)*17
OFFSETS = (4, 5, 7, 3, 2)
ARRIVE = (8, 10, 0, 10, 0, 10, 0, 2, 4, 4, 12, 4, 10, 12, 12, 12,
          11, 13, 9, 7, 11, 13, 3, 5, 15, 7, 9, 3, 7, 3, 5, 15)
MERGE = ((3, 0), (5, 0), (12, 0), (4, 10), (9, 10), (11, 10), (13, 10),
         (15, 10), (2, 12), (7, 3), (8, 4))
ADAPTER = tuple(switch.slot(True, a, b) for a, b in MERGE)
TURN = (switch.slot(True, CROSS[0], CROSS[5]), switch.slot(True, 0, 0), "S"*35)
START, SITE = 70296, 29318


def stamp(v):
    if v not in range(32):
        raise ValueError("expected five bits")
    return 22016 + sum((v >> j & 1) << a for j, a in enumerate(OFFSETS))


def certificates():
    """Regenerate the all-eastern-tails evidence used by Lean."""
    patch = int(load(LAND, "", "python")[::-1], 2)
    z, pairs = patch, []
    for _ in range(234):
        pairs.append(z & 3)
        z ^= (z >> 1) | (z >> 2)
    clock = sum(x << (2*t) for t, x in enumerate(pairs))
    paths = []
    for v, i in enumerate(ARRIVE):
        data = patch | (stamp(v) << 342)
        out, width, path = _certificate(data, 342+32, pairs)
        shell = words()[0][i]
        if width < len(shell) or word(out % (1 << len(shell)), len(shell)) != shell:
            raise AssertionError(("capture", v, width, out))
        paths.append(path)
    return patch, clock, paths


def path(v, count=8):
    if v not in range(32) or count < 1:
        raise ValueError("expected five bits and at least one visit")
    i = LIFT[switch.act("".join(ADAPTER), ARRIVE[v])]
    result = []
    for _ in range(count):
        result.append(i)
        i = station(TURN, i)
    return result


@lru_cache(maxsize=2)
def prefix(count, backend):
    if geometry(TURN) != (6889, PERIOD):
        raise AssertionError("geometry")
    y = ""
    for _ in range(count):
        y = bridge(TURN, 0, y, backend=backend).data[:-WIDTHS[0]]
    z = load(LAND, switch.supply(ADAPTER, leave(y, backend), backend), backend)
    if len(z) != START+count*PERIOD+SITE:
        raise AssertionError("wire length")
    return z


def replay(v, count=8, *, right="110010", backend="auto"):
    """Check the initial patch, capture, adapter, returns and fixed sensor."""
    phases = path(v, count)
    z = prefix(count, backend)
    x = Row(z+word(stamp(v), 32), SITE-len(z), right=right)
    targets = [(0, SITE, word(stamp(v), 32)), (234, SITE-108, words()[0][ARRIVE[v]])]
    t, pos, i = 234, SITE-108, ARRIVE[v]
    for token in ADAPTER:
        face, edges = switch.controls(token, backend)
        t += len(edges)
        pos += len(edges)-len(face)
        i = switch.act(token, i)
        targets.append((t, pos, words()[0][i]))
    if (t+443, pos) != (START, 170):
        raise AssertionError("adapter")
    for k, i in enumerate(phases):
        t = START+PERIOD*k
        targets.append((t, 0, word(PHASES[i], WIDTHS[i])))
        expected = "011100"+str(int(i == 5))+"1"*56
        targets.extend((t+2109+r, -884, bit)
                       for r, bit in zip((*range(7), *PROBES), expected, strict=True))
    name, result = sample(x, [(t, j, len(w)) for t, j, w in targets], backend)
    for (t, j, bits), seen in zip(targets, result, strict=True):
        if bits != seen:
            raise AssertionError((v, t, j, bits, seen))
    matches = [START+PERIOD*k+2109 for k in range(count-1)
               if phases[k] == phases[k+1] == 5]
    return name, matches


if __name__ == "__main__":
    for value in range(32):
        engine, starts = replay(value)
        print(engine, word(value, 5), starts[:1], flush=True)
