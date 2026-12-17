"""Four X/Y inputs plus one zero. One program, one fixed sensor, no edits."""

from functools import lru_cache

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load as fifo, raw
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_bank.hidden_tile_holly_apex_bank import PERIOD as BANK, PHASE, SHIFT, TAPS, next_value
from research.hidden_tile.holly_apex_socket.hidden_tile_holly_apex_socket import ADAPTER, DELAY, LAND, stamp
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import CROSS, board as bridge, geometry, station
from research.tag_relay_apex.overview.tag_relay_apex_lift import supply as leave
from research.tag_relay_apex.bridge import tag_relay_sixteen_switch as switch

START = 306822
PERIOD = 86027
PICKUP = ("S"*14,)
DRIFT = ("S"*35,)
PROBES = tuple(b+next(d for d in range(7) if stock(-164+10*(2109+b+d-662)))
               for b in range(417, 417+395*56, 395))


@lru_cache(maxsize=1)
def layers():
    """Every five-pop queue at each layer, including the absorbing empty queue."""
    traces = [raw(fifo(word(v, 4)), 140) for v in range(16)]
    return tuple(tuple(path[t] for path in traces) for t in range(45, 141, 5))


def mergers(k):
    """Coalesce equal successive tapes. The padded program is fixed for all inputs."""
    edits = []
    if k < 19:
        a, b = layers()[k:k+2]
        edits = [(v, b.index(b[v])) for v in range(16) if a.index(a[v]) == v != b.index(b[v])]
    if len(edits) > 2:
        raise AssertionError(edits)
    return tuple(edits + [(0, 0)]*(2-len(edits)))


@lru_cache(maxsize=None)
def mark(k, v):
    i = station(PICKUP, PHASE[v])
    for _ in range(k):
        i = station(DRIFT, i)
    return i


def command(k):
    slots = tuple(switch.slot(True, CROSS[mark(k, a)], CROSS[mark(k, b)])
                  for a, b in mergers(k))
    return slots+DRIFT


def path(v, count=24):
    """Physical phase and dictionary index for each visit."""
    if v not in range(16) or count < 1:
        raise ValueError("expected four bits and a positive visit count")
    i = mark(0, v)
    out = []
    for k in range(count):
        j = next(q for q in range(16) if mark(k, q) == i)
        if k < 20 and layers()[k][v] != layers()[k][j]:
            raise AssertionError(("queue", k, v, j))
        if (j == 0) != (i == 5):
            raise AssertionError(("flag", k, i, j))
        out.append((i, j))
        i = station(command(k), i)
    return out


@lru_cache(maxsize=2)
def prefix(count, backend):
    commands = (SHIFT,)*8+(PICKUP,)+tuple(command(k) for k in range(count))
    y = ""
    for cards in reversed(commands):
        y = bridge(cards, 0, y, backend=backend).data[:-WIDTHS[0]]
    z = load(LAND, switch.supply(ADAPTER, leave(y, backend), backend), backend)
    if len(z) != START+PERIOD*count+1954:
        raise AssertionError("wire length")
    return z


def replay(v, count=24, *, right="110010", backend="auto"):
    """Sample one raw light cone including the two sweeps and all alarm windows."""
    phases = path(v, count)
    z = prefix(count, backend)
    row = Row(z+word(stamp(v), 26), 1954-len(z), right=right)
    targets = [(0, 1954, word(stamp(v), 26))]
    q = v
    for k in range(9):
        t, i = DELAY+BANK["shift"]*k, PHASE[q]
        targets.append((t, 0, word(PHASES[i], WIDTHS[i])))
        dst = word(q, 4)+str(1-(q & 1))
        targets.extend((t+663, j, bit) for j, bit in zip(TAPS, dst, strict=True))
        q = next_value(q, "shift")
    for k, (i, j) in enumerate(phases):
        t = START + PERIOD*k
        targets.append((t, 0, word(PHASES[i], WIDTHS[i])))
        dst = word(PHASE.index(i), 4)
        targets.extend((t+663, x, bit) for x, bit in zip(TAPS[:4], dst, strict=True))
        expected = "011100"+str(int(j == 0))+"1"*56
        targets.extend((t+2109+r, -884, bit)
                       for r, bit in zip((*range(7), *PROBES), expected, strict=True))
    name, result = sample(row, [(t, j, len(w)) for t, j, w in targets], backend)
    for (t, j, bits), seen in zip(targets, result, strict=True):
        if bits != seen:
            raise AssertionError((v, t, j, bits, seen))
    matches = [START+PERIOD*k+2109 for k in range(count-4)
               if phases[k][1] == phases[k+4][1] == 0]
    return name, matches


if __name__ == "__main__":
    for value in range(16):
        engine, starts = replay(value)
        print(engine, word(value, 4), starts[:1], flush=True)
