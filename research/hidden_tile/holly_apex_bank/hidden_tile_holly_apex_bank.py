"""Four live X/Y records on two stationary, input-independent Apex controls."""

from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, geometry, station

# Front first, low bit first. X is 0 and Y is 1.
PHASE = (0, 4, 13, 11, 9, 1, 3, 15, 10, 12, 2, 7, 14, 6, 5, 8)
TAPS = (-518, -458, -361, -365, -532)
SHIFT = ("S"*5+"D"+"S"*5+"C"+"S"*11+"DD"+"S"*13+"C"+"S"*8+"AS",)
GATE = ("A"+"S"*4+"A"+"S"*15+"A"+"S"*11+"D"+"S"*4+
        "A"+"S"*8+"AC"+"S"*15+"D"+"S"*10,)
CONTROL = {"shift": SHIFT, "gate": GATE}
PERIOD = {"shift": 35384, "gate": 40708}
PIN = (34977, 175)


def next_value(v, control):
    """Two autonomous programs and a separate one-site intervention."""
    a, b, c, d = (v >> j & 1 for j in range(4))
    if control == "shift":
        e = 1-a
    elif control == "gate":
        e = a ^ (1-(c & d))
    elif control == "edited":
        e = (1-a) & (b | (1-(c & d)))
    else:
        raise ValueError("unknown control")
    return (v >> 1) + 8*e


def physical(v, control):
    scripts = CONTROL[control]
    if geometry(scripts)[1] != PERIOD[control]:
        raise AssertionError("date")
    return PHASE.index(station(scripts, PHASE[v]))


@lru_cache(maxsize=8)
def west(commands, backend):
    """Lay out the finite prefix using only the operations, never their inputs."""
    y = ""
    for control in reversed(commands):
        y = board(CONTROL[control], 0, y, backend=backend).data[:-WIDTHS[0]]
    if len(y) != sum(PERIOD[op] for op in commands):
        raise AssertionError("west length")
    return y


def replay(value, control="shift", rounds=4, *, right="110010", backend="auto"):
    """Check every return and five simultaneous taps in a single light cone.

    Only the 'edited' diagnostic forces the pin low on the first return.
    An extra launch exposes the last state's taps, including its new head.
    """
    if value not in range(16) or rounds < 1:
        raise ValueError("expected a four-bit value and positive round count")
    op = "shift" if control == "edited" else control
    period = PERIOD[op]
    y = west((op,)*(rounds+1), backend)
    i = PHASE[value]
    x = Row(y+word(PHASES[i], WIDTHS[i]), -len(y), right=right)
    path = [value]
    want = []
    for k in range(rounds+1):
        v = path[-1]
        j = PHASE[v]
        t = period*k
        want.append((t, 0, word(PHASES[j], WIDTHS[j])))
        dst = word(v, 4)+str(1-(v & 1))
        want.extend((t+663, site, bit) for site, bit in zip(TAPS, dst, strict=True))
        if k < rounds:
            path.append(next_value(v, op if k else control))
    change = None
    if control == "edited":
        _, (pin,) = sample(x, [(*PIN, 1)], backend)
        if pin == "1":
            change = PIN
        elif value == 12:
            raise AssertionError("missing high")
    engine, got = sample(x, [(t, j, len(bits)) for t, j, bits in want], backend, flip=change)
    for (t, j, bits), seen in zip(want, got, strict=True):
        if seen != bits:
            raise AssertionError((value, control, t, j, bits, seen))
    return engine, path


if __name__ == "__main__":
    for operation in ("shift", "gate", "edited"):
        for z in (0, 4, 8, 12):
            name, states = replay(z, operation)
            print(name, operation, " → ".join(word(v, 4) for v in states), flush=True)
