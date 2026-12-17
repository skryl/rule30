"""Reproduce a false alarm on a nonterminating CM2 input.

The finite patch supplies the shared initial cone. The slot-5 bit is the
only external hypothesis of TrackLyric.MemoryHorizon.falseAlarm.
"""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.track_lyric.sender.track_lyric_sender import (
    PACKETS, UNIT, VERTICAL, Row, bits, encode, memory_prefix, patch, prefix_east,
)

REFERENCE = 176000
K = 5
BASE = UNIT*K
FIRST, SECOND = BASE+70515, BASE+183726


def example3():
    """CM2 [decX 4, incX, decX 0] from (pc,x,y) = (0,0,0)."""
    pc = x = y = 0
    path = [(pc, x, y)]
    for _ in range(3):
        if pc == 1:
            x += 1
            pc += 1
        elif pc in (0, 2):
            if x:
                x -= 1
                pc = 4 if pc == 0 else 0
            else:
                pc += 1
        else:
            raise AssertionError("unexpected halt")
        path.append((pc, x, y))
    if path[0] != path[-1]:
        raise AssertionError("missing return")
    return path


def reference():
    """The actual initial interval needed through the end of window two."""
    edge = SECOND+len(VERTICAL)-881
    if not (edge <= 12+16*REFERENCE and REFERENCE <= 3*312*719+3):
        raise AssertionError("cone exceeds shared prefix")
    initial = bits(PACKETS[0], 8)+patch(encode("0"*REFERENCE))
    if initial[8:edge] != prefix_east(K)[8:]:
        raise AssertionError("split cone has different input")
    return initial


def direct(initial, backend):
    """Optional slower check with one western prefix and no cone cuts."""
    from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import latch, western

    west = western(tuple(latch(k) for k in range(K+1)), backend)
    row = Row(west+initial, -len(west))
    points = [(UNIT*k+69193, 220, 1) for k in range(K+1)]
    points.extend([(BASE+69537, 4, 2), (BASE+69556, -8, 1)])
    points.extend((start+j, -881, 1) for start in (FIRST, SECOND) for j in range(len(VERTICAL)))
    name, raw = sample(row, points, backend)
    if raw[6:8] != ["10", "1"] or "".join(raw[8:]) != VERTICAL*2:
        raise AssertionError("slot-5 packet, pin or vertical pair")
    return name, "".join(raw[:6])


def replay(backend="auto", unsplit=False):
    initial = reference()
    if unsplit:
        name, readings = direct(initial, backend)
    else:
        history = list(memory_prefix(K, backend, policy="release"))
        if [k for k, _, _, hit in history if hit] != [K]:
            raise AssertionError("wrong first alarm")
        name = history[-1][1]
        readings = "".join(v for _, _, v, _ in history)
    if readings != "100101":
        raise AssertionError(("site 220", readings))
    return name, readings


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--direct", action="store_true", help="slower single-cone replay")
    args = parser.parse_args()
    print("CM2 [decX 4, incX, decX 0]", example3(), flush=True)
    name, raw = replay(args.backend, args.direct)
    print(name, "site 220 slots 0 through 5", raw)
    print("slot 5 pickup at", BASE+69193, "high pin at", BASE+69556)
    print("site -881 matches at offsets 70515 and 183726")
    print("first window", FIRST, "through", FIRST+len(VERTICAL)-1)
    print("second window", SECOND, "through", SECOND+len(VERTICAL)-1)
    print("false alarm on the shared CM2 prefix")
