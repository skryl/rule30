"""Two unedited Toll returns. Optional flips are separate diagnostic trials."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.hidden_tile.holly_home.hidden_tile_holly_home import DATE, DIST, PATCH, SEND, load, preload, stock, word
from research.general.orbits.orbits import sample
from research.penta_toll.station.penta_toll_station import ADDR, CLOCK, PACKETS, PERIOD, bits, commands, put
from research.general.rule30.rule30 import Row

# Low sites first. Bits 4 and 5 contain b and q respectively.
STATES = ADDR["report"]
HOLD = (0, 0, 4, 4)
XOR = (0, 4, 4, 0)
TAIL = "000010110100100100000001111111"
FACE = 0xfd1bc9b4912b3395f6c8b8f3a3a7f19d98f14546622751e64304336f3c5756455954dff216274
EDGES = 0x5b3330ec360ce66e58d5b3398d9839566ecccccd8cc0d8d8db36cd66e63b336e60e55b3398395b358ce5b3399999958cc3980ccc3b998eccce66cc
PICKUP = (69193, 220)


def install(dest, future="", backend="auto"):
    """Assemble one 312-cell receiver from the west. Does not read the input."""
    a = load((212580,) + (CLOCK,)*14, future, backend)
    edge = tuple((EDGES >> (2*i)) & 3 for i in range(236))
    a = preload(a, 236, edge, backend)
    rim = tuple(stock(73+11*t-DIST-2) + 2*stock(73+11*t-DIST-1) for t in range(101))
    a = preload(a+word(FACE, 312)[:310], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    a = preload(a+plate+word(PATCH, 29), 640, (0,), backend)
    a = load(SEND, a+"0"*1280, backend)
    a = load((327684,)*4, a, backend)
    a = put(a, 1120577, 22, backend)
    for _ in range(3):
        a = load((CLOCK,), a, backend)
        a = put(a, 136166, 18, backend)
    a = load(commands("report", dest, 0), a, backend)
    assert len(a) == PERIOD+len(future)
    return a


@lru_cache(maxsize=8)
def tape(program, backend):
    west = ""
    for dest in reversed(program):
        west = install(dest, west, backend)
    return west


class Pass(NamedTuple):
    launch: int
    observed: int
    q: int
    b: int
    east: str


def replay(q, b, *, program=(HOLD, XOR), tail=TAIL, edits=(), backend="auto"):
    """edits lists zero-based pickups to invert after the observation."""
    if q not in (0, 1) or b not in (0, 1) or any(d not in (HOLD, XOR) for d in program):
        raise ValueError("expected bits and a list of HOLD or XOR commands")
    if not program or any(k not in range(len(program)) for k in edits):
        raise ValueError("expected a nonempty program and valid pickup indices")
    west = tape(tuple(program), backend)
    packet = bits(PACKETS[STATES[2*q+b]], 8)
    x = Row(west+packet+tail, -len(west))
    changes = [(k*PERIOD+PICKUP[0], PICKUP[1]) for k in edits]
    reads = ((10205, -4707, 8), (69106, -146, 454), (*PICKUP, 1), (PERIOD, 0, 8))
    points = [(k*PERIOD+t, j, w) for k in range(len(program)) for t, j, w in reads]
    name, data = sample(x, points, flips=changes, backend=backend)
    history = []
    for k, d in enumerate(program):
        msg, panel, seen, output = data[4*k:4*k+4]
        launch = d[2*q+b]
        assert msg == bits(PACKETS[launch], 8)
        assert panel[:312] == word(FACE, 312)
        q, b = launch//4, int(seen) ^ (edits.count(k) % 2)
        assert output == bits(PACKETS[STATES[2*q+b]], 8)
        assert output[4:6] == str(b)+str(q)
        history.append(Pass(launch, int(seen), q, b, panel[312:]))
    return name, history


def compare(*, backend="auto", edits=(), tail=TAIL):
    table = {}
    for q in range(2):
        for b in range(2):
            name, (first, second) = replay(q, b, backend=backend, edits=edits, tail=tail)
            table[q, b] = first, second
    return name, table


def offset(a, b):
    return next((166+i for i, (x, y) in enumerate(zip(a.east, b.east)) if x != y), None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--edit", type=int, action="append", choices=(0, 1), default=[])
    args = parser.parse_args()
    machine, cases = compare(backend=args.backend, edits=args.edit)
    print(machine, "diagnostic edits", args.edit)
    print("input    launch    pickup    pair    launch    pickup    pair")
    for (q, b), (f, s) in cases.items():
        print(f"  {q}{b}      {f.launch}         {f.observed}        {f.q}{f.b}       "
              f"{s.launch}         {s.observed}        {s.q}{s.b}")
    if not args.edit:
        for k, pairs in enumerate((((0, 1), (2, 3)), ((0, 3), (1, 2)))):
            print("turn", k, "first differences",
                  [offset(cases[divmod(i, 2)][k], cases[divmod(j, 2)][k]) for i, j in pairs])
