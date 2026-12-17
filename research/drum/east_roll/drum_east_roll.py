"""A circulating pair of pending bits with a real one-cell write port."""

from argparse import ArgumentParser

from research.drum.east_connect.drum_east_connect import ROUTE
from research.drum.east_dual.drum_east_dual import INITIAL
from research.drum.east_fifo.drum_east_fifo import PHASES
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_carry.drum_pitch_carry import TURN, seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


TRANSPORT = (
    319205, 327891, 191629, 341599, 382430, 104496, 117462, 368634, 140728,
    457814, 106235, 203411, 365920, 336805, 513337, 9290, 114340, 459415,
    337938, 298608, 134986, 399870, 333573, 425751, 223917, 118064, 189460,
    268247, 170180, 475560, 395993, 169915, 416865, 144055, 452570, 450664,
    361634, 321601, 117521, 176831, 84007, 328237, 386509, 470485, 468680,
    250055, 283802, 246351, 72313, 230694, 82657, 222127, 23294, 406602,
    440165, 456847, 298894, 191839, 362091, 384085, 439699, 200656, 281292,
    499904, 64730, 270270, 21204, 175350, 348743, 170287, 270007, 160752,
    110123, 421018, 287833, 345071, 174123, 33416, 197031, 359365, 516877,
    145418, 91324, 354587, 43807, 293364, 330899, 150879, 344996, 377536,
    238868, 365275, 135081, 210425, 158444, 64834, 185765, 368478, 251162,
    348690, 414983, 144169, 168285, 111209, 347202, 341825, 459633, 300847,
    57014, 331685, 351482, 495359, 134705, 185692, 455592, 119667, 331373,
    111343, 384284, 175437, 396864, 157478, 411480, 272066, 273666, 496254,
    70167, 321104, 280604, 383316, 461693, 113490,
)
CLOSE = (350608, 425390, 194959, 121204, 267552, 55084)
SCRIPT = ROUTE + TRANSPORT + CLOSE + (TURN,)*345
PRIME = (TURN,)*165


def install(a, b, slots, right="0"):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    west = strip(PRIME+SCRIPT*slots)
    z = INITIAL ^ (a << 221) ^ ((1-b) << 231)
    return Row(west+f"{z:0650b}"[::-1], -12-len(west), "0", right)


def replay(a, b, slots=4, writes="", backend="auto", right="0"):
    """An empty writes string runs Rule 30 without any interventions."""
    if slots <= 0 or len(writes) > slots or set(writes) - set("01"):
        raise ValueError("expected positive slots and at most one binary write per slot")
    row = install(a, b, slots, right)
    seq = PRIME + SCRIPT*slots
    commands = [(13*k, -31-6*k, 19) for k in range(len(seq))]
    states = [(2145+6864*j, -1002-3168*j, 640) for j in range(slots+1)]
    heads = [(2730+6864*j, -1272-3168*j, 20) for j in range(slots)]
    ports = [(7696+6864*j, -3047-3168*j, 1) for j in range(slots)]
    windows = sorted(commands + states + heads + ports)
    expected = [(a, b)]
    flips = []
    for j in range(slots):
        v = int(writes[j]) if j < len(writes) else a
        if v != a:
            flips.append(ports[j][:2])
        a, b = b, v
        expected.append((a, b))
    name, data = sample(row, windows, backend, flips=flips)
    raw = {u: int(s[::-1], 2) for u, s in zip(windows, data)}
    if tuple(raw[u] for u in commands) != seq:
        raise AssertionError("western stock changed")
    for j, (a, b) in enumerate(expected):
        if raw[states[j]] != PHASES[2*a+1-b]:
            raise AssertionError(("store", j, a, b))
        if j < slots and (raw[heads[j]] != seed(1, a) or raw[ports[j]] != a):
            raise AssertionError(("packet or port", j, a))
    return name, "".join(str(raw[u]) for u in ports), tuple(expected), len(flips)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--slots", type=int, default=4)
    parser.add_argument("--writes", default="")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("backend, pin/port trace, pair history, diagnostic flips")
    for i in (0, 1):
        for j in (0, 1):
            print(replay(i, j, args.slots, args.writes, args.backend))
