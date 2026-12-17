"""Short-delay replay of an address split, a generated flag and a gated read."""

from argparse import ArgumentParser
from functools import lru_cache

from research.copper.twill.copper_twill import ID, SWAP, commands, launch, sector
from research.forward_loom.switch.forward_loom_switch import PROFILE, build
from research.general.orbits.orbits import sample

TWIST = {"00": ID, "11": (2, 1, 0), "01": (0, 2, 1), "10": (1, 2, 0)}


def query(lane, pair, flags):
    """Pair order is value at parity zero, then at parity one."""
    f = TWIST[pair]
    g = tuple(f.index(i) for i in range(3))
    d = ID if lane else SWAP
    mask = [SWAP if x else ID for x in flags]
    view = "00" if pair[0] == pair[1] else "01"
    return [d, f]+mask+list(commands(view))+mask+[g, d]


def window(start, step):
    return 78*step+5, start-39*step, 1


@lru_cache(maxsize=32)
def strip(ops):
    return sector(ops)


def trial(lane, pair, parity, carry, backend="auto"):
    ops = build(query(lane, pair, [parity]))
    start = 8+2717*len(ops)
    row = launch(strip(ops), PROFILE[1-carry][0])
    windows = [window(start, 4*3+3), (78*len(ops), start-39*len(ops)+4, 1)]
    return sample(row, windows, backend)


def replay(address, index, lane, pair, backend="auto", *, edit=False):
    """The level-zero digit list is 01. Query one lane of a downstream bit."""
    if any(x not in (0, 1) for x in (address, index, lane)):
        raise ValueError("two positions and two lanes")
    program = [SWAP]
    marker = []
    for i in range(2):
        program.append(SWAP)
        marker.append(4*len(program)+3)
        program.extend(commands("01" if i == address else "00"))
        program.append((0, 2, 2) if i == address else ID)
    program.append((1, 1, 0))
    age = 4*len(program)
    flags = [True, bool(index)]
    ops = build(program)+"ss"+build(query(lane, pair, flags))
    start = 8+2717*len(ops)
    row = launch(strip(ops), PROFILE[0][0])
    pin = 78*age, start-39*age+4
    taps = [window(start, i) for i in marker]
    taps.extend([(*pin, 1), window(start, age+2+4*4+3),
                 (78*len(ops), start-39*len(ops)+4, 1)])
    return sample(row, taps, backend, flip=pin if edit else None)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("address", type=int)
    p.add_argument("index", type=int)
    p.add_argument("lane", type=int)
    p.add_argument("pair", choices=TWIST)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    for edited in (False, True):
        print("edited" if edited else "ordinary",
              replay(args.address, args.index, args.lane, args.pair, args.backend, edit=edited))
