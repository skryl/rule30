"""Replay an unedited eastern Toll read and optional causal tests."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_home.hidden_tile_holly_home import DATE, DIST, PATCH, SEND, SPIN, preload, stock, word
from research.general.orbits.orbits import sample
from research.penta_toll.overview.penta_toll import gate, put
from research.penta_toll.station.penta_toll_station import CLOCK, PACKETS, PERIOD, bits, commands, load
from research.general.rule30.rule30 import Row

FACE = 0x47faa708b7477dcbd728066d714735f3b119d68f6c86c8ee496d418f6b9a4a7714c51827cc7acba0982db6a0bc3438e8153884df6a
WIRE = 0x63636363998d8d8ccc3363999b36ecd5b33333333333363b0ccccd66cd666666566eecd66cd6336c3398d99b96cdb983359b359836c3333398d80e66656360399b96356c0d9b0ee636cd66cd8e666
DIRECT = (21791,)+(140453,)*8
FULL = (171820,)+(SPIN,)*6+(317125, 140453)
LOW = commands("low", (2,)*4, 0)
PATCHES = {1: "110110101000001000", 2: "101001110110001101",
           4: "011011111011110001", 8: "101001110110001101",
           16: "000001111101001001"}


def opening(future, direct=True, backend="auto"):
    """A new 426-site face and a new 9-command landing on the old lane."""
    target = load(DIRECT if direct else FULL, future, backend)
    pairs = tuple((WIRE >> (2*t)) & 3 for t in range(314))
    y = preload(target, 314, pairs, backend)
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y+word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y+"0"*1280, backend)
    y = load((SPIN,)*4, y, backend)
    return put(y, 1120577, 22, backend)


@lru_cache(maxsize=4)
def western(schedule, direct=True, backend="auto"):
    if not schedule or set(schedule)-{"0", "1"}:
        raise ValueError("need a nonempty binary enable schedule")
    # Nine extra cells suffice through the next site −1 probe.
    y = bits(CLOCK, 19)[-9:]
    for b in reversed(schedule):
        y = opening(y, direct, backend) if b == "1" else gate(y, backend)
        for _ in range(3):
            y = load((CLOCK,), y, backend)
            y = put(y, 136166, 18, backend)
        y = load(LOW, y, backend)
    assert len(y) == PERIOD*len(schedule)+9
    return y


@dataclass(frozen=True)
class Replay:
    backend: str
    states: tuple
    emitted: str
    edges: tuple
    raw: str


def replay(schedule="1", bit=1, patch=None, *, direct=True, flip=None, backend="auto"):
    """A flip is a diagnostic inversion after a sample, never a required drive."""
    if bit not in (0, 1):
        raise ValueError("expected a binary input")
    if patch is None:
        patch = PATCHES.get(len(schedule), "")
    y = western(schedule, direct, backend)
    row = Row(y+bits(PACKETS[3+bit], 8)+patch, -len(y))
    windows = []
    for j in range(len(schedule)):
        t = PERIOD*j
        windows += [(t, 0, 8), (t+8, -1, 1), (t+10205, -4707, 8),
                    (t+69106, 166, 5), (t+69108, 168, 1)]
    t = len(schedule)*PERIOD
    windows += [(t, 0, 8), (t+8, -1, 1)]
    name, words = sample(row, windows, backend, flip=flip)
    states = tuple(PACKETS.index(int(w[::-1], 2)) for w in words[::5])
    emitted = "".join(words[1::5])
    edges = tuple(words[3::5])
    raw = "".join(words[4::5])
    assert states[0] == 3+bit and int(emitted[0]) == bit
    for j, b in enumerate(schedule):
        assert words[5*j+2] == bits(PACKETS[2], 8)
        assert edges[j][:2] == "01"
        x = int(edges[j][2] == "1" and "1" in edges[j][3:])
        if flip == (j*PERIOD+69106, 168):
            x = int(edges[j][2] == "0" and "1" in edges[j][3:])
        assert int(raw[j]) == x
        if b == "0":
            assert states[j+1] == 2
        elif direct:
            assert states[j+1] == 3+x and int(emitted[j+1]) == x
        else:
            assert states[j+1] == 2*x
    return Replay(name, states, emitted, edges, raw)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("schedule", nargs="?", default="1")
    parser.add_argument("--patch", help="replace the finite common eastern patch")
    parser.add_argument("--full", action="store_true", help="use the five-state landing")
    parser.add_argument("--compare", action="store_true", help="also invert the first emission")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for flip in ([None, (8, -1)] if args.compare else [None]):
        for bit in (0, 1):
            print("input", bit, "flip", flip,
                  replay(args.schedule, bit, args.patch, direct=not args.full,
                         flip=flip, backend=args.backend))
