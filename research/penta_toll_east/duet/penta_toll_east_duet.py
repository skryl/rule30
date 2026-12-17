"""Replay an unedited two-site eastern return at the stationary Toll head."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_home.hidden_tile_holly_home import DATE, DIST, PATCH, SEND, SPIN, preload, stock, word
from research.general.orbits.orbits import sample
from research.penta_toll.overview.penta_toll import put
from research.penta_toll_east.overview.penta_toll_east import LOW
from research.penta_toll.station.penta_toll_station import CLOCK, PACKETS, PERIOD, bits, load
from research.general.rule30.rule30 import Row

FACE = 0x92faaa35fd3e6cfc8d188e037113eadac6843954a806ec01b665752d29b99511e01339af0d35475e8511ddfc22a5d4d
WIRE = 0x36363633033330e66666559b359b36e66e58d5b3333336336c396cccccdb0e66666396cdb3398399b0e5b30ccd8e60e5558cccd8e666cd66cd6c3b99b35b36e60ce60396e59b3636cdb9999660d99
KEYS = (22577,)+(140453,)*8
PATCHES = {
    "double": "10100000101111010100011101",
    "identity": "000111111010011111000",
    "swap": "00000000000011101",
    "xor4": "111000001010001111001",
    "xor5": "110111010101100001001",
    "guard": "00101001111110111",
    "guard1": "11100001010001001",
}


def opening(future, backend="auto"):
    target = load(KEYS, future, backend)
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
def western(turns=1, backend="auto"):
    if turns < 1:
        raise ValueError("expected at least one turn")
    y = bits(CLOCK, 19)[-9:]
    for _ in range(turns):
        y = opening(y, backend)
        for _ in range(3):
            y = load((CLOCK,), y, backend)
            y = put(y, 136166, 18, backend)
        y = load(LOW, y, backend)
    assert len(y) == PERIOD*turns+9
    return y


def seed(state, patch, *, turns=1, backend="auto"):
    """Packet number state starts at x0, patch starts at x8."""
    if state not in range(5) or set(patch) - {"0", "1"}:
        raise ValueError("expected a legal initial packet and binary eastern patch")
    y = western(turns, backend)
    return Row(y+bits(PACKETS[state], 8)+patch, -len(y))


@dataclass(frozen=True)
class Replay:
    backend: str
    states: tuple
    raw: tuple
    later: str
    outputs: tuple


def replay(state, patch, *, turns=1, backend="auto", flips=()):
    """Initial data alone drive ordinary runs. Flips are optional diagnostics."""
    row = seed(state, patch, turns=turns, backend=backend)
    windows = []
    for i in range(turns):
        t = PERIOD*i
        windows += [(t+10205, -4707, 8), (t+69106, -260, 428), (t+69108, 168, 4),
                    (t+69116, 165, 1), (t+PERIOD, 0, 8)]
    name, data = sample(row, windows, backend, flips=flips)
    states, raw, later, outputs = [state], [], [], []
    for i in range(turns):
        reset, face, first, last, packet = data[5*i:5*i+5]
        assert reset == bits(PACKETS[2], 8)
        assert face == bits(FACE, 426)+"01"
        for tick, x in flips:
            if tick == i*PERIOD+69108 and 168 <= x < 172:
                j = x-168
                first = first[:j]+str(1-int(first[j]))+first[j+1:]
            elif tick == i*PERIOD+69116 and x == 165:
                last = str(1-int(last))
        answer = int(first[0])+2*(1-int(last))
        assert packet == bits(PACKETS[answer], 8)
        assert packet[5]+packet[4] == bits(answer, 2)
        if first[2] != first[3] and (i*PERIOD+69116, 165) not in flips:
            assert packet[5]+packet[4] == first[:2]
        states.append(answer)
        raw.append(first)
        later.append(last)
        outputs.append(packet[5]+packet[4])
    return Replay(name, tuple(states), tuple(raw), "".join(later), tuple(outputs))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=PATCHES, default="swap", nargs="?")
    parser.add_argument("--turns", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--compare", action="store_true", help="try both first-tick bits separately")
    args = parser.parse_args()
    changes = [()] + [((69108, x),) for x in (168, 169)] if args.compare else [()]
    for flips in changes:
        for n in range(4):
            print("input", n, "flips", flips, replay(n, PATCHES[args.example],
                  turns=args.turns, backend=args.backend, flips=flips))
