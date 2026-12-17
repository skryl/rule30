"""Replay four-way admission from a physical eastern prefix on one Toll orbit."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_home.hidden_tile_holly_home import DATE, DIST, PATCH, SEND, SPIN, preload, stock, word
from research.general.orbits.orbits import sample
from research.penta_toll.overview.penta_toll import put
from research.penta_toll_east.overview.penta_toll_east import LOW
from research.penta_toll.station.penta_toll_station import CLOCK, PACKETS, PERIOD, bits, load
from research.general.rule30.rule30 import Row

FACE = 0x18fe5ad13fe2bda20d8fc1322927299bed47e9d1f3502e3f1743bdc548baf0fd2714651cd76a3cd32e0c3aea1165bf2db181fcd2030
WIRE = 0xccccce60ce60db33333330eccecd5b3330e60cecd59958ccccce666663599660cce5b0cccce60ce60cc3358cc00cec3b983358cce60ccccce5b99b9999983398395b33b998d8d63966660ce60e5b0
KEYS = (55689,)+(140453,)*8
EAST = "11111110111110101111"


def decoder(raw):
    """Map x168,169,170 in increasing physical coordinate order to a packet."""
    if len(raw) != 3 or set(raw) - {"0", "1"}:
        raise ValueError("expected three binary sites")
    return 2 if raw[0] == "1" else 1 if raw[1] == "1" else 0 if raw[2] == "1" else 3


def opening(future, backend="auto"):
    target = load(KEYS, future, backend)
    pairs = tuple((WIRE >> (2*t)) & 3 for t in range(314))
    y = preload(target, 314, pairs, backend)
    rim = tuple(stock(73+11*t-DIST-1)+2*stock(73+11*t-DIST) for t in range(101))
    y = preload(y+word(FACE, 426)[:425], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-1, -29))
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


def seed(payload, *, turns=1, state=0, patch=EAST, backend="auto"):
    """Two independent initial cells x8 and x25 set the little-endian payload."""
    if payload not in range(4) or state not in range(5):
        raise ValueError("expected a 2-bit word and legal initial packet")
    if len(patch) < 18 or set(patch) - {"0", "1"}:
        raise ValueError("need at least 18 binary eastern sites")
    x = bits(payload, 2)
    east = x[0]+patch[1:17]+x[1]+patch[18:]
    y = western(turns, backend)
    return Row(y+bits(PACKETS[state], 8)+east, -len(y))


@dataclass(frozen=True)
class Replay:
    backend: str
    states: tuple
    sensors: tuple
    outputs: tuple


def replay(payload, *, turns=1, state=0, patch=EAST, backend="auto", flip=None):
    """A flip diagnoses a single sampled bit. Ordinary runs need no editing."""
    row = seed(payload, turns=turns, state=state, patch=patch, backend=backend)
    windows = []
    for i in range(turns):
        t = PERIOD*i
        windows += [(t+10205, -4707, 8), (t+69106, -260, 428),
                    (t+69108, 168, 3), (t+PERIOD, 0, 8)]
    name, data = sample(row, windows, backend, flip=flip)
    states = [state]
    sensors = []
    outputs = []
    for i in range(turns):
        reset, face, raw, packet = data[4*i:4*i+4]
        assert reset == bits(PACKETS[2], 8)
        assert face == bits(FACE, 426)+"01"
        if flip and flip[0] == PERIOD*i+69108 and 168 <= flip[1] <= 170:
            j = flip[1]-168
            raw = raw[:j]+str(1-int(raw[j]))+raw[j+1:]
        answer = decoder(raw)
        assert packet == bits(PACKETS[answer], 8)
        assert packet[5]+packet[4] == bits(answer, 2)
        states.append(answer)
        sensors.append(raw)
        outputs.append(packet[5]+packet[4])
    if state == 0 and patch == EAST and flip is None:
        assert states[1] == payload
    return Replay(name, tuple(states), tuple(sensors), tuple(outputs))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--compare", action="store_true", help="invert each raw site separately")
    args = parser.parse_args()
    flips = [None] + ([(69108, x) for x in (168, 169, 170)] if args.compare else [])
    for flip in flips:
        for n in range(4):
            print("input", n, "flip", flip, replay(n, turns=args.turns,
                  backend=args.backend, flip=flip))
