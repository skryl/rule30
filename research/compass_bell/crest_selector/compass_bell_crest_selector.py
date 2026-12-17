"""A population pulse chooses between two literal reached Rule 30 sites."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.balance.hidden_tile_balance import CLOCK, SHORT, MIDDLE, LONG
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

# Indexed by a+2*b and by arrival phase. Low physical site first.
RECEIVER = ((0x2C80AAA2, 0x2C80AA1B), (0x1C6E79D3, 0x1C6E79DB),
            (0x1EB202B5, 0x1EB202BD), (0x1EB381F7, 0x1EB3830B))


def _clock(value, width, count, start=0):
    mask = (1 << width)-1
    for t in range(start, start+count):
        x = value | ((CLOCK[t % 17] & 3) << width)
        value = (x ^ ((x >> 1) | (x >> 2))) & mask
    return value


def line(w):
    parts = []
    phase = 0
    for bit in binary(w):
        packet = [LONG]*5 if bit == "0" else [SHORT]*8+[MIDDLE]
        for width, delta, x in packet:
            z = _clock(x, width, phase)
            parts.append(f"{z:0{width}b}"[::-1])
            phase = (phase+delta) % 17
    return "".join(reversed(parts))


def encode(w, a, b, launch=True):
    i = int(binary(str(a)))+2*int(binary(str(b)))
    phi = (-68-435*len(w)) % 34
    r = _clock(RECEIVER[i][0], 30, phi)
    lamp = WORDS[0]*9
    if launch:
        lamp = lamp[:89]+"1"+lamp[90:]
    return Row(f"{r:030b}"[::-1]+line(w)+lamp, 0, "0", WORDS[0])


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    arrival: int
    control: int
    answer: int
    flips: tuple[int, int, int]


def replay(w, a, b, backend="auto"):
    r = encode(w, a, b)
    z = encode(w, a, b, False)
    t = 68+435*len(w)+17*w.count("1")
    q = w.count("1") % 2
    machine, (lane, answer) = sample(r, [(t, t, 30), (t+31, t+31, 1)], backend)
    if (int(lane[3]), int(lane[8]), int(lane[20])) != (q, a, b):
        raise AssertionError(("wrong reached cells", lane))
    if int(lane[::-1], 2) != RECEIVER[a+2*b][q] or int(answer) != (a, b)[q]:
        raise AssertionError(("wrong choice", lane, answer))
    def read(row, site=None):
        flip = None if site is None else (t, t+site)
        return int(sample(row, [(t+31, t+31, 1)], backend, flip=flip)[1][0])
    flips = tuple(read(r, i) for i in (3, 8, 20))
    if flips != ((a, b)[1-q], (1-a, b)[q], (a, 1-b)[q]) or read(z) != 0:
        raise AssertionError(("wrong diagnostic", flips))
    return Result(machine, len(r.data), t, q, int(answer), flips)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w")
    parser.add_argument("a", type=int, choices=(0, 1))
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
