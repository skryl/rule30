"""One 101-periodic west for every finite XOR program, with a final 00 test."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom.wheel_run.forward_loom_wheel_run import (
    ADMIT, CHILD, PACKETS, PERIOD, PIN, PORT, STOCK, _dense, _lift, _static,
    _turn, _twig, _word,
)
from research.general.orbits.orbits import rewind, sample
from research.general.rule30.rule30 import Row

GATE = 24452
TEST = 24616
DECISION = 359756
CLOCK = _word(STOCK, 101)
LEFT = "".join(CLOCK[(16-i) % 101] for i in range(101))


def _clock(a, b):
    return (CLOCK*((b-a+100)//101+1))[a % 101:a % 101+b-a]


def _terminal(backend):
    # At release, physical sites 0,1 are on the stock, and 2..13 form
    # the common cap. This much suffices to reconstruct the right cone.
    z = _clock(17, 19)+_word(0xE1C, 12)
    z = _lift(z, 800, 0, backend)
    z = _dense(_static((3, 4, 1, 3, 0))+(136937,), z, backend)
    return _twig(z, backend)


@lru_cache(maxsize=4)
def _western(masks, backend):
    turns = len(masks)+1
    last = turns*PERIOD+GATE
    depth = 101*(36*last//101+1)-10*last
    west = _terminal(backend)
    for mask in reversed(masks+(0,)):
        west = _turn(mask, west, backend)
    assert len(west) == last+PORT
    # To extend the western installation quickly, take the rightmost
    # temporal column on a dummy 00 input and reconstruct to the west.
    # The receiver programs and common western strip ignore input bits.
    seed = Row(west+_word(PACKETS[0], 8), -last)
    border = PORT+7
    points = [(t, border, 1) for t in range(last)]
    points.append((last, 0, border+1))
    _, history = sample(seed, points, backend)
    terminal = history.pop()
    assert terminal[:2] == _clock(17, 19)
    target = terminal[::-1]+_clock(17-depth, 17)[::-1]
    data = rewind("".join(history), target, len(target), backend, drive_east=True)
    assert data.endswith(seed.data)
    assert len(data) == depth+border+1
    return data[:-8]


def board(q, b, masks=(), *, backend="auto"):
    """Exact finite patch and common tails. The extra last turn rotates."""
    masks = tuple(masks)
    if any(x not in (0, 1) for x in (q, b, *masks)):
        raise ValueError("expected a binary program")
    west = _western(masks, backend)
    return Row(west+_word(PACKETS[2*q+b], 8), PORT-len(west), left=LEFT)


def matches(column):
    """Slide all six samples over the complete supplied column."""
    n = len(column)-DECISION
    if n <= 0:
        return ()
    trace = int(column[::-1], 2)
    edge = trace ^ (trace >> 101)
    hits = edge & (edge >> 152905) & ~(edge >> 359655) & ((1 << n)-1)
    found = []
    while hits:
        found.append((hits & -hits).bit_length()-1)
        hits &= hits-1
    return tuple(found)


@dataclass(frozen=True)
class Result:
    backend: str
    packets: tuple
    children: tuple
    pins: tuple
    starts: tuple
    through: int


def replay(q, b, masks=(), *, backend="auto", flip=None):
    masks = tuple(masks)
    if flip is not None and flip not in range(len(masks)):
        raise ValueError("flip must select one of the mask admissions")
    row = board(q, b, masks, backend=backend)
    change = None if flip is None else (flip*PERIOD+ADMIT, PIN)
    last = (len(masks)+1)*PERIOD+GATE
    # All possible starts have been checked once the first comparison
    # can never differ again. The proof supplies the rest of the column.
    end = last+164+DECISION
    points = []
    for k in range(len(masks)+2):
        points.extend([(k*PERIOD, PORT, 8), (k*PERIOD+CHILD, 1733, 1)])
        if k <= len(masks):
            points.append((k*PERIOD+ADMIT, PIN, 1))
    cuts = {t: (x, width) for t, x, width in points}
    assert len(cuts) == len(points)
    windows = [(t, 0, 1) for t in range(end+1)]
    for t, x, width in reversed(points):
        windows.insert(t+1, (t, x, width))
    name, raw = sample(row, windows, backend, flip=change)
    for i, (t, _, _) in reversed(list(enumerate(points))):
        cuts[t] = raw.pop(t+1+i)
    hits = matches("".join(raw))
    packets, children, pins = [], [], []
    for k in range(len(masks)+2):
        t = k*PERIOD
        assert cuts[t] == _word(PACKETS[2*q+b], 8)
        assert cuts[t+CHILD] == str(q)
        packets.append(cuts[t][4]+cuts[t][7])
        children.append(int(cuts[t+CHILD]))
        if k <= len(masks):
            mask = masks[k] if k < len(masks) else 0
            assert cuts[t+ADMIT] == str(1 ^ q ^ mask)
            pins.append(int(cuts[t+ADMIT]))
            q, b = b, q ^ mask ^ int(k == flip)
    expected = (len(masks)*PERIOD+TEST,) if packets[-2] == "00" else ()
    assert hits == expected
    return Result(name, tuple(packets), tuple(children), tuple(pins), hits, end)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, nargs="?", default=1)
    parser.add_argument("b", type=int, nargs="?", default=0)
    parser.add_argument("--masks", default="1")
    parser.add_argument("--flip", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.q, args.b, tuple(map(int, args.masks)),
                 backend=args.backend, flip=args.flip))
