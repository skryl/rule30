"""Compile and run whole Wheel turns, plus the next physical child read."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom.intake.forward_loom_intake import COMMANDS, PACKETS, _dense, _under, _word
from research.forward_loom.wheel.forward_loom_wheel import GUIDE, PERIOD, PORT, WORDS
from research.hidden_tile.mast.hidden_tile_mast import CLOCK, wall
from research.hidden_tile.spruce.hidden_tile_spruce import CONTROL, TICKS
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row
from research.two.five_maps.two_five_maps import codes, compile_map

STOCK = 863665196630573900275863889223
FACE = 0x18b65587fb14c79d0827deefb54054d8268d29083628a13c09150d77ab2f
EDGES = 0xcd8cdb0e5b0e58d8d999b359b30e63999999b333333996c3633636366cccc336366c3b3336e58cccccc3
INJECT = (2, 3, 0, 1)
PIN = PORT + 12
ADMIT = PERIOD - 11
WRITE = 15977
CHILD = 16075


def _static(table):
    return tuple(codes(compile_map(table)))


@lru_cache(maxsize=1)
def _clock():
    """The common 7376-tick guard pair trace from Twig.clock."""
    a, b = CLOCK, 0
    cols = []
    for _ in range(7376):
        cols.append(a)
        a, b = ((a >> 1) | ((a & 1) << 13)) ^ (a | b), a
    return tuple(((cols[7375-t] >> (t % 14)) & 1)
                 + 2*((cols[7374-t] >> (t % 14)) & 1) for t in range(7375))+(0,)


@lru_cache(maxsize=2)
def _rise(warm, push):
    """Batch Pine.put by recording its high frame, as in _dense."""
    high = 0
    for t in range(warm+push):
        d = (0x42 >> (t % 10) if t < warm else CONTROL >> (t-warm)) & 1
        high = _evolve((high << 2) | d, 1)
    return _word(high, 2*(warm+push))


def _lift(future, warm, push, backend):
    return _under(future+_rise(warm, push), warm+push, (0,), backend)


def _twig(future, backend):
    """A direct Twig turn with identity output, including its two raw jobs."""
    y = _dense((195167, 496229)+_static((4, 0, 1, 2, 0)), future, backend)
    assert y[-9:] == _word(190, 9)
    z = _under(y[:-9], 7376, _clock(), backend)+_word(wall(7376), 7376)+_word(0xAC6, 13)
    z = _lift(z, 14000, TICKS, backend)
    result = _dense(COMMANDS+(136937,), z, backend)
    assert len(result) == len(future)+39485
    return result


def _stock(j, t):
    return (STOCK >> ((95+j+11*t) % 101)) & 1


def _flight(n, mapping, future, backend):
    """Ivy.loader at distance n, with an arbitrary map on the four packets."""
    table = tuple((0, 1, 2, 4)[mapping[s]] for s in (0, 0, 3, 1, 2))
    y = _dense((340051, 265886)+_static(table), future, backend)
    z = _under(y, 168, tuple((EDGES >> (2*t)) & 3 for t in range(168)), backend)
    rail, date = -190-9*n, 179+10*n
    pairs = tuple(_stock(rail-2, 86+t)+2*_stock(rail-1, 86+t) for t in range(101))
    z = _under(z+_word(FACE, 242)[:240], date, pairs, backend)
    z += "".join(str(_stock(j, 86)) for j in range(rail-2, -12))+_word(0xE1C, 12)
    z = _lift(z, 800, 0, backend)
    result = _dense(_static((3, 4, 1, 3, 0))+(136937,), z, backend)
    assert len(result) == len(future)+2469+9*n
    return result


def _turn(mask, future, backend):
    bars = tuple((0x3998EC >> (2*t)) & 3 for t in range(11))
    lead = tuple(_evolve(GUIDE, t) & 3 for t in range(8))
    p = _under(_under(future, 11, bars, backend), 8, lead, backend)+_word(GUIDE, 30)
    p = _flight(1034, INJECT, p, backend)
    mapping = tuple(2*(i & 1)+((i >> 1) ^ mask) for i in range(4))
    result = _twig(_flight(16999, mapping, p, backend), backend)
    assert len(result) == len(future)+PERIOD
    return result


@lru_cache(maxsize=12)
def _western(masks, backend):
    if not masks:
        return _twig("", backend)
    return _turn(masks[0], _western(masks[1:], backend), backend)


def board(q, b, masks=(1, 0), *, backend="auto"):
    """Shared finite western strip and an eight-cell packet on zero exterior."""
    masks = tuple(masks)
    if any(x not in (0, 1) for x in (q, b, *masks)):
        raise ValueError("expected binary state and XOR masks")
    west = _western(masks, backend)
    return Row(west+_word(PACKETS[2*q+b], 8), PORT-len(west))


def packed_west(masks=(1, 0), *, backend="auto"):
    """(first site, bytes), earliest cell in each byte's least significant bit.

    The strip ends immediately before PORT, with zero padding in the last byte.
    Append PACKETS[2*q+b] at bit offset PORT-first, not at a byte boundary.
    """
    seed = board(0, 0, masks, backend=backend)
    west = seed.data[:-8]
    return seed.start, int(west[::-1], 2).to_bytes((len(west)+7)//8, "little")


def windows(turns):
    for k in range(turns+1):
        t = PERIOD*k
        yield t, PORT, 8
        yield t+WRITE, 1640, 1
        yield t+CHILD, 1733, 1
        if k == turns:
            break
        for d in (0, 101, 884, 152905, 153006):
            yield t+24616+d, 0, 1
        yield t+194945, PORT, 8
        yield t+PERIOD-19, PORT+11, 8
        yield t+ADMIT, PORT-11, 24


@dataclass(frozen=True)
class Result:
    backend: str
    packets: tuple
    children: tuple
    active_low: tuple
    detector: tuple
    samples: tuple


def replay(q, b, masks=(1, 0), *, flip=None, backend="auto"):
    """Run one unbroken orbit. Optionally invert admission number flip (zero-based)."""
    masks = tuple(masks)
    if flip is not None and flip not in range(len(masks)):
        raise ValueError("the requested diagnostic admission is outside the replay")
    row = board(q, b, masks, backend=backend)
    change = None if flip is None else (flip*PERIOD+ADMIT, PIN)
    points = tuple(windows(len(masks)))
    name, bits = sample(row, points, backend, flip=change)
    packets, children, pins, detector = [], [], [], []
    words = iter(bits)
    for k in range(len(masks)+1):
        packet, writer, child = next(words), next(words), next(words)
        assert packet == _word(PACKETS[2*q+b], 8)
        assert writer == child == str(q)
        packets.append(packet[4]+packet[7])
        children.append(int(child))
        if k == len(masks):
            break
        a, c, e, f, g = (next(words) for _ in range(5))
        hit = a != c and a != e and f != g
        assert hit == (q == b == 0)
        detector.append(hit)
        home, recoded, receiver = next(words), next(words), next(words)
        item = q ^ masks[k]
        assert home == _word(PACKETS[2*b+item], 8)
        assert recoded == _word(PACKETS[INJECT[2*b+item]], 8)
        assert receiver == _word(WORDS[b], 23)+str(item ^ 1)
        pins.append(int(receiver[-1]))
        q, b = b, item ^ int(k == flip)
    return Result(name, tuple(packets), tuple(children), tuple(pins), tuple(detector),
                  tuple(zip(points, bits)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("q", nargs="?", type=int, default=1)
    parser.add_argument("b", nargs="?", type=int, default=0)
    parser.add_argument("--masks", default="10")
    parser.add_argument("--flip", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    result = replay(args.q, args.b, map(int, args.masks), flip=args.flip, backend=args.backend)
    print("backend", result.backend, "packets", *result.packets)
    print("child reads", *result.children, "pin before edits", *result.active_low)
    for (tick, site, width), sample_bits in result.samples:
        print(f"{tick:>7} {site:>6} {sample_bits}")
