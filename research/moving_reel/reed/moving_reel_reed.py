"""A physically gated counter instruction. Sample every tick for the local alarm."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.moving_reel.needle.moving_reel_needle import word
from research.moving_reel.nine.moving_reel_nine import encode, pair
from research.moving_reel.spool.moving_reel_spool import code
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import EXAMPLE, State, validate


def frames(program, w):
    """Index the current instruction once. Emit both candidates without testing a register."""
    data = [v for g in w for v in (None, g)]+[None, None]
    q = w[-1]-2
    op, *args = program[q]
    copies = {"incX": (4, 2), "incY": (2, 4), "decX": (1, 2),
              "decY": (2, 1), "halt": (2, 2)}[op]
    for g in w[:-1]:
        data.extend([g]*copies[g])
    exits = args or [q]
    return data+[2+exits[0], 2+exits[-1]]


def frame(program, g):
    width = (len(program)+2).bit_length()+1
    flag = g is not None and g >= 2 and program[g-2][0] == "halt"
    return ("110" if flag else "000")+"".join(b+"0" for b in code(width, g))


def install(slots, *, full=False):
    """Install between fixed exteriors. The short version keeps the complete sampled cone."""
    traces = [pair(0x3da7fffeeed3da7b4 | (b << 32) | (c << 36), 0x210000001096b2d6, 66)
              for b, c in slots]
    lo = -17-2112*len(slots) if full else -100-66*len(slots)
    west = encode(traces, lo)
    assert all(west[j] == bit(246+j) for j in range(-16, 6))
    right = "".join(str(bit(263+j)) for j in range(143))
    return Row(west.data+"01010100011", lo, west.left, right)


MARK = f"{0x5554:015b}"[::-1]


def orbit(slots, backend="auto", *, full=False):
    row = install(slots, full=full)
    name, readings = sample(row, [(t, -9, 16) for t in range(66*len(slots)+67)], backend)
    dates = [t for t, s in enumerate(readings) if s[:-1] == MARK]
    assert dates == [66*i+41 for i in range(len(slots))]
    sent = [(int(readings[t-9][-2]), int(readings[t-5][-2])) for t in dates]
    assert sent == slots
    received = "".join(readings[t][-1] for t in dates)
    assert received == "".join(str(int(b and not c)) for b, c in slots)
    hits = {t for t, s in enumerate(readings) if s == MARK+"1"}
    alarms = tuple(sorted(t for t in hits if t+66 in hits))
    return name, received, alarms


class Pass(NamedTuple):
    backend: str
    frames: int
    ticks: int
    result: tuple[int, ...]
    alarms: tuple[int, ...]


def replay(program, s, backend="auto", *, full=False):
    validate(program, s)
    seq = frames(program, word(s))
    stride = len(frame(program, None))
    slots = [(int(b), i % 2) for i, g in enumerate(seq) for b in frame(program, g)]
    name, bits, alarms = orbit(slots, backend, full=full)
    # Receive every frame. There is no external even-frame filter on this output.
    out = tuple(int(bits[i+5:i+stride:2][::-1], 2) for i in range(0, len(bits), stride)
                if bits[i+3] == "1")
    after = s.step(program)
    assert out == word(after)
    assert len(alarms) == int(program[after.pc][0] == "halt")
    return Pass(name, len(seq), 66*len(slots), out, alarms)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--pc", type=int, default=0)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(EXAMPLE, State(args.pc, args.x, args.y), full=args.full))
