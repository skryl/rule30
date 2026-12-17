"""Direct generation-sum installer for active binary parity data.

The check compares it with an independent cyclic-tag execution. Lean
proves the full Rule 30 orbits, all ticks and one-cell diagnostics.
"""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.compass_bell_seven_sound.current.compass_bell_aperture_seven_sound_current import date
from research.compass_bell_seven_sound.envelope.compass_bell_aperture_seven_sound_envelope import extend
from research.compass_bell_seven_sound.frame.compass_bell_aperture_seven_sound_frame import FACTOR
from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import binary
from research.watch_head_canal.layers.watch_head_canal_layers import expand, inspect
from research.watch_head_canal.parity.watch_head_canal_parity import PARITY, tape

PROGRAM = extend(PARITY, 0)
PERIOD = FACTOR << len("".join(PROGRAM.rules))


class Layout(NamedTuple):
    count: int
    entry: int
    ray: int
    time: int
    offset: int
    first: int


def raw(d, word):
    if d < 0:
        raise ValueError("negative depth")
    back = "".join("01"+str(int(a)^1)+"00100" for a in binary(word))
    v = tape(word)+back+"01000100"
    for _ in range(d):
        v = expand(v)
    return v


def prepare(v):
    """Only the literal initial tape enters the installer."""
    s = inspect(v)
    upper = 8 << (3*s.count)
    if s.strobe > upper:
        raise ValueError("outside one-bit answer layout")
    t = PERIOD*s.strobe
    offset = 40*13*(1 << 11)*(upper-s.strobe)
    return Layout(s.count, launch(0, v), 40*PERIOD*upper+320, t, offset, date(t, offset))


def check(d, word):
    v = raw(d, word)
    a = prepare(v)
    width = 16*len(word)+12
    earlier = (len(v)-width)//3
    if (len(v) != 4**d*width or a.count != 4*earlier+24*len(word)+16
            or a.ray+a.time != 41*(a.time+7+13*a.offset)+33):
        raise AssertionError("timing or position")
    writes = 0
    base = PARITY.states(v, a.count)
    live = PROGRAM.states(v, a.count+1)
    for i, state in enumerate(base):
        phase, data = state
        if next(live) != state:
            raise AssertionError("premark history changed")
        if i == 4*earlier and data != raw(0, word):
            raise AssertionError("incorrect restoration")
        if i < a.count:
            if phase == 0 and data.startswith("1"):
                raise AssertionError("unexpected earlier mark")
            writes += bool(data[0] == "1" and PROGRAM.rules[phase])
    answer = word.count("1") % 2
    if (i != a.count or writes != earlier+6*len(word)+5
            or state != (0, str(answer))
            or a.time != PERIOD*(launch(3*i, data)-a.entry)):
        raise AssertionError("source or age")
    if answer:
        end = PERIOD*(launch(3*i+3, next(live)[1])-a.entry)
        if not a.time < a.first < a.first+98+1677*(a.time//4) < end:
            raise AssertionError("alarm outside marked command")
    return a, bool(answer)


def family(d, length):
    if length < 0:
        raise ValueError("negative data length")
    rows = [check(d, "".join(bits)) for bits in product("01", repeat=length)]
    if (len({(a.count, a.ray) for a, _ in rows}) != 1
            or len({a.time for a, _ in rows}) != 1 << length
            or len({a.first for a, _ in rows}) != 1 << length):
        raise AssertionError("common geometry or unique times")
    return rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int)
    parser.add_argument("length", type=int)
    args = parser.parse_args()
    rows = family(args.depth, args.length)
    print("inputs", len(rows), "period", PERIOD, "visits", rows[0][0].count,
          "distinct contact times", len({a.time for a, _ in rows}),
          "alarm dates", sum(b for _, b in rows))
