"""Independent raw Queue jobs controlling the stationary 13-tick clock.

Use literal input triples 000, 100 and 001. Assembly never looks ahead or
chooses a first occupied slot. The separate source check is for comparison.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, slab
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step
from research.compass_queue.overview.compass_queue import evolve
from research.general.rule30.rule30 import Program
from research.watch_head_canal.parity.watch_head_canal_parity import fit_trace

PROGRAM = Program(("1", "01", "0"))
HEADER = 0xD9E592D44CA
SEED = {
    "100": 0x6D2976708791790530FB837E19E380950E13A0B37DC50E609392759D8F96BD6EB29634C72449E60494CF40BC9F95BF76BC9CDFDA5051EBD33697AB6E9A3184E8746EC367964B51329C,
    "001": 0x6CF2C969684DDD194DBDEE68E07A4211D69845F39D2976760E72F789C989CF086F3F6F38CE50E090E6B9EC98FC9D4713F683F2B4DE09620F4BA18F9B88BC5968746EC367964B51329C,
}


def triples(word):
    xs = tuple(word[i:i+3] for i in range(0, len(word), 3))
    if any(x != "000" and x not in SEED for x in xs):
        raise ValueError("expected complete 000, 100 or 001 triples")
    return xs


def cut(i):
    return 533*(1+3*i+9*i*(i-1)//2)


def site(i):
    return cut(i)+533*(2+8*i)


def date(i):
    return 506+104*i+1677*(site(i)//533)


@lru_cache(maxsize=128)
def tile(i, x):
    """Starting at cut(i)+1, invert the local profile against a blank right ray."""
    if i < 0:
        raise ValueError("negative slot")
    if x == "000":
        return slab(3+9*i)
    if x not in SEED:
        raise ValueError("invalid triple")
    t = 104*i
    width = site(i)+50-cut(i)-t
    pad = 1+8*i
    output = slab(pad) | (SEED[x] << (533*pad))
    return fit_trace([0]*t, output >> t, width)


def install(word):
    """Bit zero is site 1. The west through 0 is periodic, the east ends in zeros."""
    return slab(1) | sum(tile(i, x) << cut(i)
                         for i, x in enumerate(triples(word)+("001",)))


def samples(initial, slots):
    """Read every finite input job by ordinary forward evolution of local cones."""
    for i in range(slots):
        t = 104*i
        x = (initial >> (site(i)+6-t)) & ((1 << (244+2*t))-1)
        y = evolve(x, t)
        tag = "".join(str((y >> j) & 1) for j in (37, 31, 13))
        high = (y >> 37) & 1
        child = 98 if high else 6
        for d, phase, lower in ((0, 4*high, 23), (child, 102 if high else 6, 16 if high else 23)):
            z = evolve(y, d)
            mask = (1 << 41)-(1 << lower)
            if (z ^ evolve(HEADER, phase)) & mask:
                raise AssertionError(("raw parse band", i, d))
            if (not d or tag != "000") and (evolve(z, 1) >> 41) & 15 != 5:
                raise AssertionError(("raw table", i, d))
        value = (z >> 30) & 1
        if value != high:
            raise AssertionError(("end cell", i))
        yield tag, None if tag == "000" else str(value)


class Result(NamedTuple):
    first_0010: int | None
    first_loss: int | None
    first_000: int | None


def observe(initial, ticks, edit=None):
    """Read only the fixed face. A diagnostic is one absolute (tick, site)."""
    if edit is not None and (edit[0] < 0 or edit[0] > ticks or edit[1] <= 0):
        raise ValueError("diagnostic outside replay")
    if initial < 0 or ticks < 0:
        raise ValueError("negative row or time")
    row, origin = load(initial & ((1 << ticks)-1), ticks)
    history = [None]*13
    lows = 0
    for t in range(ticks+1):
        if edit is not None and t == edit[0]:
            row ^= 1 << (origin+edit[1])
        face = (row >> (origin-3)) & 15
        bit = face >> 3
        lows = 0 if bit else lows+1
        loss = t >= 13 and bit != history[t % 13]
        if loss or face == BREAK or lows == 3:
            if not (loss and face == BREAK and lows == 3):
                raise AssertionError(("detectors disagree", t, face))
            return Result(t, t, t)
        if face != NORMAL[t % 13]:
            raise AssertionError(("unexpected clock face", t, face))
        history[t % 13] = bit
        row = step(row)
    return Result(None, None, None)


def source(word):
    """Check the promised source trajectory separately from the installation."""
    triples(word)
    states = PROGRAM.states(word, 6*len(word)+10)
    first = ""
    seen = set()
    for k, (phase, w) in enumerate(states):
        if k == len(word):
            first = w
        if not w:
            return first, "empty", k
        if (phase, w) in seen:
            return first, "cycle", k
        seen.add((phase, w))
    return first, "undetermined", None


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", help="raw binary tape, e.g. 000100001")
    p.add_argument("--ticks", type=int, default=25000)
    p.add_argument("--edit", type=int, nargs=2, metavar=("TICK", "SITE"))
    args = p.parse_args()
    initial = install(args.word)
    read = list(samples(initial, len(args.word)//3))
    print("local triples", "".join(x for x, _ in read))
    print("local end bits", "".join(y for _, y in read if y is not None))
    print("source sweep and outcome", source(args.word))
    print("stationary replay through", args.ticks, observe(initial, args.ticks, args.edit))
