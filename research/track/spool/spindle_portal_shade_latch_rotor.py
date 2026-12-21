"""Read a saturated count, an independent flag and all eight-state frames on one orbit.

A advances by 1 modulo eight. P performs a second permutation. The
data bits and flag only select raw initial cells. The command string
is installed as a whole before the Rule 30 run begins.
"""
from argparse import ArgumentParser
from copy import copy
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_race import PULSE, _Compiler
from research.general.grid_revisit.grid_revisit_clock_rail_restart import KEEP
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade import CLOCK, PLATE
from research.track.spool.spindle_portal_shade_binary import record
from research.track.spool.spindle_portal_shade_latch import SUM, TRACE, Command

WORDS = (93, 461, 115, 476, 95, 460, 113, 477)
ENCODE = ((3, 1, 2, 4), (0, 6, 7, 5))
FRONT = ((0x3772BA, 22), (0x6ED3A8, 23))
DOCK = "202012202122012"
PORT = (
    (0x2AF178FCCBC9BC0CE, 67, "1212121212220202021200212222222012202121222"),
    (0x739B74F59E848069, 66, "0121201212012201220122121212222121212120122"),
)
COMMANDS = {
    "A": Command(3, 4, "22", "12345670"),
    "P": Command(60, 0xFD2CF9043493594, "20002122012201220212012121202012212020122",
                 "25076341"),
}


def _check(m, flag, code):
    if m < 0 or flag not in (0, 1) or set(code)-COMMANDS.keys():
        raise ValueError("expected a nonnegative count, a Boolean flag and commands in AP")


@lru_cache(maxsize=12)
def _header(m, flag):
    c = _Compiler()
    c.append(0, 0, PULSE*(33*m)+PULSE[:4])
    c.append(PLATE[0], 89, CLOCK[::-1]*4)
    c.append(SUM, 90, TRACE[::-1])
    c.append(*FRONT[flag], DOCK[::-1])
    word, width, history = PORT[flag]
    c.append(word, width, history[::-1])
    return c


def prepare(m, flag, code):
    """Install a finite script. Independent of all m input records."""
    _check(m, flag, code)
    c = copy(_header(m, flag))
    for key in code:
        op = COMMANDS[key]
        c.append(op.word, op.width, op.trace[::-1])
    return c


@lru_cache(maxsize=32)
def hardware(m, flag, code):
    c = prepare(m, flag, code)
    return f"{c.word:0{c.width}b}"


def install(data, flag, code):
    if set(data)-set("01"):
        raise ValueError("expected binary data")
    tail = hardware(len(data), flag, code)
    bits = tail+"".join(record(b) for b in reversed(data))+f"{KEEP:019b}000"
    return Row(bits, 1-len(bits), "0", "0")


def frames(m, code):
    """Yield (tick, site of the western cell, width) in execution order."""
    _check(m, 0, code)
    t, d = 203+495*m, 281+713*m
    yield t, t-d-8, 9
    for key in code:
        op = COMMANDS[key]
        t += len(op.trace)
        d += op.width
        yield t, t-d-8, 9


def replay(data, flag, code, backend="auto"):
    row = install(data, flag, code)
    m = len(data)
    t = 145+495*m
    engine, raw = sample(row, [(t, t-(200+713*m), 2), *frames(m, code)], backend)
    return engine, raw[0], tuple(raw[1:])


def state(word):
    return WORDS.index(int(word, 2))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("data")
    p.add_argument("flag", type=int, choices=(0, 1))
    p.add_argument("code")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    engine, pair, windows = replay(args.data, args.flag, args.code, args.backend)
    print(engine, "carry and complemented count bit", pair)
    for (t, x, _), word in zip(frames(len(args.data), args.code), windows):
        print("tick", t, "sites", x, "to", x+8, "word", word, "state", state(word))


if __name__ == "__main__":
    main()
