"""Compile arbitrary unary maps on the eight-state arithmetic register.

Commands are prepared from the maps and the header, never from their
intermediate values. Each command restores the raw nine-ray frame.
Use the ordinary runner to observe all map boundaries on a single row.
"""

from argparse import ArgumentParser
from copy import copy
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch import KEEP, Command, record
from research.track.spool.spindle_portal_shade_latch_rotor import (
    COMMANDS, _header, state,
)

ACTS = {
    **COMMANDS,
    "Q": Command(
        129, 0xb3c61d230ce5253b9eba16b8c0059484,
        "121212122120020201222020020202020212121202001220002122012201220212012121202012212020122",
        "20756413",
    ),
    "T": Command(
        135, 0x142d0585207d7a2e8526e59ae4b4aa0044,
        "0202021212122221200121202020202020212122000202001220002122012201220212012121202012212020122",
        "23146570",
    ),
    "R": Command(
        102, 0x11b484eccd8c84fcd0cda08fc4,
        "1202020202020212122000202001220002122012201220212012121202012212020122",
        "76307254",
    ),
}

# (command prefix, number of terminal advances). Identity, unordered
# transpositions in lexicographic order, then the directed merges.
# Each word consumes 549 rays and 372 ticks.
SLOTS = (
    ("AAAPPAPATPAAQ", 8),
    ("APAAPAAQAAAQAPP", 8),
    ("AAAPAQAPPAAAPQ", 9),
    ("APAAPAPPAQAAAQ", 9),
    ("PAAATPPPAAT", 8),
    ("AAPAAQAAAQAPPAP", 8),
    ("AAQAAPAAPAPPAQ", 9),
    ("PAQAAAQAAPAAPAP", 8),
    ("AQAAAQAAPAAPAPP", 8),
    ("AAPAQAPPAAAPQ", 10),
    ("PAAPAPPAQAAAQ", 10),
    ("AAPPTPAAATP", 8),
    ("APAAQAAAQAPPAP", 9),
    ("AAAAPAQAPPAAAPQ", 8),
    ("QAAAQAAPAAPAPP", 9),
    ("APAQAPPAAAPQ", 11),
    ("APAAPAAAAAAQAAAAAAAQAPP", 0),
    ("AAAAPAQAAAPPAPQ", 8),
    ("AAPAAPAPPAQAAAQ", 8),
    ("AAAAPAQAAAPAAAAAAPAAPAQ", 0),
    ("PAAAAAAQPAAAPPQ", 8),
    ("AAAPAAQQAAAPAAPAAAAAAAP", 0),
    ("AAAAAAQPAAAPPQP", 8),
    ("AAAAAAPAAPQAAAPAAAAAPAQ", 0),
    ("AAAAAPATPAAATAAPAAP", 0),
    ("AAAPAAQAAAQAAPAAAAAAAPP", 0),
    ("AAPAPPAQAAAQAAP", 8),
    ("AAAQAAPAAPAPPAQ", 8),
    ("APAPPAQAAAQAAP", 9),
    ("AAAPAAAAQAAPAAARAAAAAAQ", 5),
    ("AAPAPAPRAAAAAP", 60),
    ("AAAAAPQAAPAAARAAQ", 11),
    ("AAAARPAPAAPAAAAAAP", 56),
    ("ATARAAAATAAPAAP", 9),
    ("APAPRAAAAAPAAAAAAP", 56),
    ("AAAQAAPAAARAAAAAAQP", 9),
    ("AAQAAPAAARAAAAAAQP", 10),
    ("AAPAAAAQAAPAAARAAAAAAQ", 6),
    ("APAPAPRAAAAAP", 61),
    ("AAPAATARAAAATAAP", 8),
    ("AAARPAPAAPAAAAAAP", 57),
    ("TARAAAATAAPAAP", 10),
    ("PAPRAAAAAPAAAAAAP", 57),
    ("AAAAPAAAAAAPAPAPR", 57),
    ("AQAAPAAARAAAAAAQP", 11),
    ("APAAAAQAAPAAARAAAAAAQ", 7),
    ("PAPAPRAAAAAP", 62),
    ("APAATARAAAATAAP", 9),
    ("AARPAPAAPAAAAAAP", 58),
    ("AAAAAAATARAAAATAAPAAP", 3),
    ("AAAAAATARTAAPAAP", 8),
    ("AAAPAAAAAAPAPAPR", 58),
    ("QAAPAAARAAQP", 16),
    ("PAAAAQAAPAAARAAAAAAQ", 8),
    ("PAAAAARAAAAAPAAAAAAPAAP", 51),
    ("QAAAAAAARAAAAAAPAAQP", 8),
    ("ARPAPAAPAAAAAAP", 59),
    ("RAAAAAPAAAAAAPAPAP", 56),
    ("AAAAATARTAAPAAP", 9),
    ("AAPAAAAAAPAPAPR", 59),
    ("AAAAAAAQAAPAAARAAQP", 9),
    ("AAAAAAAPAAAAQAAPAAARAAAAAAQ", 1),
    ("AAAAAAPAPAPRAAAAAP", 56),
    ("APQAAPAAARAAQ", 15),
    ("PQAAPAAARAAQ", 16),
    ("APRAAAAAPAAAAAAPAP", 56),
    ("AAAATARTAAPAAP", 10),
    ("APAAAAAAPAPAPR", 60),
    ("AAAAAAQAAPAAARAAQP", 10),
    ("AAAAAAPAAAAQAAPAAARAAAAAAQ", 2),
    ("AAAAAPAPAPRAAAAAP", 57),
    ("AAAAPAPAPRAAAAAP", 58),
    ("AAAAAAAPQAAPAAARAAQ", 9),
    ("PRAAAAAPAAAAAAPAP", 57),
    ("AAATARTAAPAAP", 11),
    ("PAAAAAAPAPAPR", 61),
    ("AAAAAQAAPAAARAAQP", 11),
    ("AAAAAPAAAAQAAPAAARAAAAAAQ", 3),
    ("AAAAPAAAAQAAPAAARAAAAAAQ", 4),
    ("AAAPAPAPRAAAAAP", 59),
    ("AAAAAAPQAAPAAARAAQ", 10),
    ("AAAPAAAARPAPAAP", 59),
    ("AATARAAAATAAPAAP", 8),
    ("AAPAPRAAAAAPAAAAAAP", 55),
    ("AAAAQAAPAAARAAAAAAQP", 8),
)
LABELS = "01234567"


def slot(a, b, swap):
    if a not in range(8) or b not in range(8):
        raise ValueError("expected two labels in 0..7")
    if a == b:
        return SLOTS[0]
    if swap:
        i, j = sorted((a, b))
        return SLOTS[i*(15-i)//2+j-i]
    return SLOTS[29+7*a+b-(b > a)]


def rows(swap):
    """Generate the eight packed Lean table rows, low-order symbol first."""
    for a in range(8):
        row = 0
        for b in range(8):
            s, n = slot(a, b, swap)
            assert len(s) <= 28 and n < 4096
            word = sum(("APQTR".index(c)+1) << (3*i) for i, c in enumerate(s))
            row |= (word | n << 84) << (96*b)
        yield row


def compile_map(table):
    """Use the same forward normalization as Control.build."""
    if len(table) != 8 or set(table)-set(LABELS):
        raise ValueError("each map has eight output digits in 0..7")

    def build(f, j):
        if j == 8:
            return ""
        k = f[j]
        swap = k not in f[:j]
        s, count = slot(j, k, swap)
        word = s+"A"*count
        if swap:
            tail = tuple(k if x == j else j if x == k else x for x in f)
            return build(tail, j+1)+word
        return word+build(f, j+1)

    return build(tuple(map(int, table)), 0)


def prepare(m, flag, code):
    if m < 0 or flag not in (0, 1) or set(code)-ACTS.keys():
        raise ValueError("expected a length, Boolean flag and commands in APQTR")
    c = copy(_header(m, flag))
    for key in code:
        op = ACTS[key]
        c.append(op.word, op.width, op.trace[::-1])
    return c


@lru_cache(maxsize=24)
def _hardware(m, flag, maps):
    code = "".join(map(compile_map, maps))
    c = prepare(m, flag, code)
    assert (c.width, c.depth) == (268+4392*len(maps), 203+495*m+2976*len(maps))
    return f"{c.word:0{c.width}b}"


def install(data, flag, maps):
    if set(data)-set("01"):
        raise ValueError("expected binary data")
    tail = _hardware(len(data), flag, tuple(maps))
    bits = tail+"".join(record(b) for b in reversed(data))+f"{KEEP:019b}000"
    return Row(bits, 1-len(bits), "0", "0")


def frame(m, j):
    tick = 203+495*m+2976*j
    ray = 281+713*m+4392*j
    return tick, tick-ray-8, 9


def replay(data, flag, maps, backend="auto", *, flip=None):
    """Optional diagnostic (stage, offset) changes one live bit after sampling."""
    maps = tuple(maps)
    row = install(data, flag, maps)
    edit = None
    if flip is not None:
        stage, offset = flip
        if not 0 <= stage < len(maps) or offset not in (0, 1):
            raise ValueError("expected an input stage and offset 0 or 1")
        t, x, _ = frame(len(data), stage)
        edit = (t, x+8-offset)
    return sample(row, [frame(len(data), j) for j in range(len(maps)+1)],
                  backend, flip=edit)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("data")
    p.add_argument("flag", type=int, choices=(0, 1))
    p.add_argument("maps", nargs="*")
    p.add_argument("--flip", type=int, nargs=2, metavar=("STAGE", "OFFSET"),
                   help="separate diagnostic, offset 1 for even labels, 0 for odd")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    engine, words = replay(args.data, args.flag, args.maps, args.backend, flip=args.flip)
    print(engine)
    for j, w in enumerate(words):
        t, x, _ = frame(len(args.data), j)
        try:
            label = state(w)
        except ValueError:
            label = "outside the register"
        print("tick", t, "sites", x, "to", x+8, "word", w, "state", label)


if __name__ == "__main__":
    main()
