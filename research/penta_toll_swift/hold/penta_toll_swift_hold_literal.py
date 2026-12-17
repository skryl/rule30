"""Small literal eastern preload for Swift Hold. Transport remains a hypothesis."""
from argparse import ArgumentParser
from functools import cache

from research.double_relay.bobbin_universal.double_relay_bobbin_universal import ENTRY, PROGRAM
from research.general.orbits.orbits import sample
from research.penta.counter.penta_counter import CELLS, MARKERS, Symbol, encode
from research.penta_toll_swift.hold.penta_toll_swift_hold import LENGTH, install
from research.penta_toll_swift.repeat.penta_toll_swift_repeat import Repeat, panel, toggle
from research.penta.triad.penta_triad import Token, base

X = tuple(Symbol("current", ENTRY, False, c) for c in CELLS)
Y = tuple(Symbol("current", ENTRY, True, c) for c in ("L", *MARKERS, "l"))
OPTIONS = base(X+Y)


@cache
def interpreter():
    return Repeat(PROGRAM, Token("base", Symbol("answer", ENTRY, False, "")))


def payload(x):
    """The interpreter starts at (ENTRY, x, 0). Large x gives an enormous word."""
    w = base(encode(ENTRY, x, 0))
    buf = ["0"]*(32*len(w))
    for i, a in enumerate(w):
        buf[16*(len(w)+i)+OPTIONS.index(a)] = "1"
    return "".join(buf)


def location(g):
    """Earlier raw (tick, site), using only g. One west lamp or one initial bit."""
    if g < 1:
        raise ValueError("expected a positive group")
    code = interpreter()
    j = 3*g+2
    h, residue = divmod(j, code.period)
    a = code.read(j)[0]
    if a in OPTIONS and residue == code.root(a):
        return 0, 8+16*h+OPTIONS.index(a)
    k = max(0, g-code.period//3)
    return LENGTH*(k//3)+(5, 8, 69545)[k % 3], -1


def cards(n):
    code = interpreter()

    def card(j):
        a = code.read(j)[0]
        return panel(PROGRAM, a)[0], toggle(PROGRAM, a), code.permit(j)

    return tuple(card(j) for j in range(n))


def cold(backend="auto"):
    """First enabled group with blank causal east, no extrapolation beyond that cone."""
    code = interpreter()
    assert [j for j in range(21) if code.permit(j)] == [20]
    row = install("", cards(18), backend=backend)
    points = [(t, i, 1) for g in range(1, 7)
              for t, i in ((3*LENGTH*g-344, 220), (3*LENGTH*g, 4))]
    name, values = sample(row, points, backend)
    assert values[::2] == values[1::2]
    return name, "".join(values[::2]), location(6)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cold", action="store_true")
    parser.add_argument("--x", type=int, default=3)
    args = parser.parse_args()
    if args.cold:
        print(cold())
    else:
        w = base(encode(ENTRY, args.x, 0))
        bits = payload(args.x)
        code = interpreter()
        print(len(w), "initial tokens,", len(bits), "literal cells")
        for i, token in enumerate(w):
            group = (code.period*(len(w)+i)+code.root(token))//3
            t, site = location(group)
            assert t == 0 and bits[site-8] == "1"
            print(i, token.symbol.cell, site, "-> group", group)
