"""Feed a physical Rule 110 result into a fresh Rule 110 gate in Rule 30."""
from argparse import ArgumentParser
from itertools import product

from research.hidden_tile.holly.hidden_tile_holly import word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

BRIDGE = 0x149F50F299CC1CA22914
GUARD = 0x1F1925DF179D
TAGS = (0x75A4FAE, 0x6839FCA, 0xE668490, 0xF5A15E0)


def rule(a, b, c):
    return 110 >> (4*a+2*b+c) & 1


def data(a, b, c):
    return f"{c}00{b}00{a}"


def station(a, b, c, s):
    return word(7234849 ^ s, 24) + data(a, b, c)


def board(a, b, c, u, v, s, left="0", right="0"):
    head = word(TAGS[2*u+v]+s, 30)
    frame = head + word(BRIDGE, 78) + station(a, b, c, 1) + word(GUARD, 45)
    return Row(frame, -132, left, right)


def replay(a, b, c, u, v, s, *, diagnostic=False, backend="auto", left="0", right="0"):
    row = board(a, b, c, u, v, s, left, right)
    windows = [(0, -24, 31), (11, -1, 1), (77, -55, 31), (88, -32, 1),
               (92, -40, 7)]
    f = rule(a, b, c)
    g = f ^ int(diagnostic)
    out = rule(g, u, v)
    want = [station(a, b, c, 1), str(f), station(g, u, v, s), str(out), data(u, v, s)]
    mode, actual = sample(row, windows, backend, flip=(11, -1) if diagnostic else None)
    if want != actual:
        raise AssertionError(next((time, x, y) for time, x, y in zip(windows, want, actual)
                                  if x != y))
    return mode, f, g, out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    count = 0
    for bits in product((0, 1), repeat=6):
        for edit in (False, True):
            mode, *_ = replay(*bits, backend=args.backend, diagnostic=edit)
            count += 1
    print(f"{count} orbits via {mode}, including {count//2} diagnostic flips")


if __name__ == "__main__":
    main()
