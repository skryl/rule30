"""Two binary registers steering one another on a blank background."""
import argparse

from research.general.coupled import coupled

CONTROL = 0x49E


def weave(x, y):
    return ((x & 1) | (y & 1) << 1, (x >> 1) | (y & 2))


def step(op, x, y):
    return weave(*coupled.step(op, *weave(x, y)))


def state(op, x, y):
    return coupled.state(op, *weave(x, y))


def run(op, x, y, count=16, backend="auto"):
    for t, a, b, raw in coupled.run(op, *weave(x, y), count, backend):
        assert ((int(raw[5]) | int(raw[2]) << 1),
                (int(raw[4]) | int(raw[0]) << 1)) == weave(a, b)
        yield t, *weave(a, b), raw


def compare(groups=1, backend="auto"):
    """Two independent edits applied after the first and second writes."""
    ordinary = list(run(CONTROL, 0, 0, 16*groups, backend))
    y = list(run(CONTROL, 1, 2, 16*groups-1, backend))
    x = list(run(CONTROL, 0, 1, 16*groups-2, backend))
    for j, altered, pos in ((1, y, 4), (2, x, 2)):
        before, after = ordinary[j][3], altered[0][3]
        assert [i for i, (a, b) in enumerate(zip(before, after)) if a != b] == [pos]
    for k in range(groups):
        i = 16*k+3
        assert ordinary[i-1][1:3] == (2, 1)
        assert y[i-2][1:3] == (2, 2)
        assert x[i-3][1:3] == (0, 1)
        yield ordinary[i][0], ordinary[i][1:3], y[i-1][1:3], x[i-2][1:3]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", nargs="?", default="49e", type=lambda v: int(v, 16))
    parser.add_argument("x", nargs="?", type=int, default=0)
    parser.add_argument("y", nargs="?", type=int, default=0)
    parser.add_argument("--rounds", type=int, default=16)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    if args.compare:
        print("    tick    ordinary    changed Y    changed X")
        for tick, a, b, c in compare(max(1, args.rounds//16), args.backend):
            print(f"{tick:8d}      {a}       {b}       {c}")
    else:
        print("    tick  X  Y  raw cells")
        for t, x, y, raw in run(args.op, args.x, args.y, args.rounds, args.backend):
            print(f"{t:8d}  {x}  {y}  {raw}")
