"""One free command per variable block, one physical packet per free bit."""

from argparse import ArgumentParser

from research.hidden_tile.difference.hidden_tile_difference import install, replay as compare
from research.general.rule30.rule30 import binary
from research.general.sparse_tag.sparse_tag import INVERT, frame, source


def field(xs):
    return "".join("0000000" + x + "000000" for x in binary(xs))


def tape(xs, ys):
    return field(xs) + frame("D") + field(ys) + frame("E")


def copied(xs, ys):
    return binary(xs) + binary(ys).translate(INVERT)


def encode(xs, ys):
    return install(copied(xs, ys), len(ys))


def replay(xs, ys, backend="auto"):
    engine, result = compare(copied(xs, ys), len(ys), backend=backend)
    trace = source(tape(xs, ys))
    if (trace.mark is None) != (result.first is None):
        raise AssertionError((xs, ys, result, trace))
    return trace, engine, result


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("x")
    cli.add_argument("y")
    cli.add_argument("--backend", default="auto", choices=("auto", "scalar", "avx2", "avx512", "python"))
    args = cli.parse_args()
    trace, engine, result = replay(args.x, args.y, args.backend)
    print("tape", tape(args.x, args.y))
    print("packets", copied(args.x, args.y), "threshold", len(args.y))
    print("source", trace.end, "first mark", trace.mark)
    print(engine, "first 010101101", result.first, "contact", result.stop)


if __name__ == "__main__":
    main()
