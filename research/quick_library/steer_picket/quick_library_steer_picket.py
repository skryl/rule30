"""A pulse generated at one stationary Rule 30 site gates the next station."""
from argparse import ArgumentParser
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def seed(a, b=None, suffix=""):
    if a not in (0, 1) or b not in (0, 1, None):
        raise ValueError("supply one or two bits")
    word = (0x1ffc2fd if b is None else 0x2e4c2fd | (b << 13)) | (a << 12)
    return Row(f"{word:026b}"[::-1]+binary(suffix), 0, "1111101")


def replay(a, b=None, suffix="", edit=False, backend="auto", ticks=384):
    if ticks < 72:
        raise ValueError("sample at least 72 ticks")
    if b is None:
        expected = 48 if bool(a) != bool(edit) else None
    else:
        expected = None if edit else (None, 36, 48, 68)[2*a+b]
    windows = sorted([(t, 0, 1) for t in range(ticks)] +
                     [(t, 2, 1) for t in range(0, ticks, 4)] +
                     [(0, 9, 1), (4, 9, 1)])
    name, words = sample(seed(a, b, suffix), windows, backend, flip=(4, 9) if edit else None)
    trace, inputs, upstream = ["".join(w for (_, i, _), w in zip(windows, words) if i == j)
                               for j in (0, 2, 9)]
    if upstream != "1"+str(int(not (a or b))):
        raise AssertionError(("upstream", upstream))
    found = trace.find("101")
    low = inputs.find("0")
    if (found, low) != ((-1, -1) if expected is None else (expected, expected//4)):
        raise AssertionError(("alarm", found, low, expected))
    limit = expected if expected is not None else ticks
    if trace[:limit] != ("1001"*ticks)[:limit]:
        raise AssertionError("first break")
    return name, int(upstream[1]), expected


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("a", type=int, choices=[0, 1])
    cli.add_argument("b", type=int, choices=[0, 1], nargs="?")
    cli.add_argument("--suffix", default="")
    cli.add_argument("--edit", action="store_true")
    args = cli.parse_args()
    print(replay(args.a, args.b, args.suffix, args.edit))
