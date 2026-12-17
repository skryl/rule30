"""Three stationary Picket sites and a two-hop alarm on one Rule 30 orbit."""
from argparse import ArgumentParser
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def seed(a, b=None, suffix=""):
    if a not in (0, 1) or b not in (0, 1, None):
        raise ValueError("supply one or two bits")
    if b is None:
        word, width = 0x1487efd | (a << 16), 26
    else:
        word, width = 0x12e17efd | (a << 19) | (b << 20), 33
    return Row(f"{word:0{width}b}"[::-1]+binary(suffix), 0, "1111101")


def replay(a, b=None, suffix="", *, flip_visit=None, backend="auto", ticks=384):
    row = seed(a, b, suffix)
    direct = b is None
    accepted = not a and (direct or bool(b))
    at = 8 if direct else 9
    hit = (76 if direct else 80) if accepted else None
    change = None
    if flip_visit is not None:
        if flip_visit < at or ((direct or accepted) and flip_visit != at):
            raise ValueError("the delayed diagnostic needs a rejected two-input run")
        change = (4*flip_visit, 9)
        if accepted:
            hit = None
        elif direct:
            hit = 64
        else:
            hit = 4*flip_visit+(32 if flip_visit % 2 == 1-a else 48)
        ticks = max(ticks, 4*flip_visit+64)
    if ticks < 84:
        raise ValueError("sample at least 84 ticks")
    source = 0 if direct else 4
    windows = sorted([(t, 0, 1) for t in range(ticks)] +
                     [(t, 2, 1) for t in range(0, ticks, 4)] +
                     [(t, 9, 1) for t in range(0, 4*at+1, 4)] +
                     [(source, 16, 1)])
    name, words = sample(row, windows, backend, flip=change)
    trace, lower, mid, first = ["".join(w for (_, i, _), w in zip(windows, words) if i == j)
                                for j in (0, 2, 9, 16)]
    if first != str(a if direct else int(not (a or b))):
        raise AssertionError(("source", first))
    if mid != "1"*at+str(int(not accepted)):
        raise AssertionError(("middle", mid))
    if trace.find("101") != (-1 if hit is None else hit):
        raise AssertionError(("report", hit))
    if lower.find("0") != (-1 if hit is None else hit//4):
        raise AssertionError(("arrival", hit))
    length = ticks if hit is None else hit
    if trace[:length] != ("1001"*ticks)[:length]:
        raise AssertionError("early break")
    return name, int(first), int(mid[-1]), hit


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("a", type=int, choices=[0, 1])
    cli.add_argument("b", type=int, choices=[0, 1], nargs="?")
    cli.add_argument("--suffix", default="")
    cli.add_argument("--flip-visit", type=int)
    args = cli.parse_args()
    print(replay(args.a, args.b, args.suffix, flip_visit=args.flip_visit))
