"""Track a single defect in the periodic background at every tick."""

from argparse import ArgumentParser

from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import Report, line, stripe
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

FRONTS = {(j << 32) + 0x77C657C1 for j in
          (0, 2, 4, 8, 13, 16, 18, 23, 24, 28, 32, 36, 40, 45, 50, 52, 55, 56, 60)}


def dot(n, untouched=False):
    if n < 0:
        raise ValueError("negative distance")
    i = 77+15*n
    left = "".join(str(line(0, i-1-j)) for j in range(15))
    right = "".join(str(line(0, i+1+j)) for j in range(15))
    return Row(str(int(untouched)), i, left, right)


def replay(n, backend="auto", *, untouched=False, after=None):
    row = dot(n, untouched)
    extra = 0
    flip = None
    if after is not None:
        if untouched or after < 0:
            raise ValueError("a diagnostic flip needs a nonnegative time and a changed site")
        extra = 7*after
        flip = (extra, row.start)
        row = stripe("")
    deadline = extra+1421+70*n
    windows = [(t, 0, 3) for t in range(deadline+1)]
    if not untouched:
        windows.extend((extra+1421+70*j, 1+15*(n-j), 38) for j in range(n+1))
        windows.sort()
    backend, values = sample(row, windows, backend, flip=flip)
    first = None
    requests = vetoes = 0
    for (t, i, _), word in zip(windows, values):
        if i:
            if int(word[::-1], 2) not in FRONTS:
                raise AssertionError(("wrong front", t, i, word))
            continue
        if word[:2] == "01" and first is None:
            first = t
        if t % 7 == 6:
            if word[1] != "0":
                raise AssertionError(("missing request", t))
            requests += 1
            vetoes += int(word[2])
    if first != (None if untouched else deadline) or vetoes != requests-int(not untouched):
        raise AssertionError((first, deadline, requests, vetoes))
    return Report(backend, requests, vetoes, first, deadline)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=1000)
    parser.add_argument("--untouched", action="store_true")
    parser.add_argument("--after", type=int, help="diagnostic flip after this many vetoes")
    args = parser.parse_args()
    print(replay(args.n, untouched=args.untouched, after=args.after))
