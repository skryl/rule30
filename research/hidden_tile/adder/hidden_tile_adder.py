"""An autonomous Rule 30 half-adder using the two phases of a moving pulse."""

from argparse import ArgumentParser
from itertools import product

from research.hidden_tile.overview.hidden_tile import WORDS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def install(triples, a, b, c=None):
    if triples < 2 or a not in (0, 1) or b not in (0, 1) or c not in (None, 0, 1):
        raise ValueError("at least two triples and binary labels required")
    launch = WORDS[0][:11] + "1" + WORDS[0][12:]
    patch = WORDS[int(b)] + WORDS[0] * (3 * triples - 1) + WORDS[int(a)] + launch
    if c is not None:
        patch = WORDS[int(c)] + patch
    return Row(patch, 10 * triples + 18 - len(patch), WORDS[0][::-1], WORDS[0])


def replay(triples, a, b, backend="auto", *, scalar=False):
    row = install(triples, a, b)
    a, b = int(a), int(b)
    tick = 68 * triples + 10
    windows = [(68 * k, 10 * (triples - k) - 3, 1) for k in range(1, triples + 1)]
    windows += [(tick - 1, -2, 7), (tick, -1, 4), (tick + 1, 0, 2)]
    runner, data = sample(row, windows, backend)
    if scalar:
        lo, hi = -3, windows[0][1]
        checks = {t: (j, w, s) for (t, j, w), s in zip(windows, data, strict=True)}
        for t, cells in enumerate(row.cone(lo, hi, tick + 1)):
            if t in checks:
                j, w, s = checks[t]
                if cells[j - lo:j - lo + w] != tuple(map(int, s)):
                    raise AssertionError(("independent cone", t, j))
    want = [str(a)] * triples
    want += [f"01{b}{a}{a}{1-a}{1-a}", f"1{1-(a|b)}{a^b}{1-a}", f"{a&b}{a^b}"]
    if want != data:
        raise AssertionError(("ordinary trajectory", want, data))
    # Independently rerun the full cone with the sum cell toggled after tick T.
    _, (changed,) = sample(row, [(tick + 1, 0, 1)], backend, flip=(tick, 1))
    if int(changed) != ((a | b) & (a ^ b)):
        raise AssertionError(("diagnostic carry", a, b, changed))
    return runner, data[-3:], changed


def cascade(triples, a, b, c, backend="auto", *, scalar=False):
    """Check ordinary contact, then isolate two separate single-cell changes."""
    row = install(triples, a, b, c)
    a, b, c = int(a), int(b), int(c)
    t = 68 * triples
    windows = [(t + 11, 0, 2), (t + 23, -2, 1), (t + 32, -4, 1)]
    runner, data = sample(row, windows, backend)
    if scalar:
        checks = {u: (j, w, s) for (u, j, w), s in zip(windows, data, strict=True)}
        for u, cells in enumerate(row.cone(-4, 1, t + 32)):
            if u in checks:
                j, w, s = checks[u]
                if cells[j + 4:j + 4 + w] != tuple(map(int, s)):
                    raise AssertionError(("independent cone", u, j))
    d = (1 - a) & b
    want = [f"{a&b}{a^b}", str(d), str(d & (1 - c))]
    if want != data:
        raise AssertionError(("ordinary trajectory", want, data))
    _, suppressed = sample(row, windows[1:], backend, flip=(t + 11, 1))
    if suppressed != ["0", "0"]:
        raise AssertionError(("sum diagnostic", a, b, c, suppressed))
    if not d:
        _, (forced,) = sample(row, windows[2:], backend, flip=(t + 23, -2))
        if int(forced) != 1 - c:
            raise AssertionError(("intermediate diagnostic", a, b, c, forced))
    return runner, data


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--triples", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--scalar", action="store_true")
    args = parser.parse_args()
    print("carry and sum at tick", 68 * args.triples + 11)
    for a, b in product(range(2), repeat=2):
        name, stages, edited = replay(args.triples, a, b, args.backend, scalar=args.scalar)
        print(name, a, b, *stages, "diagnostic carry", edited)
    print("third label output at tick", 68 * args.triples + 32)
    for a, b, c in product(range(2), repeat=3):
        name, data = cascade(args.triples, a, b, c, args.backend, scalar=args.scalar)
        print(name, a, b, c, *data)
