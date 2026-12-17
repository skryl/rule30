"""A five-cell Rule 30 receiver for unscheduled openings on a moving edge."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PHASE = (7185, 1594, 2891, 2425, 3855, 401, 4859)
MARK = "11001"


def cold(t, j):
    return (PHASE[t % 7] >> ((j + 3 + t // 7) % 13)) & 1


def strip(t, j, n):
    return "".join(str(cold(t, j + i)) for i in range(n))


def seed(m, bit, suffix=""):
    if not isinstance(m, int) or m < 0 or bit not in (0, 1):
        raise ValueError("choose a nonnegative miss count and a bit")
    if suffix and not bit:
        raise ValueError("only the high launch allows arbitrary suffixes")
    j = 13 * m + 26
    return Row(str(int(bit)) + suffix, j, strip(0, j - 13, 13)[::-1],
               strip(0, j + len(suffix) + 1, 13))


@dataclass(frozen=True)
class Result:
    tests: str
    masked_pair: str
    opening_pair: str
    first: int | None
    injected: int


def replay(m, suffix="", *, backend="auto"):
    high, low = seed(m, 1, suffix), seed(m, 0)
    t = 91 * m + 87
    end = t + 95
    windows = [(i, -4, 18) for i in range(end + 1)]

    def read(row, flip=None):
        name, series = sample(row, windows, backend, flip=flip)
        first = next((i for i, x in enumerate(series) if x.startswith(MARK)), None)
        return name, series, first

    name, hi, hit = read(high)
    _, lo, miss = read(low)
    if hit != end or miss is not None:
        raise AssertionError(("detector", hit, miss, end))
    tests = "".join(x[-1] for x in hi[87:t + 1:91])
    if tests != "0" * m + "1" or any(x[-1] != "0" for x in lo[87:t + 1:91]):
        raise AssertionError("wrong input history")
    if hi[t - 2][-2:] != "11" or hi[t][-2:] != "01":
        raise AssertionError("bad masking or opening")
    for i in range(t + 1):
        if hi[i][:-1] != strip(i, -4, 17):
            raise AssertionError(("unexpected western deviation", i))
    for i in (t - 2, t):
        _, data, _ = read(high, (i, 13))
        if (data[i + 1][-2] != hi[i + 1][-2]) != (i == t):
            raise AssertionError("wrong one-cell dependence")
    _, _, injected = read(low, (t, 13))
    if injected != end:
        raise AssertionError("injected pulse lost")
    return name, Result(tests, hi[t - 2][-2:], hi[t][-2:], hit, injected)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("misses", type=int)
    parser.add_argument("--suffix", default="")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*replay(args.misses, args.suffix, backend=args.backend))
