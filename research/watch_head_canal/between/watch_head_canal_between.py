"""How much can be hidden between two single-column Canal clocks?"""
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, lay
from research.watch_head_canal.chime.watch_head_canal_chime import NEGATIVE


def clock(t):
    return CLOCK >> (t % 13) & 1


def stripe(i, bits):
    """Bit j is bit i of the integer j."""
    block = 1 << i
    flag = 1 << block
    return ((1 << (1 << bits))-1)//(flag+1)*flag


@dataclass(frozen=True)
class Result:
    free: tuple[int, ...]
    survivors: tuple[int, ...]
    conflicts: tuple[int, ...]
    last_difference: int


def solve():
    # Index 0 in each list means closest to the eastern station.
    free = tuple(t for t in range(40) if not clock(t))
    count = 1 << len(free)
    mask = (1 << count)-1
    a = [clock(t)*mask for t in range(40)]
    b = [stripe(free.index(t), len(free)) if not clock(t) else (1-clock(t+1))*mask
         for t in range(40)]
    x = []
    while b:
        x.append(b[0])
        a, b = b, [z ^ (u | v) for z, u, v in zip(b[1:], b, a)]
    allowed = mask
    conflicts, errors = [], []
    for t in range(65):
        if clock(t):
            allowed &= x[0] ^ (clock(t+1)*mask)
        conflicts.append(count-allowed.bit_count())
        wrong = 0
        for d, bits in enumerate(x, start=1):
            wrong |= bits ^ (((COLUMNS[d] >> (t % 13)) & 1) * mask)
        errors.append(wrong)
        strip = [clock(t)*mask, *x, clock(t+1)*mask]
        x = [z ^ (u | v) for z, u, v in zip(strip[2:], x, strip)]
    labels = []
    last = max(i for i, row in enumerate(errors) if row & allowed)
    while allowed:
        labels.append((allowed & -allowed).bit_length()-1)
        allowed &= allowed-1
    return Result(free, tuple(labels), tuple(conflicts), last)


def replay(n=7, ticks=195, backend="auto"):
    if n < 1 or ticks < 0:
        raise ValueError("need at least one link and nonnegative time")
    width = 41*n+1
    name, rows = sample(lay(n, NEGATIVE), [(t, 0, width) for t in range(ticks+1)], backend)
    for t, r in enumerate(rows):
        for k in range(n+1):
            assert int(r[41*(n-k)]) == clock(t+k)
        for d, v in enumerate(r[::-1]):
            assert int(v) == (COLUMNS[d % 533] >> (t % 13)) & 1
    return name


if __name__ == "__main__":
    report = solve()
    print("free ticks", *report.free)
    print("surviving labels", *map(hex, report.survivors))
    print("last possible difference", report.last_difference)
    print("quiet strip replay", replay())
