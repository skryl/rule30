"""Finite cross-check of the 17-step inverse Canal certificate."""

from research.watch_head_canal.overview.watch_head_canal import COLUMNS

ENDS = (0, 8, 35, 40, 47, 60, 70, 75, 86, 91, 108, 114, 119,
        126, 132, 141, 149, 164)


def cell(t, i):
    return COLUMNS[i % len(COLUMNS)] >> (t % 13) & 1


def scan(phase, start, end):
    """Enumerate all incoming pairs. Report first forced pair."""
    pairs = {(a, b) for a in range(2) for b in range(2)}
    first = None
    for j in range(start, end):
        y = cell(phase+1, j)
        pairs = {(y ^ (a | b), a) for a, b in pairs}
        if first is None and len(pairs) == 1:
            first = j+1
    if pairs != {(cell(phase, end), cell(phase, end-1))}:
        raise AssertionError((phase, start, end, pairs))
    return first


def verify():
    for i in range(len(COLUMNS)):
        if cell(13, i+164) != cell(4, i):
            raise AssertionError("cycle phase")
    return tuple(scan(29-r, a, b) for r, (a, b) in enumerate(zip(ENDS, ENDS[1:])))


def geometry(t):
    if t < 0:
        raise ValueError("negative panel time")
    links = 4*(t//17)+17
    return links, t+72+129*links


if __name__ == "__main__":
    print("first forced offsets", verify())
    print("17 steps cost 164 cells = four 41-cell links")
