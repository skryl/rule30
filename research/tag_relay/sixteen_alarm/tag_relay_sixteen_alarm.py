"""Fixed-site Rule 30 readings for all sixteen delayed Holly Four packets."""

from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.general.orbits.orbits import sample
from research.tag_relay.sixteen.tag_relay_sixteen import DELAY, board

ROW = "00011100101011000"     # x = -16, ..., 0
COLUMN = "01111111110000000"  # x = 0, t = 0, ..., 16 relative to a hit
CHANGES = (0, 2, 4, 5, 11, 13, 15)
SYNC = (2582, 2591, 2642)
DATES = tuple(2564 - 101 * k for k in DELAY)


def wave(u):
    return str(stock(93+10*u) ^ (u in CHANGES))


def read(row, backend="auto"):
    """Return the label determined only by the latest low among sixteen samples."""
    _, values = sample(row, [(t, 0, 1) for t in sorted(DATES)], backend)
    return DATES.index(max(t for t, b in zip(sorted(DATES), values) if b == "0"))


def readings(row, through=2700, backend="auto"):
    """Test both compact readers and the sparse reader through a finite horizon."""
    if through < 0:
        raise ValueError("expected a nonnegative horizon")
    _, data = sample(row, [(t, -16, 17) for t in range(through+max(SYNC)+1)], backend)
    column = "".join(r[-1] for r in data)
    tests = [(0, "0")] + [(101*k, "1") for k in range(1, 26)]
    tests += [(j, wave(j)) for j in SYNC]
    ticks = range(through+1)
    return (
        [t for t in ticks if data[t] == ROW],
        [t for t in ticks if column.startswith(COLUMN, t)],
        [t for t in ticks if all(column[t+j] == v for j, v in tests)],
    )


if __name__ == "__main__":
    print("phase  spatial  temporal  sparse")
    for i, date in enumerate(DATES):
        actual = readings(board(i))
        if actual != ([date], [date], [date]) or read(board(i)) != i:
            raise AssertionError((i, date, actual))
        print(f"{i:5} {actual[0][0]:8} {actual[1][0]:9} {actual[2][0]:7}")
