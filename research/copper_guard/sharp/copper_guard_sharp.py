"""Two stationary sites. No input to the tests except their readings and range."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.coupler.wicket.coupler_wicket import LEFT, mounted
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def hits(pairs, width, late=False):
    """Return a bit set of report completion times from all overlapping windows."""
    if width < 4:
        raise ValueError("range must be at least four")
    east = sum((p[1] == "1") << t for t, p in enumerate(pairs))
    west = sum((p[0] == "1") << t for t, p in enumerate(pairs))
    cells = [east, west]
    for _ in range(width + 3):
        a, b = cells[-2:]
        cells.append((b >> 1) ^ (a | b))
    result = 0
    for d in range(3, width+1):
        start = d - (1 if late else 3)
        possible = (1 << len(pairs)) - 1
        for j in range(start, width+5):
            one = bit(2+d-j) == "1" if j > d else (6 >> (d-j)) & 1
            possible &= cells[j] if one else ~cells[j]
        if late:
            possible &= ~(cells[d-3] >> 11)
        result |= possible
    return (result << (width + (7 if late else 3))) & ((1 << len(pairs))-1)


def earliest(mask):
    return (mask & -mask).bit_length()-1 if mask else None


def replay(row, site, width, through, backend="auto"):
    """Reference samples at the gate do not go to either detector."""
    a = row.start
    if not 3 <= site-a <= width or through < 0:
        raise ValueError("out of range")
    times = through + width + 4
    windows = [(t, site-1, 2) for t in range(times)]
    used, pairs = sample(row, windows, backend)
    _, states = sample(row, [(t, a+3, 1) for t in range(0, through+1, 11)], backend)
    low = next((11*k for k, s in enumerate(states) if s == "0"), None)
    general = earliest(hits(pairs, width))
    if general != (None if low is None else low+width+3):
        raise AssertionError("incorrect first report")
    fast = None
    if low:
        fast = earliest(hits(pairs, width, True))
        if fast != low+width-4:
            raise AssertionError("incorrect fast report")
        if site-a == width:
            _, trial = sample(row, windows, backend, flip=(low, a+3))
            if width == 4:
                trial[low] = "1" + trial[low][1:]
            if pairs[:fast] != trial[:fast] or pairs[fast][0] == trial[fast][0]:
                raise AssertionError("wrong first difference")
            if (hits(trial, width, True) >> fast) & 1:
                raise AssertionError("veto failed")
    return used, low, general, fast


def twins():
    """Same east and two different, genuine gate interpretations."""
    late = Row("".join(bit(j-15) for j in range(17))+"011011", 0, LEFT)
    direct = Row("011011", 17, LEFT)
    return late, direct


if __name__ == "__main__":
    for word, n in ((0, 0), (7, 1), (4375, 0)):
        print(word, replay(mounted(f"{word:b}"[::-1], n), 40, 26, 2200))
