"""One six-cell window reads an unbounded comparison with no timing input."""

from research.coupler.stripe_splice.coupler_stripe_splice import header, west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

STRIDE = 1024
MARKERS = {"010010": 4, "111010": 8}


def install(a=None, b=None, m=0, stride=STRIDE):
    """Each occupied address adds one high on a fixed six-periodic carrier."""
    if m < 0 or stride < 1 or any(j is not None and j < 0 for j in (a, b)):
        raise ValueError("negative address, negative count or nonpositive stride")
    last = max((stride*j+2 for j in (a, b) if j is not None), default=0)
    east = list("001010001010"*(last+1))
    east[0] = "1"
    if a is not None:
        east[12*(stride*a+2)] = "1"
    if b is not None:
        east[12*(stride*b+2)+1] = "1"
    return Row(west(1, 1, m)+"".join(east), start=-55, left="10", right="001010")


def scan(stream):
    """Read all six bits every tick from tick zero. No count or deadline."""
    for t, raw in enumerate(stream):
        if raw in MARKERS:
            return t, raw, MARKERS[raw]
    return None


def period(m):
    """Check the idle eastern suffix from cell -1 through the two receiver bits."""
    if m < 0:
        raise ValueError("negative count")
    word = int(("01"+header(m)+"10")[::-1], 2)
    x = word
    for t in range(1, 2**(27+12*m)+1):
        x ^= (x >> 1) | (x >> 2)
        if x == word:
            return t


def compare(a=None, b=None, backend="auto", extra=0):
    if extra < 0:
        raise ValueError("negative observation tail")
    x = install(a, b)
    addr = [j for j in (a, b) if j is not None]
    date = 20+6*STRIDE*min(addr) if addr else 2048+14
    windows = [(t, t-2, 6) for t in range(date+1+extra)]
    if addr:
        for j in range(min(addr)+1):
            u = 14+6*STRIDE*j
            windows.append((u, u-13, 24))
            windows += [(u+6+d, u-1, 2) for d in range(9)]
            windows.append((u+6, u+1, 1))
    windows.sort()
    engine, readings = sample(x, windows, backend)
    observed = scan(v for (_, _, width), v in zip(windows, readings) if width == 6)
    if not addr:
        if observed is not None:
            raise AssertionError(("silent marker", observed))
        return engine, None
    fast = a is not None and (b is None or a <= b)
    marker = "010010" if fast else "111010"
    if observed != (date, marker, MARKERS[marker]):
        raise AssertionError(("first marker", observed))
    cells = dict(zip(windows, readings))
    for j in range(min(addr)+1):
        u = 14+6*STRIDE*j
        quick = j == min(addr) and fast
        if cells[u, u-13, 24] != header(0)+str(int(not quick)):
            raise AssertionError(("physical preparation", j))
        if cells[u+6, u+1, 1] != "1":
            raise AssertionError(("zero test", j))
        for d in range(9):
            if (cells[u+6+d, u-1, 2] == "01") != (d >= (4 if quick else 8)):
                raise AssertionError(("movement", j, d))
    return engine, observed


def long_count(m, backend="auto"):
    """An immediate first command can start an arbitrary length second count."""
    x = install(0, m=m)
    y = install(m=m)
    end = 6+6*m
    pin = 24+12*m
    windows = [(14+t, t-1, pin-2*t+2) for t in range(end+1)]
    _, a = sample(x, windows, backend)
    _, b = sample(y, windows, backend)
    for j, (v, w) in enumerate(zip(a, b)):
        if v[:-1] != w[:-1] or v[-1] == w[-1]:
            raise AssertionError(("interrupted path", j))
    return end


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, nargs="?", default=1)
    parser.add_argument("b", type=int, nargs="?", default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, (tick, word, delay) = compare(args.a, args.b, args.backend)
    print(f"{name}  addresses={args.a},{args.b}  first={tick}  marker={word}  delay={delay}")
