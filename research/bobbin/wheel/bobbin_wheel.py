"""Overlapping population additions on the five-rule growing queue.

Run from the generated Weft precursor. Read positions use only the
sweep number, the width of the current page, and the fixed arity.
The independent Duet outlet is replayed separately.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.tally.bobbin_tally import accepted, advance, labels, patch, raw, resume, sweep
from research.copper_guard.atlas.copper_guard_atlas import controller

GROUP = (0, 1, 2, 0)


def preset(a, b, c):
    if min(a, b, c) < 0:
        raise ValueError("negative population")
    return (2,)*a+(1,)*b+(0,)*c


def program(v):
    if any(i not in range(3) for i in v):
        raise ValueError("expected trits")
    return tuple(v)+GROUP*(len(labels(len(v)))+1)


def scale(n):
    return n+n//3+12


def size(page, n, d):
    """Number of five-cell blocks before any probe packets."""
    b = len(page)//5-scale(n)*(len(labels(d))+1)
    if b < 0 or len(page) % 5:
        raise ValueError("not a wheel page")
    return b


def site(n, b, k):
    guide = (n//3+3)*(2-n % 3)
    return 5*(b+guide+n//3+k)+3


def fourths(b):
    return tuple(range(3, 5*b, 5))


def encoded(number, length):
    if not 0 <= number <= length:
        raise ValueError("population outside capacity")
    return "1"*number+"0"*(length-number)


def initial(v, n):
    """Execute all the commands of the precursor and the first n sweeps."""
    if n < 0:
        raise ValueError("negative sweep")
    t, page = resume(raw(program(v)))
    for _ in range(n):
        page, t = advance(t, page, len(page)), t+len(page)
    return t, page


class Reading(NamedTuple):
    sweep: int
    starts: tuple[int, int, int]
    blocks: int
    populations: tuple[int, int]
    relay: str
    output: str
    index: int


def observe(d, n, origin, *, first=None, second=None):
    """Read a whole addition. Both optional edits replace raw fourth cells."""
    if n//3 < 2*d:
        raise ValueError("sweep too early for the proved margins")
    j, page = origin
    b = size(page, n, d)
    p = fourths(b)
    if first is not None:
        page = patch(page, p, first)
    k, middle, data = sweep(j, page, p)
    m = data.count("1")
    if m > d:
        raise ValueError("this count exceeds the installed probe bank")
    fresh = size(middle, n+1, d)
    if fresh != b+m:
        raise AssertionError("lost first displacement")
    q = fourths(fresh)
    tests = labels(d)
    selected = tuple(site(n+1, b+i*scale(n+1), a) for i, a in enumerate(tests))
    relay = "".join(middle[i] for i in selected)
    if relay != "".join("1" if a == m else "0" for a in tests) or relay.count("1") != m:
        raise AssertionError("incorrect generated relay")
    p2 = "".join(middle[i] for i in q).count("1")
    middle = patch(middle, q+selected, second)
    t, final_page, signals = sweep(k, middle, q+selected)
    number = signals.count("1")
    if number > (n+2)//3:
        raise ValueError("too many high replacement signals")
    if second is None and number != p2+m:
        raise AssertionError("wrong second operand")
    base = b+scale(n+2)*len(tests)
    outputs = tuple(site(n+2, base, i) for i in range((n+2)//3+1))
    _, _, word = sweep(t, final_page, outputs)
    if word != "0"*number+"1"+"0"*(len(outputs)-number-1):
        raise AssertionError("wrong population sum")
    return Reading(n, (j, k, t), b, (m, p2), relay, word, number)


def run(v, n, steps):
    """Consecutive observations of one unmodified growing trajectory."""
    if steps < 0:
        raise ValueError("negative step count")
    t, page = initial(v, n)
    for i in range(n, n+steps):
        row = observe(len(v), i, (t, page))
        expected = tuple(sum((d+i+j) % 3 == 2 for d in v) for j in (0, 1))
        if row.populations != expected:
            raise AssertionError("operands failed to rotate")
        yield row
        page, t = advance(t, page, len(page)), t+len(page)


def overwrite(v, n, number, steps):
    """Replace the current fourth cells once. All future commands are raw."""
    if steps < 0:
        raise ValueError("negative step count")
    t, page = initial(v, n)
    b = size(page, n, len(v))
    values = [sum((d+n+j) % 3 == 2 for d in v) for j in range(3)]
    values[0] = number
    page = patch(page, fourths(b), encoded(number, b))
    for i in range(steps):
        length = size(page, n+i, len(v))
        t, page, heads = sweep(t, page, fourths(length))
        m = heads.count("1")
        if m != values[i % 3] or size(page, n+i+1, len(v)) != length+m:
            raise AssertionError("replacement did not persist")
        yield m


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("populations", nargs=3, type=int, metavar="N")
    parser.add_argument("--table", default="0110")
    parser.add_argument("--control", default="00")
    parser.add_argument("--sweep", type=int)
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--overwrite", type=int)
    args = parser.parse_args()
    v = preset(*args.populations)
    n = 6*len(v) if args.sweep is None else args.sweep
    mode, flag, out = controller(args.table, args.control)
    print("Controller", mode, "decision", flag, "outlet", out)
    if flag:
        print("First empty from precursor", accepted(raw(program(v))))
    elif args.overwrite is not None:
        print("Edited populations", list(overwrite(v, n, args.overwrite, args.steps)))
    else:
        for record in run(v, n, args.steps):
            print(record)
