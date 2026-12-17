"""Contrast east-moving Queue tests with the ordinary trace at site zero.

The finite strip is exact on the retained rays. The reconstruction uses
the fixed program and physical site zero samples only, with no input tape.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.compass.siren.compass_siren import FLAG, encode
from research.compass.siren_wake.compass_siren_wake import Diagram, Receiver, path
from research.compass.tally.compass_tally import evolve
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Pair:
    quiet: str
    marked: str
    difference: int


def shadow(size, mark, depth, modulus, siren=False):
    """Equal-length controls with equal prefixes and congruent ages."""
    if not 0 <= mark < size or depth < 0 or modulus < 1:
        raise ValueError("invalid phase, depth or modulus")
    step = 12 if siren else 3
    colors = {}
    for i in range(modulus+1):
        n = mark+size*(depth+i)
        delta = 2*((1 << (step*n))-1)//((1 << step)-1)
        r = delta % modulus
        if r in colors:
            a = colors[r]
            u, v = "0"*n, "0"*a+"1"*(n-a)
            x, y = (encode(u), encode(v)) if siren else (u, v)
            return Pair(u, v, body(y)-body(x))
        colors[r] = n
    raise AssertionError("pigeonhole bound")


def column(x, origin, last):
    """Site 0 on a packed moving suffix, through tick last inclusive."""
    if not 0 <= last <= origin:
        raise ValueError("stationary path reaches beyond strip")
    out = []
    for t in range(last+1):
        out.append((x >> (origin-t)) & 1)
        x ^= (x >> 1) | (x >> 2)
    return tuple(out)


def recover(program, samples):
    """Fill initial rays down to 1-len(samples) from site 0."""
    q = Diagram.queue(program, "", 0)
    if not 1 <= len(samples) <= q.origin+1:
        raise ValueError("need between one sample and the retained width")
    # Only the fixed strictly positive half is supplied.
    y = q.rows[0] & ~((1 << (q.origin+1))-1)
    for t, bit in enumerate(samples):
        if bit not in (0, 1):
            raise ValueError("invalid sample")
        i = q.origin-t
        expected = (evolve(y, t) >> i) & 1
        y |= (bit ^ expected) << i
    return y


def date(program, k):
    """Calibrate a level against the same program at a power-of-two strobe."""
    if k < 0:
        raise ValueError("negative tap index")
    q = Diagram.queue(program, "", 0)
    row = evolve(q.rows[0], q.stride*((1 << k)-1))
    lower = row % (1 << (q.origin-2))
    if not lower:
        raise ValueError("tap beyond the retained strip")
    return q.origin-lower.bit_length()+1


def decode(program, samples):
    """Stop at the actual end marker. An incomplete trace is an error."""
    prefix = ""
    while True:
        ref = Diagram.queue(program, prefix, 0)
        for d, value in ((1, "1"), (2, "0")):
            t = date(program, 3*len(prefix)+d)
            if t >= len(samples):
                raise ValueError("need more stationary samples")
            if samples[t] != column(ref.rows[0], ref.origin, t)[-1]:
                prefix += value
                break
        else:
            return prefix


@dataclass(frozen=True)
class Replay:
    first_mismatch: int
    recovered: str
    dates: tuple[int, ...]
    ordinary: tuple[bool, ...]
    edited: tuple[bool, ...]
    crossing: tuple[int, int]
    furthest_ray: int


def replay(runner):
    """Read only site 0 on the 1→0110 board and an initial one-cell edit.

    The ordinary and edited rows are used only to acquire the columns.
    All subsequent computation is from the stationary samples.
    """
    p = Program((FLAG,))
    grid = Diagram.queue(p, "1", 0)
    x = grid.rows[0]
    y = x ^ (1 << (grid.origin-45))
    a = column(x, grid.origin, 53)
    b = column(y, grid.origin, 53)
    first = next(i for i, (u, v) in enumerate(zip(a, b)) if u != v)
    if first != 45:
        raise AssertionError("incorrect first intercept")
    horizon = date(p, 5)
    decoded = decode(p, a[:horizon+1])

    normal = Diagram(grid.d, recover(p, a), 24600, runner)
    changed = Diagram(grid.d, recover(p, b), 21500, runner)
    u = tuple(Receiver(1, normal).visits(3))
    v = tuple(Receiver(1, changed).visits(3))
    dates = tuple(row.launch for row in u)
    if tuple(row.launch for row in v) != dates or len(dates) != 3:
        raise AssertionError("earlier launch dates changed")
    for diagram in normal, changed:
        diagram.verify()
    depth = max(max(normal.cuts.values()), max(changed.cuts.values()))+2
    if depth > 53:
        raise AssertionError("replay exceeded observed rays")
    t = dates[-1]//grid.stride+9*64
    crossing = tuple(tuple(path(h.rows[t], h.origin))[42] for h in (normal, changed))
    return Replay(first, decoded, dates, tuple(z.signal for z in u),
                  tuple(z.signal for z in v), crossing, -depth)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--runner", help="compiled native/compass_siren_wake.cpp")
    args = parser.parse_args()
    for mode in (False, True):
        print("Siren" if mode else "Queue", shadow(3, 1, 2, 7, mode))
    if args.runner:
        print(replay(args.runner))
