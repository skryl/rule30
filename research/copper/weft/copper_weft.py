"""Independent inverse command masks for arbitrary Lace equality.

One literal bit per mask, with geometrically increasing spacing. The finite
replay materializes only the exact initial cones of the requested samples.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import chain

from research.bobbin.lace.bobbin_lace import verify
from research.forward_loom.switch.forward_loom_switch import KEY, PROFILE, bit, build, invert, plate
from research.general.orbits.orbits import first, sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary


def interleave(left, right):
    if len(binary(left)) != len(binary(right)):
        raise ValueError("expected equal lengths")
    return "".join(chain.from_iterable(zip(left, right)))


def positions(length):
    p = 0
    yield p
    for _ in range(length):
        p = 23*p+4
        yield p


def commands(read, value):
    """One block of four operations, determined by just this input bit."""
    if read:
        op = (1, 1, 0) if int(value) else (0, 1, 1)
    else:
        op = (2, 1, 1) if int(value) else (0, 1, 1)
    return build([op])


def pull(target, ticks):
    """Equivalent to forward_loom_switch.invert with fast periodic boundaries."""
    if not ticks:
        return target

    def boundary(p):
        block = "".join(bit(p-40*i) for i in range(143))
        return int((block*((ticks+143)//143))[:ticks+1][::-1], 2) & ~1

    a, b = boundary(124), boundary(125)
    mask = (2 << ticks)-2
    steps = tuple(1 << j for j in range(ticks.bit_length()))
    out = []
    for c in reversed(target):
        x = ((a | b) & mask) | int(c)
        for step in steps:
            x ^= x << step
        out.append(str(x >> ticks & 1))
        a, b = x, a
    return "".join(reversed(out))


@lru_cache(maxsize=16)
def slot(p, read, value, width):
    """One disjoint interval of the initial tape, low site first."""
    n = width-117*4
    if n < 0:
        raise ValueError("short slot")
    raw = plate(124-n, n)
    for op in reversed(commands(read, value)):
        letter = KEY[op]
        raw = invert(raw, 78) + plate(124-117, 117-len(letter)) + letter
    return pull(raw, 78*p)


def sectors(data, complete=False):
    """Return (distance of right edge from launch, bits) for each operand bit."""
    p = list(positions(len(data)))
    for j, a in enumerate(data):
        r = p[j+1]-4
        if j+1 == len(data):
            width = (2535 if complete else 117)*p[-1]-117*r
        else:
            width = 117*(p[j+2]-4-r)
        yield 117*r, slot(r, j % 2, a, width)


@lru_cache(maxsize=2)
def approach(n):
    """Only the consulted western samples for a detector scan through D+20."""
    d = 5434*n
    startup = pull(plate(124-32, 32)[:-2]+"00", d)
    width = (8151-2535)*n
    return startup+plate(124-8151*n, width)


def field(data, stationary=False):
    n = list(positions(len(data)))[-1]
    chunks = list(sectors(data, stationary))
    raw = "".join(text for _, text in reversed(chunks))
    if stationary:
        raw = approach(n)+raw
    origin = 8+2717*n-len(raw)
    return Row(raw+bits(PROFILE[0][0], 10), origin)


def replay(left, right, backend="auto", *, stationary=False):
    data = interleave(left, right)
    p = list(positions(len(data)))
    n = p[-1]
    row = field(data, stationary)
    tags = [(78*r, 8+2717*n-39*r+2, 3) for r in p]
    name, wires = sample(row, tags, backend)

    # Independent reference, used after the physical preparation.
    code = 0
    states = []
    for j, pattern in enumerate(wires):
        if pattern[::2] != ("01", "00", "10")[code]:
            raise AssertionError((j, pattern, code))
        states.append(code)
        if j < len(data) and code != 1:
            if j % 2:
                code = int((code == 2) != (data[j] == "1"))
            else:
                code = 2*int(data[j])
    if (code == 0) != (verify(left, right) is not None):
        raise AssertionError("source mismatch")
    if not stationary:
        return name, states
    end = 5434*n+16
    _, event = first(row, "0011", end+4, backend, site=-2)
    if event != (end if code == 0 else None):
        raise AssertionError(event)
    return name, states, event


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("left")
    p.add_argument("right")
    p.add_argument("--backend", default="auto")
    p.add_argument("--stationary", action="store_true")
    args = p.parse_args()
    print(replay(args.left, args.right, args.backend, stationary=args.stationary))
