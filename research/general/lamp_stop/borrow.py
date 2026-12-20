"""Serial subtraction on an ordinary Rule 30 row, least significant bit first."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def fit(digits):
    """Convert a diagonal stream to its unique finite western strip.

    One integer per column, least significant bit first in time. Each
    inverse step recovers two sites and removes the first pair.
    """
    pairs = tuple(digits)
    if not pairs:
        return ""
    a, b = (int("".join(p[i] for p in reversed(pairs)), 2) for i in (0, 1))
    cells = bytearray(2*len(pairs))
    for k in reversed(range(len(pairs))):
        cells[2*k], cells[2*k+1] = 48+(a & 1), 48+(b & 1)
        b = (b >> 1) ^ (a | b)
        a = (a >> 1) ^ (b | a)
    return cells.decode("ascii")


def program(bits, stride=3):
    if stride not in (2, 3):
        raise ValueError("stride must be 2 or 3")
    return tuple(d for q in binary(bits) for d in (q+q, "0"+q, q+q)[3-stride:])


def load(bits, g=1, *, stride=3, j=0, left="0", right="0"):
    west = fit(program(bits, stride))
    state = f"0{int(bool(g))}" if stride == 3 else f"{int(bool(g))}0"
    return Row(west+state, j-len(west), left, right)


@dataclass(frozen=True)
class Trace:
    engine: str
    incoming: tuple[str, ...]
    outgoing: tuple[str, ...]


def trace(row, ticks, *, j=0, backend="auto", flip=None):
    """Sample neighboring diagonals. Flip is a physical (tick, site) after reading."""
    probes = [(t, j-t-2, 4) for t in range(ticks)] + [(ticks, j-ticks, 2)]
    engine, samples = sample(row, probes, backend, flip=flip)
    return Trace(engine, tuple(s[:2] for s in samples[:-1]), tuple(s[-2:] for s in samples))


@dataclass(frozen=True)
class Difference:
    trace: Trace
    result: str
    borrow: int


def replay(bits, g=1, *, stride=3, j=0, left="0", right="0", backend="auto", flip=None):
    row = load(bits, g, stride=stride, j=j, left=left, right=right)
    data = trace(row, stride*len(bits), j=j, backend=backend, flip=flip)
    result = "".join(d[1] for d in data.outgoing[1::stride])
    return Difference(data, result, int(data.outgoing[-1][stride-2]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="least significant bit first")
    parser.add_argument("--stride", type=int, choices=(2, 3), default=3)
    parser.add_argument("--g", type=int, choices=(0, 1), default=1)
    parser.add_argument("--flip", type=int, help="toggle right state site after this tick")
    args = parser.parse_args()
    edit = None if args.flip is None else (args.flip, 1-args.flip)
    r = replay(args.bits, args.g, stride=args.stride, flip=edit)
    print("start", load(args.bits, args.g, stride=args.stride))
    print("input", *r.trace.incoming)
    print("state", *r.trace.outgoing)
    print("result", r.result, "borrow", r.borrow, "engine", r.trace.engine)
