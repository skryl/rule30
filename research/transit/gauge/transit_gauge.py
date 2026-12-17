"""Two independent decreasing counts and one data bit, driven by Rule 30."""
import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def seed(m, n, suffix=""):
    """m zeros west and n east of site zero. The next eastern cell is one."""
    if m < 0 or n < 0:
        raise ValueError("nonnegative counts required")
    return Row("1" + "0"*(m+n+1) + "1" + binary(suffix), -m-1,
               "10" if m % 2 else "01")


def board(a, b, payload, tail=""):
    """Scale the gaps by four. The data bit is literal at site 4b+3."""
    if payload not in (0, 1):
        raise ValueError("one payload bit required")
    return seed(4*a, 4*b, f"1{payload}0" + binary(tail))


@dataclass(frozen=True)
class Reading:
    high: int | None
    order: int | None
    dual: str
    data: int
    nand: int


def inspect(windows, n):
    """Windows are physical sites -1 to 2. The two detector times are optional."""
    return Reading(
        next((t for t, w in enumerate(windows) if w[1] == "1"), None),
        next((t for t, w in enumerate(windows) if w[:2] == "01"), None),
        windows[n+2][1:3],
        int(windows[n+2][3]),
        int(windows[n+3][2]),
    )


def replay(a, b, payload, *, tail="", extra=16, backend="auto"):
    """Check every detector sample, then compare the read and the NAND."""
    x = board(a, b, payload, tail)
    if extra < 0:
        raise ValueError("nonnegative extra display time required")
    n = 4*b
    engine, windows = sample(x, ((t, -1, 4) for t in range(n+4+extra)), backend)
    seen = inspect(windows, n)
    assert seen.high == (4*min(a, b)+1 if a != b else None)
    assert seen.order == (4*b+1 if a > b else None)
    assert seen.dual == ("10" if a > b else "01")
    if a >= b:
        assert seen.data == payload
    assert seen.nand == int(not (a > b and payload))
    return engine, seen, windows


def stations(a, b, payload, *, tail="", backend="auto", change=None):
    """Read every NAND in chronological order, including an optional diagnostic."""
    if change is not None and not 1 <= change <= b:
        raise ValueError("diagnostic station must be strictly east of the last one")
    x = board(a, b, payload, tail)
    samples = [(4*(b-d)+3, 1+4*d, 1) for d in range(b, -1, -1)]
    edit = None if change is None else (4*(b-change)+3, 1+4*change)
    engine, cells = sample(x, samples, backend, flip=edit)
    for d, cell in zip(range(b, -1, -1), cells, strict=True):
        passed = int(not (a+2*d > b and payload))
        changed = int(change is not None and d < change and a+2*d > b)
        if int(cell) != passed ^ changed:
            raise AssertionError((d, cell, passed, changed))
    return engine, "".join(cells)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("payload", type=int, choices=(0, 1))
    parser.add_argument("--chain", action="store_true")
    parser.add_argument("--change", type=int, help="diagnostic flip at station d")
    parser.add_argument("--tail", default="")
    parser.add_argument("--extra", type=int, default=16)
    parser.add_argument("--backend", default="auto", choices=("auto", "scalar", "avx2", "avx512", "python"))
    args = parser.parse_args()
    engine, seen, windows = replay(args.a, args.b, args.payload, tail=args.tail,
                                   extra=args.extra, backend=args.backend)
    print(engine, "sites -1 through 2")
    for t in range(4*args.b, 4*args.b+4):
        print(f"{t:8d}  {windows[t]}")
    print(seen)
    if args.chain or args.change is not None:
        _, results = stations(args.a, args.b, args.payload, tail=args.tail,
                              backend=args.backend, change=args.change)
        mode = "ordinary" if args.change is None else "diagnostic"
        print(mode, "NAND results east to west", results)
