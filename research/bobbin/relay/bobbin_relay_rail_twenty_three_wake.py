"""One computed contact controls an entire periodic Rule 30 suffix.

The two modes receive the same script, on common periodic exteriors.
At the decision tick their orbits differ at a single raw site. A
separate diagnostic run can flip that generated contact once. The
normal runs leave every cell untouched.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_program import (
    HISTORY, TESTS, append, check,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

MASK = 0x1AFA51343
PLATE = int(field("100000")[::-1], 2)
WEST = field("0100100000")
GAIN = int(WEST[::-1], 2)


def align(ops):
    """Up to eighteen hold digits align the absolute western phase."""
    ops = tuple(ops)
    for op in ops:
        check(op)
    width = sum(72 if op in TESTS else 800 for op in ops)
    return ("10.",)*((9*width) % 19) + ops


@lru_cache(maxsize=16)
def compile_stock(ops: tuple[str, ...], positive: bool):
    """Only instructions and mode enter this inverse-strip encoder."""
    builder = _Compiler()
    for op in align(ops):
        append(builder, op)
    append(builder, "11.")
    builder.append(PLATE ^ (MASK if positive else 0), 90, HISTORY*5)
    append(builder, "00+")
    append(builder, "P")
    target = masks(HISTORY*(builder.depth//12))
    for _ in range(builder.depth+1):
        if builder.planes == target:
            break
        builder.append(GAIN, 152, "")
    else:
        raise RuntimeError("the periodic suffix failed to synchronize")
    return builder.word, builder.width


def install(ops, carry=0, positive=False) -> Row:
    if carry not in (0, 1) or positive not in (False, True):
        raise ValueError("expected single-bit carry and selector")
    stock, width = compile_stock(tuple(ops), bool(positive))
    return Row(f"{stock:0{width}b}{HEAD[carry]:016b}", -15-width, WEST)


def contact(ops):
    """Physical tick and site of the only difference between modes."""
    t, n = 549, 816
    for op in align(ops):
        t, n = (t+48, n+72) if op in TESTS else (t+540, n+800)
    return t, t-n


def station(pin, j, r=0):
    """After j gain words, inspect candidate pulse index r."""
    if min(j, r) < 0:
        raise ValueError("negative station or pulse")
    t, site = pin
    return t+648+96*j+12*r, site-314-56*j+12*r


@dataclass(frozen=True)
class Result:
    pin: int
    signal: str
    pulses: tuple[int, ...]


def read(row: Row, ops, count, *, trial=False, backend="auto"):
    """Sample each fixed report and scan a second time dimension for delays.

    For the diagnostic the contact itself is read before the flip.
    One ordinary orbit supplies every subsequent sample. The three
    schedules depend only on program geometry and the requested horizon.
    """
    if count < 1:
        raise ValueError("expected at least one report")
    pin = contact(ops)
    windows = [pin]
    for j in range(1, count+1):
        windows.extend(station(pin, j, r) for r in range(j+1))
    keys = sorted(windows)
    engine, cells = sample(row, [(t, site, 1) for t, site in keys], backend,
                           flip=pin if trial else None)
    bits = dict(zip(keys, cells, strict=True))
    delays, signal = [], []
    for j in range(1, count+1):
        signal.append(bits[station(pin, j)])
        for r in range(j+1):
            if bits[station(pin, j, r)] == "1":
                delays.append(r)
                break
        else:
            raise ValueError("no pulse end found, check the arithmetic prefix")
    return engine, Result(int(bits[pin]), "".join(signal), tuple(delays))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops", nargs="*", default=["00+"])
    parser.add_argument("--carry", type=int, choices=(0, 1), default=0)
    parser.add_argument("--reports", type=int, default=8)
    parser.add_argument("--trial", action="store_true")
    args = parser.parse_args()
    print("tick, site", contact(args.ops))
    for positive in (False, True):
        row = install(args.ops, args.carry, positive)
        print("positive" if positive else "zero", "patch", len(row.data))
        for trial in ([False, True] if args.trial else [False]):
            engine, result = read(row, args.ops, args.reports, trial=trial)
            print("  flip" if trial else "  run ", engine, result)


if __name__ == "__main__":
    main()
