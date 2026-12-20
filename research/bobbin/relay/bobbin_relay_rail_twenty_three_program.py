"""Full-adder programs with a reusable counter comparison in Rule 30.

Digit instructions put the operand bits first and the counter operation
last. For example 10+ adds the live sum bit to the register. Z tests
zero, P tests positive. Both tests place the result in the next carry
and clear the register. The main run never edits a cell.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import (
    CONTROL, HEAD, command, field,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_ripple import HISTORY, NEUTRAL
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

TESTS = {"P": (0x9375, "220012202021"[::-1]), "Z": (0xDC05, "202001212001"[::-1])}
COAST = int(field("0000")[::-1], 2)
WEST = f"{NEUTRAL:020b}"[::-1]


def check(op: str):
    if op in TESTS:
        return
    if len(op) != 3 or set(op[:2])-set("01") or op[2] not in CONTROL:
        raise ValueError(f"unknown instruction {op!r}")


def append(builder: _Compiler, op: str):
    check(op)
    if op in TESTS:
        key, lead = TESTS[op]
        builder.append(key, 16, lead)
        builder.append(COAST, 56, HISTORY*3)
    else:
        w = command(int(op[0]), int(op[1]), op[2])
        builder.append(int(w[::-1], 2), 800, HISTORY*45)


@lru_cache(maxsize=8)
def compile_stock(ops: tuple[str, ...]):
    """No incoming carry or evaluated register enters this encoder."""
    builder = _Compiler()
    for op in ops:
        append(builder, op)
    extra = builder.width//4 % 5
    for _ in range(extra):
        builder.append(COAST, 56, "")
    if builder.depth:
        target = masks(HISTORY*(builder.depth//12))
        for _ in range(builder.depth+1):
            if builder.planes == target:
                break
            builder.append(NEUTRAL, 20, "")
        else:
            raise RuntimeError("the 20-ray tail failed to synchronize")
    return builder.word, builder.width


def install(ops, carry=0) -> Row:
    if carry not in (0, 1):
        raise ValueError("expected a single carry bit")
    stock, width = compile_stock(tuple(ops))
    bits = (stock << 16) | HEAD[carry]
    return Row(f"{bits:0{16+width}b}", -15-width, WEST)


@dataclass(frozen=True)
class Event:
    op: str
    tick: int
    ray: int
    count: int
    carry: int
    signal: int | None


def positions(ops, echoes):
    """Supply the sampling geometry, including every candidate count."""
    t, n, limit = 0, 16, 0
    for op in ops:
        check(op)
        yield op, t, n, limit
        if op in TESTS:
            t, n, limit = t+48, n+72, 0
        else:
            t, n, limit = t+540, n+800, limit+1
    extra = (n-16)//4 % 5
    for k in range(echoes):
        yield "echo", t+36*extra+12*k, n+56*extra+20*k, limit


def read(row: Row, ops, echoes=1, *, backend="auto", flip=None):
    """Recover both registers from the first non-11 pair in each scan.

    For a digit, signal is the output sum. For a comparison it is the
    incoming nonzero contact. A diagnostic flip, if present, is applied
    only after sampling the specified tick in a separate replay.
    """
    schedule = list(positions(ops, echoes))
    if echoes < 0 or not schedule:
        raise ValueError("expected a nonempty schedule")
    windows = set()
    for op, t, n, limit in schedule:
        for i in range(limit+1):
            for d in (6, 9):
                windows.add((t+12*i+d, n-1))
            if op not in TESTS and op != "echo":
                windows.add((t+12*i+351, n+507))
        if op in TESTS:
            windows.add((t+9, n))
    keys = sorted(windows)
    engine, cells = sample(row, [(t, t-n, 1) for t, n in keys], backend, flip=flip)
    bits = dict(zip(keys, map(int, cells), strict=True))
    trace = []
    for op, t, n, limit in schedule:
        for i in range(limit+1):
            c = bits[t+12*i+6, n-1]
            if not (c and bits[t+12*i+9, n-1]):
                break
        else:
            raise ValueError("no marker on the scheduled track")
        if op in TESTS:
            z = bits[t+9, n]
        elif op == "echo":
            z = None
        else:
            z = bits[t+12*i+351, n+507]
            if op[2] == "-" and z and not i:
                raise ValueError(f"illegal debit at instruction {len(trace)}")
        trace.append(Event(op, t, n, i, c, z))
    return engine, trace


def repeat(rounds, carry=0, *, trial=None, backend="auto"):
    """A finite prefix of the infinite loop. Trial flips one comparison pin."""
    if rounds < 1 or (trial is not None and not 0 <= trial < rounds):
        raise ValueError("invalid round")
    row = install(("00+", "Z")*rounds, carry)
    windows = [(588*j+549, -267-284*j, 1) for j in range(rounds)]
    flip = None if trial is None else windows[trial][:2]
    backend, values = sample(row, windows, backend, flip=flip)
    return backend, "".join(values)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops", nargs="*", default="10+ 01+ 11. 00- Z 00+ P 10+ 01+ 11.".split())
    parser.add_argument("--carry", type=int, default=0, choices=(0, 1))
    parser.add_argument("--echoes", type=int, default=3)
    parser.add_argument("--rounds", type=int)
    parser.add_argument("--trial", type=int)
    args = parser.parse_args()
    if args.rounds is not None:
        print(*repeat(args.rounds, args.carry, trial=args.trial))
        return
    if args.trial is not None:
        parser.error("use --rounds with --trial")
    row = install(args.ops, args.carry)
    engine, trace = read(row, args.ops, args.echoes)
    print(f"{engine}   finite patch {len(row.data)}   western period {len(row.left)}")
    print("op      tick      ray     pulses    carry    sum or contact")
    for e in trace:
        z = "-" if e.signal is None else str(e.signal)
        print(f"{e.op:4} {e.tick:7} {e.ray:8} {e.count:10} {e.carry:8} {z:>10}")


if __name__ == "__main__":
    main()
