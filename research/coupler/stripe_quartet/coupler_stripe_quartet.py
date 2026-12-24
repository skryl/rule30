"""Four recurring commands eight sites after each suitable moving tap."""

from argparse import ArgumentParser
from research.bobbin.logic_return import (
    bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank as bank,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def unary(code, old):
    return (old, 1-old, 1, 0)[code]


def single(p, width=1024):
    """Locate a clock on the one-cell row by packed forward evolution."""
    if p < 2 or p & (p-1) or width < 1:
        raise ValueError("expected a power of two >= 2 and a positive search width")
    mask = (1 << (width+1))-1
    z = 1
    previous = z
    for j in range(width+1):
        for _ in range(p):
            z = ((z << 2) ^ ((z << 1) | z)) & mask
        if j and (z ^ previous) >> j & 1:
            return Row("1"), j*p+1, j, p
        previous = z
    raise ValueError("increase the search width")


def check(row, start, k, p, backend="auto", value=None):
    """Sample every actual cell of the controller at every tick, without edits."""
    wait = 8*(2*p+20)
    stop = wait+4*p+20
    windows = [(u, k-u, 10) for u in range(start, start+stop+1)]
    engine, raw = sample(row, windows, backend)
    states = [tuple(map(int, s)) for s in raw]
    if value is not None and states[0][0] != value:
        raise AssertionError("incorrect launch result")
    last = [None]*4
    commands = []
    delays = []
    for d, row in enumerate(states[:-1]):
        q, one, y, c, f, g, u, v, old, mem = row
        after = states[d+1]
        op = u+2*v
        commands.append(op)
        if one != 1 or after[2] != 1-q:
            raise AssertionError(("readout", d, row))
        if d >= p and states[d-p][0] == q:
            raise AssertionError(("missing half-period", d))
        if after[8] != unary(op, old) or after[9] != (v ^ (old | mem)):
            raise AssertionError(("write", d, op, old, after))
        if d+2 <= stop and op in (2, 3):
            # The result of this instruction chooses the next operation.
            expected = 1-after[7] if op == 2 else after[7] ^ after[9]
            if states[d+2][9] != expected:
                raise AssertionError(("next gate", d))
        if d:
            last[op] = d
            if d >= 2*p+18:
                if None in last or d-min(last) >= 2*p+18:
                    raise AssertionError(("missing instruction", d, last))
                delays.append(d-min(last)+1)
        if d >= 7 and d+p <= stop and states[d-7][0] != states[d-7+p][0]:
            if all(states[i][6:8] == states[i+p][6:8] for i in range(d-7, d)):
                raise AssertionError(("pulse information lost", d))
        if d >= wait+2*p and row != states[d-2*p]:
            raise AssertionError(("late repeat", d))
    cycle = commands[wait:wait+2*p]
    if set(cycle) != set(range(4)) or cycle[:p] == cycle[p:]:
        raise AssertionError(("wrong period", cycle))
    return engine, "".join(map(str, cycle)), max(delays), tuple(commands)


def pair(kind="pin", low=(), backend="auto"):
    """Compare two sources using one common schedule and the same raw cells."""
    traces = []
    for bit in (0, 1):
        if kind == "pin":
            row, s, k, _, _ = bank.direct(bit, low)
        elif kind == "compare":
            row, s, k, _, _ = bank.comparison(2-bit, 1+bit, low, backend=backend)
        else:
            raise ValueError("expected pin or compare")
        engine, period, delay, trace = check(row, s, k, 4 << len(low), backend, bit)
        traces.append((s, k, engine, period, delay, trace))
    x, y = traces
    if (x[0], x[1]) != (y[0], y[1]):
        raise AssertionError("address or time changed")
    same = 0
    for a, b in zip(x[-1], y[-1]):
        same = same+1 if a == b else 0
        if same >= 7:
            raise AssertionError("no control difference in seven ticks")
    return tuple(t[:-1] for t in traces)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("source", nargs="?", choices=("single", "pin", "compare"), default="single")
    p.add_argument("--half", type=int, nargs="+", default=[2, 4, 8])
    p.add_argument("--width", type=int, default=1024)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    if args.source == "single":
        for n in args.half:
            row, s, k, h = single(n, args.width)
            engine, loop, delay, _ = check(row, s, k, h, args.backend)
            print(f"{engine}  tap {k}  target {k+8}  checked from tick {s}  "
                  f"cycle {loop}  sampled cover {delay}")
    else:
        for bit, (s, k, engine, loop, delay) in enumerate(pair(args.source, backend=args.backend)):
            print(f"{engine}  input {bit}  tap {k}  target {k+8}  checked from tick {s}  "
                  f"cycle {loop}  sampled cover {delay}")


if __name__ == "__main__":
    main()
