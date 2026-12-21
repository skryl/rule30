"""Independent sparse Rule 30 inputs on one unedited orbit.

A moving ray reads every prefix. The paired version has two independent
literal cells per command. Large proofs use dates well beyond simulation.
"""
from argparse import ArgumentParser

from research.general.grid_revisit.grid_revisit_majority_rotor import tiles
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import TRACES, unscan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def dates(n, extra=0, *, limit=100000):
    """Reject infeasible direct runs before constructing enormous integers."""
    if n < 1 or extra < 0 or limit < 0:
        raise ValueError("need a nonempty stream and nonnegative sizes")
    t = 0
    result = [t]
    while len(result) < n:
        exponent = extra+2*t
        if exponent >= limit.bit_length() or t + (1 << exponent) > limit:
            raise ValueError(f"next reporting gap is 2^{exponent}, beyond the replay budget")
        t += 1 << exponent
        result.append(t)
    return result


def prepare(first, second=None, *, reserve="", limit=100000):
    """First and second are in arrival order, reserve is in increasing site order."""
    if second is not None and len(binary(second)) != len(first):
        raise ValueError("the two operand strings must have equal length")
    w = len(binary(reserve))
    paired = int(second is not None)
    ts = dates(len(binary(first)), w+paired, limit=limit)
    cells = bytearray(b"0"*(2*ts[-1]+1+paired))
    for i, t in enumerate(ts):
        cells[2*t] = ord(first[i])
        if paired:
            cells[2*t+1] = ord(second[i])
    return Row(reserve + cells.decode(), -w), ts


def replay(first, second=None, *, flip_at=None, limit=100000, backend="auto"):
    row, ts = prepare(first, second, limit=limit)
    flip = None
    if flip_at is not None:
        if not 0 <= flip_at < len(ts):
            raise ValueError("invalid report index")
        flip = ts[flip_at], ts[flip_at]
    engine, outputs = sample(row, [(t, t, 1+int(second is not None)) for t in ts], backend, flip=flip)
    return engine, list(zip(ts, outputs))


def combine(a, b):
    """Reference only. The simulation never calls this."""
    x, y = a
    u, v = b
    return x ^ ((1-y) & u), y ^ (u | v)


def model(first, second):
    commands = list(zip(map(int, first), map(int, second), strict=True))
    results = []
    for i, state in enumerate(commands):
        for a in reversed(commands[:i]):
            state = combine(a, state)
        results.append("".join(map(str, state)))
    return results


def station(first, second=None, *, backend="auto"):
    """First release of the reusable marker receiver. Later dates are enormous."""
    if len(first) != 1:
        raise ValueError("the direct receiver demo covers exactly the first report")
    raw = f"{0x36:08b}"[::-1] + unscan("0", tiles("11010000"))
    if second is None:
        reserve = raw[::-1]
    else:
        # The high at site -1 masks site zero from the prewound receiver.
        reserve = unscan("2", raw)[::-1] + "1"
    row, _ = prepare(first, second, reserve=reserve)
    start = 85 + int(second is not None)
    engine, pairs = sample(row, [(t, t-len(reserve), 2) for t in range(start, start+12)], backend)
    trace = "".join(str(min(int(x, 2), 2)) for x in pairs)
    for i, code in enumerate(TRACES):
        if trace.startswith(code):
            return engine, i
    raise RuntimeError("no register marker")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("first")
    parser.add_argument("second", nargs="?")
    parser.add_argument("--flip", type=int)
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--station", action="store_true")
    args = parser.parse_args()
    try:
        if args.station:
            if args.flip is not None:
                parser.error("use --flip on a stream replay")
            name, marker = station(args.first, args.second)
            print(name, "M"+str(marker))
        else:
            name, reports = replay(args.first, args.second, flip_at=args.flip, limit=args.limit)
            print(name)
            for tick, result in reports:
                print(tick, result)
    except ValueError as exc:
        parser.error(str(exc))
