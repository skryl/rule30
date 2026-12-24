"""Read the first and last defects in ordinary Rule 30, without interventions."""

from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def install(k, b, q, data=""):
    if k < 0 or b not in (0, 1) or q not in (0, 1):
        raise ValueError("invalid count or pin")
    m = 2*k + 5
    patch = ("1000111010" + "001010"*(2*m) + "00101011100"
             + str(b) + "00" + str(q) + "0"*31 + binary(data)
             + "0"*(len(data) % 2) + "1")
    return Row(patch, start=1, left="10", right="10")


def ends(cells):
    """Positions in a window beginning at the physical site zero."""
    base = ((1 << (len(cells) + len(cells) % 2))-1) // 3
    diff = int(cells[::-1], 2) ^ base
    if not diff:
        raise AssertionError("lost both ends")
    return (diff & -diff).bit_length()-1, diff.bit_length()-1


def history(row, horizon, backend):
    windows = [(t, 0, len(row.data)+t+5) for t in range(horizon+1)]
    engine, rows = sample(row, windows, backend)
    edges = [ends(cells) for cells in rows]
    if any(right != len(row.data)+t for t, (_, right) in enumerate(edges)):
        raise AssertionError("incorrect eastern edge")
    return engine, rows, edges


def replay(k, b, q, data="", extra=64, backend="auto"):
    if extra < 0:
        raise ValueError("negative horizon")
    initial = install(k, b, q, data)
    date = 12*k + 50
    engine, rows, edges = history(initial, date+4+extra, backend)
    gap = [r-l for l, r in edges]
    left = edges[date][0]
    result = b | q
    new = left + 2*(1-result)
    if (left != date-2 or gap[date] != len(initial.data)+2
            or rows[date][left-1:left+3] != f"000{result}"
            or rows[date+1][left+1] != str(result)
            or rows[date+2][left] != str(1-result)
            or edges[date+2][0] != new
            or rows[date+2][new-1:new+3] != f"00{result}0"
            or gap[date+2] != gap[date]+2*result):
        raise AssertionError((b, q, date, left, new, gap[date:date+3]))
    seen = [0, 0]
    for t, (a, _) in enumerate(edges[:-2]):
        command = rows[t][a-1:a+3]
        if a % 2 or command not in ("0000", "0010"):
            continue
        control = int(rows[t+1][a+1])
        if (control != int(command[2]) or int(rows[t+2][a]) != 1-control
                or (gap[t+2] == gap[t]+2) != bool(control)):
            raise AssertionError(("spacing update", t, a))
        if control and (edges[t+2][0] != a or rows[t+2][a-1:a+3] != "0000"):
            raise AssertionError(("return", t, a))
        seen[control] += 1
    return engine, date, gap[date:date+5:2], seen


def compare(count, depth, backend="auto"):
    """Same endpoint, same moving eastern samples, different gap histories."""
    if count < 1 or depth < 0:
        raise ValueError("positive number of rows and nonnegative depth required")
    bound = 2*(count-1)+5 + depth
    end = 57+12*bound
    horizon = 6*(2*(count-1)+5)+8
    witness = None
    traces = set()
    for k in range(count):
        m = 2*k + 5
        row = install(k, 0, 0, "0"*(12*(bound-m)))
        _, rows, edges = history(row, horizon, backend)
        observed = [cells[end-depth+t:] for t, cells in enumerate(rows)]
        if witness is None:
            witness = observed
        elif observed != witness:
            raise AssertionError("different eastern light fronts")
        trace = tuple(r-l for l, r in edges)
        if trace[6*m+8] != end-6 or any(trace[12*i+38] != end-8 for i in range(k)):
            raise AssertionError(("lost separation", k))
        traces.add(trace)
    if len(traces) != count:
        raise AssertionError("duplicate histories")
    return len(traces)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=4)
    parser.add_argument("--data", default="101001")
    parser.add_argument("--extra", type=int, default=128)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for bit, pin in product((0, 1), repeat=2):
        name, t, spans, branches = replay(args.k, bit, pin, args.data,
                                          args.extra, args.backend)
        print(f"{name}  tick={t}  b={bit}  q={pin}  spans={spans}  branches={branches}")
    print("distinct histories", compare(7, 12, args.backend))
