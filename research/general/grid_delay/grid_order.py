"""Two independent input words and one time-only path on an endless counter."""

import argparse
import subprocess
from pathlib import Path

from research.forward_loom.weave.forward_loom_weave import PAD
from research.general.grid_delay.grid_delay import ask, limit, number, write
from research.general.grid_delay.grid_drift import cold, LAP


def geometry(n):
    units = max(1, (1 << n) - 1)
    gap = 0 if n <= 1 else 1 << (12 * (n - 1))
    return units, gap, 1111 * gap + 6 * units


def path(t):
    """The complete one-cell address, with no argument except time."""
    k = max(t - 701, 0) // 37740
    n = 1 + max(0, k.bit_length() - 1) // 12
    units, _, first = geometry(n)
    if t == 701 + 37740 * k and first <= k <= first + units:
        return 697 - 11364 * k
    return t + 957


def code(x, u):
    if len(x) != len(u):
        raise ValueError("use equally long words")
    units, _, _ = geometry(len(x))
    return (write(x) + "-" * (2 * (units - len(x))) + "0" * (units - limit(x))
            + "1" * (11 * units - limit(x)) + ask(u))


def witness(x, u):
    """Predicted witness only. The row and all addresses are already fixed."""
    _, _, first = geometry(len(x))
    delta = int(u[::-1] or "0", 2) - number(x)
    return None if delta < 0 else 701 + 37740 * (first + delta)


def replay(x, u, binary=None):
    """Every nonblank path sample through the first complete window."""
    if len(x) > 1:
        raise ValueError("raw replay covers width zero or one")
    if binary is None:
        binary = Path(__file__).resolve().parents[3] / "orbit_fast"
    prefix = cold(code(x, u))
    period = cold(LAP)
    if len(prefix) != len(period) or len(period) != 49104:
        raise AssertionError("expected a one-period writer")
    start = -8 * len(period)
    initial = period * 7 + prefix + f"{PAD:0957b}"[::-1]
    samples = []
    for k in (6, 7):
        t = 701 + 37740 * k
        site = path(t)
        # These five cells are the full backward cone for two ticks.
        ray = site - t - start
        samples.extend([(t - 2, ray, 5), (t, ray, 1)])
    length = max(2 * t + p + n for t, p, n in samples)
    data = initial.ljust(length, "0") + "\n"
    data += "".join(f"{t} {p} {n}\n" for t, p, n in samples)
    result = subprocess.run([str(binary), "auto"], input=data, text=True, capture_output=True,
                            check=True).stdout.splitlines()
    if len(result) != 5:
        raise AssertionError("incomplete samples")
    values = [(t, t + p + start, s) for (t, p, _), s in zip(samples, result[1:])]
    hit = witness(x, u)
    for (_, _, gate), (t, _, value) in zip(values[::2], values[1::2]):
        if hit is None or t >= hit:
            expect = "1" if t == hit else "0"
            if gate != ("10000" if t == hit else "10001") or value != expect:
                raise AssertionError((t, gate, value, expect))
    return result[0], values


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x")
    parser.add_argument("query")
    parser.add_argument("--raw", action="store_true")
    args = parser.parse_args()
    print("writer", code(args.x, args.query))
    print("predicted witness", witness(args.x, args.query))
    if args.raw:
        print("observations", replay(args.x, args.query))
