"""A signed Rule 30 counter. The installer never computes a parity or a balance."""

import argparse
import subprocess
from pathlib import Path

from research.forward_loom.balance.forward_loom_balance import score, west
from research.forward_loom.scale.forward_loom_scale import MARK, install


def limit(x):
    return (1 << len(x)) - 1


def write(x, positive=True, weight=1):
    """Test the generated bit after each turn, then undo all turns."""
    if set(x) - set("01"):
        raise ValueError("expected a binary input")
    packet = "1" if positive else "0"
    return ("".join(("-" if b == "1" else "") + packet * (weight << i)
                    for i, b in enumerate(x))
            + "".join("-" if b == "1" else "--" for b in reversed(x)))


def ask(u, weight=1):
    if set(u) - set("01"):
        raise ValueError("expected a binary query")
    return "".join(b * (weight << i) for i, b in enumerate(u))


def build(x, edits, u, g=0):
    """Return the script, threshold and shape-only sample schedule.

    Each sample gives a tick and a depth measured west from the launch ray.
    """
    if g < 0:
        raise ValueError("negative retention length")
    tests = limit(x) + 5 * limit(x) + 19 + g
    flips, bias = 2 * len(x), 0
    w = write(x) + "1" * (5 * limit(x) + 19 + g)
    probes = []
    for i in range(len(edits) + 1):
        if i:
            edit = edits[i - 1]
            if not edit or edit[0] not in "+-":
                raise ValueError("an edit needs a leading + or -")
            y = edit[1:]
            k = limit(y)
            tests += 2 * k
            flips += 2 * len(y)
            bias += k
            w += write(y, edit[0] == "+") + ("0" if edit[0] == "+" else "1") * k
        probes.append((80163 * tests + 954 * flips + 918 * bias + 699,
                       104895 * tests + 1242 * flips))
    return w + ask(u), bias + limit(u), probes


def bank(x, u, g=0):
    """All bank addresses at each snapshot, independent of the words."""
    if g < 0:
        raise ValueError("negative retention length")
    k = limit(x)
    script = write(x, weight=106) + "-" * (102 * k + 2 * g) + ask(u, 106)
    snapshots = []
    for j in range(g + 1):
        t = 80163 * (106 * k) + 1908 * len(x) + 699 + 97308 * k + 1908 * j
        base = 104895 * (106 * k) + 2484 * len(x)
        depths = [base + 2484 * (51 * (k - i) + j) for i in range(k + 1)]
        snapshots.append((t, depths))
    return script, 106 * limit(u), snapshots


def number(x):
    """Independent expected value, used only to check an installed run."""
    s = n = 0
    for i, bit in enumerate(x):
        s ^= int(bit)
        n |= s << i
    return n


def expected(x, edits):
    n = number(x)
    yield n
    for edit in edits:
        n += (1 if edit[0] == "+" else -1) * number(edit[1:])
        yield n


def replay(x, edits, u, g=0, binary=None):
    """Use one finite cone with no resets, assignments or intermediate edits.

    Sample the gate before and after each update, plus the detector at its
    late decision tick. This is not an exhaustive search for earlier reports.
    """
    if binary is None:
        binary = Path(__file__).resolve().parents[3] / "orbit_fast"
    w, threshold, probes = build(x, edits, u, g)
    panel, pin, phase, stop = install(w, threshold, 0)
    stripe, depth = west(phase, stop, 0)
    bits = bin((panel << depth) | stripe)[2:][::-1]
    requests = []
    for t, d in probes:
        origin = stop + depth + pin - 957 - d
        requests.extend([(t, origin - 2, 3), (t + 1, origin - 2, 1)])
    requests.append((stop + 1224, depth - 1224 - 64, 65))
    length = max(2 * t + pos + n for t, pos, n in requests)
    stream = bits.ljust(length, "0") + "\n"
    stream += "".join(f"{t} {pos} {n}\n" for t, pos, n in requests)
    output = subprocess.run([str(binary), "auto"], input=stream, text=True,
                            capture_output=True, check=True).stdout.splitlines()
    backend, *samples, marker = output
    if len(samples) != 2 * len(probes):
        raise AssertionError("incomplete raw samples")
    checks = []
    for (t, d), a, b, n in zip(probes, samples[::2], samples[1::2], expected(x, edits)):
        if n >= 0 and (a != "00" + str(int(n > 0)) or a[2] != b):
            raise AssertionError((t, d, a, b, n))
        checks.append((t, pin - 957 - d + t, a, b, n))
    hit = int(marker[::-1], 2) == MARK
    h = score(w, 0)
    if h >= threshold and hit != (h > threshold):
        raise AssertionError((stop, hit, h, threshold))
    return backend, checks, (stop + 1224, hit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x")
    parser.add_argument("query")
    parser.add_argument("edits", nargs="*")
    parser.add_argument("--hold", type=int, default=0)
    parser.add_argument("--raw", action="store_true")
    args = parser.parse_args()
    if args.raw:
        print(replay(args.x, args.edits, args.query, args.hold))
    else:
        w, k, probes = build(args.x, args.edits, args.query, args.hold)
        print("script", w)
        print("score", score(w, 0), "threshold", k)
        for (t, d), z in zip(probes, expected(args.x, args.edits)):
            print("tick", t, "depth", d, "balance", z)
