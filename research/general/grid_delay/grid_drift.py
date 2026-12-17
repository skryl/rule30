"""Infinite laps on a fixed period-49104 western background."""

import argparse
import subprocess
from pathlib import Path

from research.forward_loom.weave.forward_loom_weave import BLOCK, COMMAND, PAD, field
from research.general.grid_delay.grid_delay import limit, number


LAP = "-" + "1" * 7 + "0" * 5 + "-"
SKIP = (4, 1, 1, 3, 2, 1, 1, 2, 1, 2, 1, 2, 1, 1, 5, 1, 3,
        1, 2, 1, 1, 1, 4, 1, 2, 1, 1, 2, 3, 1, 1, 1, 2, 1)


def prelude(x):
    if set(x) - set("01"):
        raise ValueError("expected a binary input")
    return ("1" * (-limit(x) % 34) +
            "".join("-" * (17 * int(b)) + "1" * (1 << i) for i, b in enumerate(x)))


def cold(script):
    """An original Weave field, in increasing order of physical sites."""
    phase = 17
    data = []
    for c in script:
        for b in COMMAND[c]:
            n, offset, _ = BLOCK[b]
            data.append(f"{field(b, phase):0{n}b}"[::-1])
            phase += offset
    if phase % 34 != 17:
        raise AssertionError("phase did not reset")
    return "".join(reversed(data))


def track(t):
    k = 1 + max(t - 727, 0) // 37740
    if t == 726 + 37740 * k:
        return 725 - 11364 * k
    return t - 49104 * k - SKIP[(17 + t) % 34]


def prediction(x):
    """These quantities are never used in the initial row."""
    q = (limit(x) + 33) // 34
    seed = 2969 * q + 477 * x.count("1") + number(x)
    down = x.count("1") % 2
    return seed, down, (726 + 37740 * seed if down else None)


def replay(x, laps, binary=None):
    """Observe the gate and both regenerated control values on one cone."""
    if laps < 1:
        raise ValueError("expected at least one lap")
    if binary is None:
        binary = Path(__file__).resolve().parents[3] / "orbit_fast"
    pattern = cold(LAP)
    prefix = cold(prelude(x))
    if len(pattern) != 49104:
        raise AssertionError("unexpected period")
    shift = (laps + 1) * len(pattern)
    initial = pattern * (laps + 1) + prefix + f"{PAD:0957b}"[::-1]
    seed, down, trigger = prediction(x)
    requests = []
    for k in range(1, laps + 1):
        t = 726 + 37740 * k
        a = 699 + 26 * down + 34 * seed + (37774 - 68 * down) * k
        ray = shift - k * len(pattern)
        requests.append((a, ray, 2, "00" if down else "01"))
        requests.append((a + (928 if down else 980), ray - 1242, 2, "01" if down else "00"))
        if trigger is None or t <= trigger:
            requests.append((t, shift + track(t) - t, 1, str(int(t == trigger))))
    requests.sort()
    length = max(2 * t + pos + n for t, pos, n, _ in requests)
    data = initial.ljust(length, "0") + "\n"
    data += "".join(f"{t} {p} {n}\n" for t, p, n, _ in requests)
    rows = subprocess.run([str(binary), "auto"], input=data, text=True, capture_output=True,
                          check=True).stdout.splitlines()
    if len(rows) != len(requests) + 1:
        raise AssertionError("incomplete samples")
    checked = []
    for (t, p, _, expected), observed in zip(requests, rows[1:]):
        if observed != expected:
            raise AssertionError((t, p - shift, observed, expected))
        checked.append((t, p - shift + t, observed))
    return rows[0], checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x")
    parser.add_argument("--laps", type=int, default=3)
    opts = parser.parse_args()
    print("predicted seed, direction and first high", prediction(opts.x))
    print("observations", replay(opts.x, opts.laps))
