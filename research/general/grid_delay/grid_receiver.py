"""Physical receivers for delay, arithmetic and the first blank-tape taps."""

import argparse
from functools import lru_cache
from pathlib import Path
import subprocess

from research.forward_loom.weave.forward_loom_weave import PAD, pair, step
from research.general.grid_delay import grid_drift as drift
from research.general.grid_delay import grid_order as order
from research.general.grid_delay.grid_delay import number


TIP = (0x722EABC6, 0x18F15FD58)


def bits(z, width):
    """Little-endian sites in increasing spatial order."""
    return f"{z:0{width}b}"[::-1]


def evolve(z, ticks):
    for _ in range(ticks):
        z = step(z)
    return z


def literal(a, width):
    if a not in range(4) or width < 6:
        raise ValueError("use a two-bit bias and at least six rays")
    return (2 * (24 + 2 * (1 - a % 2) + a // 2) + 1) << (width - 6)


def idle(z, width, ticks):
    """Finite evaluation of the pre-contact phase, not the raw-cone replay."""
    mask = (1 << width) - 1
    for t in range(ticks):
        z = step(z | pair(17 + t) << width) & mask
    return z


@lru_cache(maxsize=None)
def taps(a, count):
    """Find the rightmost differences, increasing the window if necessary."""
    if count < 0:
        raise ValueError("negative tap count")
    out = []
    width = 12
    for i in range(count):
        while True:
            raw = literal(a, width)
            delta = raw ^ idle(raw, width, 136 << i)
            if delta:
                out.append(delta.bit_length() - 1 - width)
                break
            width *= 2
    return tuple(out)


def program(x, u, v="", laps=0):
    """The initial row contains the literal turns and tests, never their answers."""
    if laps < 0 or set(x + u + v) - set("01"):
        raise ValueError("use binary words and nonnegative laps")
    return order.code(x, u) + drift.prelude(v) + drift.LAP * laps


def supply(x, u, v="", laps=0):
    return drift.cold(program(x, u, v, laps)) + bits(PAD, 957)


def prediction(x, u, v="", laps=0):
    """Only used by the listener to locate the operation."""
    if len(x) != len(u):
        raise ValueError("use equally long words")
    k = max(1, (1 << len(x)) - 1)
    score = k + number(x) - int(u[::-1] or "0", 2)
    seed, s, _ = drift.prediction(v)
    t = 699 + 26 * s + 34 * (seed + score) + 37536 * k + (37774 - 68 * s) * laps
    return t, s


def coordinate(z, width, ray):
    return (z >> (width + ray)) & 1


def low(z, width):
    return 2 * coordinate(z, width, -5) + coordinate(z, width, -4)


def octet(z, width):
    return 4 * coordinate(z, width, -7) + (low(z, width) + 3) % 4


def contact(a, width, t, s):
    """A small check using only the idle pair and the authenticated pulse."""
    return idle(literal(a, width), width, t) | TIP[s] << width


def cone(initial, samples, binary=None):
    """Evolve one literal initial row. Each sample is a time, offset and width."""
    if binary is None:
        binary = Path(__file__).resolve().parents[3] / "orbit_fast"
    length = max(p + n + 2 * t for t, p, n in samples)
    data = initial.ljust(length, "0") + "\n"
    data += "".join(f"{t} {p} {n}\n" for t, p, n in samples)
    lines = subprocess.run([str(binary), "auto"], input=data, capture_output=True,
                           text=True, check=True).stdout.splitlines()
    if len(lines) != 1 + len(samples):
        raise AssertionError("missing samples")
    return tuple(int(row[::-1], 2) for row in lines[1:])


def replay(x, u, v="", laps=0, a=1, width=10, binary=None):
    """Return raw observations at contact, first read, control, write and XOR."""
    initial = bits(literal(a, width), width) + supply(x, u, v, laps)
    t, s = prediction(x, u, v, laps)
    offsets = (0, 1, 2, 9, 10)
    samples = [(t + d, 0, width + (34 if d == 0 else 0)) for d in offsets]
    values = dict(zip(offsets, cone(initial, samples, binary)))
    top = contact(a, width, t, s)
    if values[0] != top:
        raise AssertionError((t, values[0], top))
    for d in offsets[1:]:
        if values[d] != evolve(top, d) & ((1 << width) - 1):
            raise AssertionError((d, values[d]))
    return t, values


def adder_replay(x, u, operand, second=None, laps=0, binary=None):
    """The half and full adders are separate installations."""
    if operand not in (0, 1) or second not in (0, 1, None):
        raise ValueError("use Boolean operands")
    if second is None:
        width, raw, dt = 6, 36 + 3 * operand, 7
    else:
        width, raw, dt = 9, 289 + 2 * (1 - operand) + 4 * second, 10
    initial = bits(raw, width) + supply(x, u, laps=laps)
    t, _ = prediction(x, u, laps=laps)
    contact_bit, answer = cone(initial, [(t, width - 4, 1), (t + dt, 0, 2)], binary)
    return t, contact_bit, 2 * (answer & 1) + answer // 2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("writer")
    parser.add_argument("query")
    parser.add_argument("control", nargs="?", default="")
    parser.add_argument("--laps", type=int, default=0)
    args = parser.parse_args()
    at, obs = replay(args.writer, args.query, args.control, args.laps)
    print("contact", at, "control", 1 - coordinate(obs[2], 10, -3))
    print("first taps", taps(1, 8))
    print("modulo eight", octet(obs[1], 10), "to", octet(obs[9], 10))
    for delta in obs:
        print(at + delta, bits(obs[delta] & 1023, 10))
