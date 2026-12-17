"""A remote signed input writes payload bit six of a steering word.

The low preparation is computed for a reference clock before launch.
All later motion and the return to the station use ordinary Rule 30.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.general.orbits import orbits
from research.quick_library.steer.quick_library_steer import EAST, WEST_TAIL, bits, strip
from research.quick_library.steer_signal.quick_library_steer_signal import first
from research.general.rule30.rule30 import Row, binary


def mark(b):
    return 0x216A9C7F2A | (b << 36)


def anchor(ticks):
    """Target ray. The last summand fixes the left plate's spatial phase."""
    return 42*ticks + 48 + (-18*ticks-12) % 137


def layout(n):
    if n < 0:
        raise ValueError("nonnegative level required")
    ticks = 808 + 1010*n
    ray = anchor(ticks)
    site = ray + 750 + 909*n
    return ticks, ray, site


def _chunk(code):
    """Undo the update on eight rays, with two known input bits on the right."""
    x = code >> 8
    for i in reversed(range(8)):
        x = 2*x + (((code >> i) & 1) ^ bool(x & 3))
    return x & 255


INVERSE = tuple(_chunk(k) for k in range(1024))


def prelude(ray, clock):
    """Return launch sites 0 through ray using only two reference traces.

    clock[u] packs the bits at ray+1 and ray+2 at tick u. The chunks
    run in descending spatial order, so each supplies the next boundary.
    """
    raw = strip(36-ray, ray-36) + bits(mark(0), 37)
    pad = (-len(raw)) % 8
    data = bytearray(int(raw[::-1]+"0"*pad, 2).to_bytes((len(raw)+pad)//8, "big"))
    for case in reversed(clock):
        right = case
        for i, byte in enumerate(data):
            x = INVERSE[byte | ((right & 3) << 8)]
            data[i] = right = x
    return bits(int.from_bytes(data, "big") >> pad, ray+1)


@lru_cache(maxsize=4)
def base(n):
    ticks, ray, _ = layout(n)
    clock = [stock(-93, t)+2*stock(-92, t) for t in range(ticks)]
    return prelude(ray, clock)


def launch(n, invert, b, wake=""):
    """The bit is literal, followed by an arbitrary finite binary string."""
    if invert not in (0, 1) or b not in (0, 1):
        raise ValueError("two bits required")
    _, ray, site = layout(n)
    mask = 75489 if invert else 38625
    high = "".join(str(stock(i) ^ (i >= 32 and ((mask >> (i-32)) & 1)))
                   for i in range(51+ray-site, 50))
    return Row(base(n)+high+str(int(b))+binary(wake), 0, WEST_TAIL)


@dataclass(frozen=True)
class Result:
    runner: str
    ticks: int
    target: int
    decision: int
    signal_tick: int | None
    through: int


def check(row, ticks, ray, expected, *, full=True, backend="auto", samples=()):
    """Replay a transfer. In short mode stop after the direction decision."""
    j = ray + ticks - 36
    assert ray == anchor(ticks)
    checks = dict(samples)
    checks[ticks-1, ray+ticks-1, 3] = f"10{1-expected}"
    checks[ticks, j-137, 175] = strip(-137, 137)+bits(mark(expected), 38)
    checks[ticks+11, j+27, 1] = str(expected)
    if not expected:
        checks[ticks+11, j+1, 32] = bits(EAST, 32)
    through = ticks+11 if not full else ticks+220+65*((j+18)//19)
    column = [(t, 0, 1) for t in range(through+1)]
    windows = sorted(set(checks) | set(column))
    runner, cells = orbits.sample(row, windows, backend)
    seen = dict(zip(windows, cells))
    for key, value in checks.items():
        assert seen[key] == value, (key, value, seen[key])
    signal = first("".join(seen[p] for p in column))
    assert signal is None or signal >= ticks+11
    if full:
        assert (signal is not None) == bool(expected)
    return Result(runner, ticks, ray+ticks, int(seen[ticks+11, j+27, 1]), signal, through)


def replay(n, invert, b, wake="", *, full=True, backend="auto"):
    row = launch(n, invert, b, wake)
    ticks, ray, site = layout(n)
    samples = {(0, site, len(wake)+1): str(int(b))+wake}
    for u in range(ticks-1):
        samples[u, ray+u+1, 2] = f"{stock(-93, u)}{stock(-92, u)}"
    return check(row, ticks, ray, invert ^ b, full=full, backend=backend, samples=samples)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=0)
    parser.add_argument("--invert", action="store_true")
    parser.add_argument("--wake", default="")
    args = parser.parse_args()
    for bit in (0, 1):
        print(bit, replay(args.n, args.invert, bit, args.wake))
