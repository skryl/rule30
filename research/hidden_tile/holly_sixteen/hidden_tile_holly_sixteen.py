"""Replay a four-bit moving register and read the common 400-site launch."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PHASES = (
    45863155, 164292800, 308976198, 4111078851, 641195824, 67291056, 149898072, 37227766,
    263375955, 1096015232, 56982193382, 30287286211, 977050672, 36649942960, 67039196632,
    38368109686,
)
WIDTHS = (27, 30, 32, 32, 30, 29, 28, 30, 31, 33, 36, 36, 37, 37, 38, 37)
LIVE = (2, 4, 1, 8, 0, 5, 11, 9, 15, 14, 12, 13, 6, 3, 7, 10)
SENT = (1, 7, 10, 0, 2, 13, 14, 9, 8, 15, 6, 11, 5, 3, 12, 4)
SPIN = 612993
FIRE = 210616
TAPS = (15, 19, 23, 24)
OUTPUT = (262, 268, 278, 293)


def evolve(z, ticks):
    for _ in range(ticks):
        z ^= (z >> 1) | (z >> 2)
    return z


@lru_cache(maxsize=16)
def west(steps, future, backend):
    """Preload one control strip shared by the sixteen possible inputs."""
    if steps < 0 or any(c not in "01" for c in future):
        raise ValueError("expected a nonnegative count and binary future")
    y = preload(future, 640, (0,), backend) + "0"*1280
    y = load((FIRE,), y, backend)
    pairs = tuple(evolve(SPIN, t) & 3 for t in range(16))
    for _ in range(steps):
        y = preload(y, 16, pairs, backend) + word(SPIN, 23)
    return y


def pulse(i):
    stem = evolve((PHASES[i] << 19) | FIRE, 13)
    return word(evolve(stem << 1280, 640) % (1 << 400), 400)


def replay(i, steps=16, *, future="0111010011010010", right="0", backend="auto"):
    """Read each phase and the final launched word on one unedited orbit."""
    if i not in range(16):
        raise ValueError("expected a phase from 0 to 15")
    y = west(steps, future, backend)
    row = Row(y + word(PHASES[i], WIDTHS[i]), -len(y), right=right)
    windows, expected = [], []
    for k in range(steps+1):
        j = (i+k) % 16
        windows.append((16*k, -7*k, WIDTHS[j]))
        expected.append(word(PHASES[j], WIDTHS[j]))
        if k < steps:
            windows.extend((16*k+10, -7*k+a, 1) for a in TAPS)
            expected.extend(word(LIVE[j], 4))
    t, x, end = 16*steps+653, -7*steps-646, (i+steps) % 16
    windows.append((t, x-len(future), len(future)+400))
    expected.append(future + pulse(end))
    actual, result = sample(row, windows, backend)
    for p, (v, w) in enumerate(zip(result, expected, strict=True)):
        if v != w:
            raise AssertionError((windows[p], v, w))
    reads = tuple(int("".join(result[5*k+1:5*k+5])[::-1], 2) for k in range(steps))
    output = sum(int(result[-1][len(future)+a]) << j for j, a in enumerate(OUTPUT))
    if output != SENT[end]:
        raise AssertionError(("output", output, end))
    return actual, reads, output


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--steps", type=int, default=16)
    args = parser.parse_args()
    print("phase  live four-bit readings (hex)  launch")
    try:
        for i in range(16):
            backend, values, out = replay(i, args.steps)
            shown = " ".join(format(v, "x") for v in values)
            print(f"{i:5d}  {shown}  {out:x}")
    except ValueError as exc:
        parser.error(str(exc))
    print(backend)


if __name__ == "__main__":
    main()
