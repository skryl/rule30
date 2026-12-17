"""Send Bobbin's two first-successor contacts to one remote station."""
from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits.orbits import EXE, first, sample
from research.quick_library.steer.quick_library_steer import ALARM, EAST, WEST, WEST_TAIL, bits, strip
from research.general.rule30.rule30 import Row
from research.watch_head_canal.harbor.watch_head_canal_harbor import KEYS, RAW, expected, suffix

TICK, PAD = 768, 0xc6a13b46


def position(n):
    if n < 0:
        raise ValueError("expected a nonnegative distance index")
    return 35175 + 2603*n


@lru_cache(maxsize=3)
def adapter(z):
    # Two moving columns at the boundary. No successor contact is read.
    a = b = 0
    for t in range(TICK):
        a |= (z & 1) << t
        b |= ((z >> 1) & 1) << t
        z ^= (z >> 1) | (z >> 2)
    # Invert x_i(t+1) = x_i(t) XOR (x_{i+1}(t) OR x_{i+2}(t)).
    # Cumulative XOR of the higher bits runs down a whole temporal column.
    size = 41*TICK + 33
    terminal = strip(-size-54, size-33) + bits(PAD, 33)
    result = bytearray(size)
    for i in range(size-1, -1, -1):
        value = a | b
        for shift in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512):
            value ^= value >> shift
        if terminal[i] == "1":
            value ^= (1 << TICK) - 1
        a, b = value, a
        result[i] = 48 + (a & 1)
    return result.decode("ascii")


def install(key, n=0):
    z = suffix(key)
    j = position(n)
    west = strip(0, j-33-42*TICK)
    return Row(west + adapter(z) + bits(z, 33), 0, WEST_TAIL)


def replay(key, n=0, v=0, w=0, backend="auto", remote=True):
    if any(k not in (0, 1) for k in (v, w)):
        raise ValueError("expected two flip bits")
    j = position(n)
    row = install(key, n)
    flips = ((TICK, j),)*w + ((TICK, j+2),)*v
    a, b, _ = expected(key, v, w)
    delay, shift = (2, -33) if b else (24, -31) if a else (155, -44)
    marker = bits(EAST, 32) if a or b else bits(WEST, 4)
    probes = [(255, j-TICK+13+255, 21), (TICK, j-33, 45),
              (TICK+delay, j+shift-53, 53+len(marker))]
    engine, (header, port, send) = sample(row, probes, backend, flips=flips)
    # The runner samples before same-tick interventions.
    target = bits(PAD, 33) + bits(0xcf8+4*(a ^ v)+(b ^ w), 12)
    if header != RAW or port != target or send != strip(-53, 53)+marker:
        raise AssertionError((header, port, send))
    tick = 121108+8905*n
    report = None
    if remote:
        _, report = first(row, ALARM, tick, backend, site=-53, flips=flips)
        if report != (None if a or b else tick):
            raise AssertionError((key, n, a, b, report))
    return engine, (a, b), TICK+delay, j+shift, report


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast")
    for key in KEYS:
        for k in range(4 if args.diagnostic else 1):
            print(key or "terminator", "switches", k//2, k%2,
                  replay(key, args.index, k//2, k%2, args.backend))


if __name__ == "__main__":
    main()
