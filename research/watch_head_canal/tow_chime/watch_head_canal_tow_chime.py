"""Detect a first Bobbin pop by three highs in one stationary column."""
from argparse import ArgumentParser
from re import compile as pattern

from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import base
from research.watch_head_canal.tow.watch_head_canal_tow import KEYS, TICK, expected, install, position

BEAT = "".join(str(base(-25*t)) for t in range(137))
PULSE = pattern(r"11.{9}1")


def heard(trace):
    hit = PULSE.search(trace)
    return None if hit is None else hit.end()-1


def replay(key, n=0, v=0, w=0, backend="auto"):
    if v not in (0, 1) or w not in (0, 1):
        raise ValueError("two flip bits required")
    j = position(n)
    row = install(key, n)
    flips = ((TICK, j),)*w + ((TICK, j+2),)*v
    limit = 121108+8905*n
    engine, samples = sample(row, ((t, 0, 1) for t in range(limit+1)), backend, flips=flips)
    trace = "".join(samples)
    first = heard(trace)
    diff = next((t for t, b in enumerate(trace) if b != BEAT[t % 137]), None)
    target = limit-26 if expected(key, v, w)[2] else None
    if first != target or diff != target:
        raise AssertionError((key, n, first, diff, target))
    return engine, first, trace[limit-37:limit-25]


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
