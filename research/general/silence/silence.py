"""Test all alarms on a five-cell header against silent pilot inputs."""
from research import REPO_ROOT
import argparse
from itertools import product
import json
from pathlib import Path
import subprocess

from research.general.rule30.rule30 import Row


ROOT = REPO_ROOT
ZEROS = ["0"*n for n in range(1, 7)]
HORIZON = 384


def bits(value, width):
    return format(value & ((1 << width) - 1), f"0{width}b")[::-1]


def encode(width, left, right, index, one, word):
    """Decode the low-bit-first candidate numbering in native/silence.cpp."""
    z, o = bits(index, width), bits(one, width)
    suffix = index >> width
    trailer, header = bits(suffix, 6), bits(suffix >> 6, 5)
    l, r = bits(suffix >> 11, left), bits(suffix >> (11+left), right)
    data = "".join(z if c == "0" else o for c in word)
    return Row(header+data+trailer, left=l, right=r)


def patterns(row, horizon):
    """All observed patterns. Pack spatial sites in one Python integer.

    The low bit starts at site -horizon. At time t the t outermost
    cells on each side can be discarded, so the five observations have
    exact cones even when the rest of the integer contains padding.
    """
    x = sum(row[i-horizon] << i for i in range(5+2*horizon))
    for t in range(horizon+1):
        yield (x >> horizon) & 31
        x = (x << 1) ^ (x | (x >> 1))


def check(width, left, right, threads=1, backend="auto"):
    args = [width, left, right, threads, backend]
    data = json.loads(subprocess.check_output([str(ROOT/"silence"), *map(str, args)], text=True))
    if data["horizon"] != HORIZON:
        raise RuntimeError("native and scalar horizons disagree")
    # Every remaining pair is small enough to replay separately, starting
    # with the seven inputs tested by SIMD. The eighth may need both blocks.
    remaining = []
    for index, one, missing in data["residuals"]:
        def trace(word):
            return patterns(encode(width, left, right, index, one, word), HORIZON)

        absent = (1 << 32)-1
        for word in ZEROS + ["1"]:
            for p in trace(word):
                absent &= ~(1 << p)
        if absent != missing or not absent:
            raise RuntimeError(f"invalid residual {index} {one} {missing}, expected {absent}")
        for p in trace("010"):
            absent &= ~(1 << p)
        if absent:
            remaining.append([index, one, absent])
    return dict(width=width, left=left, right=right, **data, remaining=remaining)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--width", type=int, choices=range(1, 7))
    parser.add_argument("--backend", choices=["auto", "scalar", "avx2", "avx512"], default="auto")
    args = parser.parse_args()
    for b, l, r in product([args.width] if args.width else range(1, 7), [3, 4], [3, 4]):
        row = check(b, l, r, threads=args.threads, backend=args.backend)
        print(json.dumps(row, separators=(",", ":")), flush=True)
