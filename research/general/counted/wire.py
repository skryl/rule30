"""Reproduce the three-symbol wire and observe a message on the infinite line."""
from research import REPO_ROOT
import argparse
from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path
import subprocess

from research.general.rule30.rule30 import Row, binary


ROOT = REPO_ROOT
A = "00001000111000"
B = A + "111111"
CODE = {"0": A+A+B, "1": A+B+A, "_": B+A+A}
PATTERN = {"0": "000000100", "1": "001111110", "_": "001110000"}
OFFSET, CLOCK = 26, 48


def encode(word):
    """Symbol zero starts at the origin. The input moves to the right."""
    data = "".join(CODE[c] for c in reversed(binary(word)))
    return Row(data, CLOCK-len(data), CODE["_"][::-1], CODE["_"])


def observe(word):
    """Read the detectors at every tick through the first blank."""
    end = CLOCK*len(word)
    row = encode(word)
    names = {int(p[::-1], 2): c for c, p in PATTERN.items()}
    x = sum(row[OFFSET+j-end] << j for j in range(2*end+9))
    for t in range(end+1):
        value = (x >> (end-t)) & 511
        if value in names:
            yield t, names[value]
        x ^= (x >> 1) | (x >> 2)


def rings(width, ticks, threads=1, backend="auto"):
    args = [str(ROOT / "wire_fast"), str(width), str(ticks), str(threads), backend]
    return json.loads(subprocess.check_output(args, text=True))


def step(row):
    """One tick on a finite cone, in increasing site order."""
    return "".join("1" if (a == "1") ^ ("1" in (b, c)) else "0"
                   for a, b, c in zip(row, row[1:], row[2:]))


def signature(word, ticks):
    """Return a cyclic moving-frame key. None means the ring failed."""
    s = word
    near, drive = [], []
    for _ in range(ticks):
        near.append(s[0])
        drive.append(max(s[:2]))
        s = step(s+(s+s)[:2])
    if s == word:
        return "".join(near), "".join(drive)


def pairs(arrays, ticks):
    """Group by the two traces used in Rule30.Plan.Boundary."""
    groups = defaultdict(list)
    for row in arrays:
        for word in row:
            key = signature(word, ticks)
            if key is None:
                raise RuntimeError(f"invalid ring: {word}")
            groups[key].append(word)
    for values in groups.values():
        for a, b in combinations(values, 2):
            if a+b != b+a:  # exclude two powers of the same word
                yield a, b


def markers(code, period):
    """Search for a common detector interval inside the current block.

    At t = period*k + r, undo the k translations and run r ticks
    from the two adjacent initial blocks. Restrict the search to
    intervals whose full cones fit inside those two blocks.
    """
    length = len(code["0"])
    if length % period:
        raise ValueError("clock must be a multiple of the translation period")
    contexts = []
    for previous, current in product(code, repeat=2):
        x = code[previous]+code[current]
        for r in range(period):
            for k in range(length // period):
                start = length-period*k-r
                contexts.append((current, period*k+r, x[start:]))
            x = step(x)
    for width in range(1, length-period+2):
        for offset in range(length-period-width+2):
            patterns = {v: s[offset:offset+width] for v, s in code.items()}
            if len(set(patterns.values())) != len(code):
                continue
            lookup = {p: v for v, p in patterns.items()}
            if all(lookup.get(x[offset:offset+width]) == (None if t else current)
                   for current, t, x in contexts):
                return offset, patterns
    raise RuntimeError("no unambiguous common detector interval")


def discover(threads=1, backend="auto"):
    width, ticks = 20, 12
    scan = rings(width, ticks, threads, backend)
    candidates = list(pairs(scan["rings"], ticks))
    # Select the simple six-one extension and require 3 symbols per code
    # with a clock divisible by the translation period.
    (a, b), = [(a, b) for a, b in candidates if b == a+"111111" and (2*len(a)+len(b)) % ticks == 0]
    code = {"0": a+a+b, "1": a+b+a, "_": b+a+a}
    offset, patterns = markers(code, ticks)
    return dict(backend=scan["backend"], ticks=ticks, width=width, tested=2**(width+1)-2,
                returns=list(map(len, scan["rings"])), pairs=len(candidates), short=a, long=b,
                clock=len(code["0"]), offset=offset, patterns=patterns)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    task = parser.add_mutually_exclusive_group(required=True)
    task.add_argument("word", nargs="?", help="binary message to transmit")
    task.add_argument("--search", action="store_true", help="rediscover the channel")
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--backend", choices=["auto", "scalar", "avx2", "avx512"], default="auto")
    args = parser.parse_args()
    if args.search:
        print(json.dumps(discover(args.threads, args.backend), separators=(",", ":")))
    else:
        for tick, value in observe(args.word):
            print(f"{tick:6}  {value if value != '_' else 'blank'}")
