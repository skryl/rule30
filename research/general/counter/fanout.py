"""Find moving clocks and decode the same finite seed from either edge."""
from research import REPO_ROOT
import argparse
from functools import lru_cache
import json
from pathlib import Path
import subprocess

from research.general.rule30.rule30 import binary, Row


ROOT = REPO_ROOT


def search(bits, sites, backend="auto"):
    args = [str(ROOT / "clock_fast"), str(bits), str(sites), backend]
    return json.loads(subprocess.check_output(args, text=True))


def advance(x, mask):
    """Move left one site and evolve. Bit j stores coordinate j."""
    return ((x << 2) ^ ((x << 1) | x)) & mask


def bitstring(x, width):
    return format(x, f"0{width}b")[::-1]


def read(x, taps):
    return "".join(str((x >> j) & 1) for j in taps)


class Code:
    """Compile one full counter cycle, using the clocks' actual settling times."""

    def __init__(self, clocks):
        if any(c["site"] is None for c in clocks):
            raise ValueError("site limit reached before all requested taps were found")
        self.taps = tuple(c["site"] for c in clocks)
        self.width = 1 + max(self.taps, default=0)
        self.mask = (1 << self.width)-1
        self.period = 1 << len(self.taps)
        start = max((c["tick"] for c in clocks), default=0)
        x = 1
        for _ in range(start):
            x = advance(x, self.mask)
        initial = x
        self.order, self.phase, self.seeds = [], {}, {}
        for i in range(self.period):
            word = read(x, self.taps)
            self.order.append(word)
            self.phase[word] = i
            self.seeds[word] = x
            x = advance(x, self.mask)
        if x != initial or len(self.seeds) != self.period:
            raise ValueError("incomplete cycle or ambiguous readout")

    def encode(self, word):
        if len(binary(word)) != len(self.taps):
            raise ValueError("wrong message length")
        return Row(bitstring(self.seeds[word], self.width))

    def observe(self, word, ticks):
        """Compute each window directly from the seed. The middle is never needed."""
        if ticks < 0:
            raise ValueError("negative time")
        left = right = self.seeds[binary(word)]
        for _ in range(ticks):
            left = advance(left, self.mask)
            right ^= (right >> 1) | (right >> 2)
        return read(left, self.taps), bitstring(right, self.width)

    def decode_left(self, values, ticks):
        return self.order[(self.phase[values]-ticks) % self.period]

    def decode_right(self, block, ticks):
        if len(binary(block)) != self.width or ticks < 0:
            raise ValueError("invalid block size or time")
        data = bytearray(map(int, block+"00"))
        for _ in range(ticks):
            for j in reversed(range(self.width)):
                data[j] ^= data[j+1] | data[j+2]
        return "".join(str(data[j]) for j in self.taps)


@lru_cache(maxsize=6)
def code(n, sites=500000, backend="auto"):
    return Code(search(n, sites, backend)["clocks"] if n else [])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    task = parser.add_mutually_exclusive_group(required=True)
    task.add_argument("word", nargs="?", help="binary message")
    task.add_argument("--search", type=int, metavar="BITS", help="search for this many clocks")
    parser.add_argument("--sites", type=int, default=500000)
    parser.add_argument("--ticks", type=int, default=17)
    parser.add_argument("--backend", choices=["auto", "scalar", "avx2", "avx512"], default="auto")
    args = parser.parse_args()
    try:
        if args.search is not None:
            print(json.dumps(search(args.search, args.sites, args.backend), separators=(",", ":")))
        else:
            c = code(len(binary(args.word)), args.sites, args.backend)
            left, right = c.observe(args.word, args.ticks)
            print(f"Width {c.width}, taps {c.taps}, tick {args.ticks}")
            print(f"Left tap values {left}, decoded {c.decode_left(left, args.ticks)}")
            print(f"Right block length {len(right)}, decoded {c.decode_right(right, args.ticks)}")
    except (ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
