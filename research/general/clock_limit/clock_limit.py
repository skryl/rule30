"""A uniform two-block input for the 17-cell threshold detector."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from research.general.clock_selector.clock_selector import (
    BLOCK, COMMAND, PAD, field, pair, rewind, step,
)

WIDTH = 147312
PATTERN = 0x722EABC6 & ((1 << 17)-1)


def pack(word, blocks):
    phase = 17
    for b in blocks:
        n, delta, _ = BLOCK[b]
        word = (word << n) | field(b, phase)
        phase = (phase + delta) % 34
    return word, phase


@lru_cache(maxsize=2)
def letter(bit):
    data, phase = pack(0, COMMAND[bit]*36 + "N"*6)
    assert phase == 17 and data >> (WIDTH-789) & 1 == int(bit)
    return data


@dataclass(frozen=True)
class Row:
    data: int
    through: int
    pin: int
    edge: int


def encode(word, k, after=0):
    """Only the loop over the input blocks below accesses payload letters."""
    if not isinstance(k, int) or k < 0 or after < 0:
        raise ValueError("expected a nonnegative threshold and extension")
    n = len(word)
    nominal = 1697 + 112608*n + 1224*k
    copies = (nominal+17)//306+1
    deadline = nominal + 1095*copies
    edge = WIDTH*n + 1293 + 1401*copies - deadline
    port = 17+3468*n+22+27*copies
    east = PAD | (1 << 957)
    for bit in word:
        east = (east << WIDTH) | letter(bit)
    x, phase = pack(east, "E" + "M"*copies)
    assert phase == port % 34
    # From tick zero through delivery, the detector cannot yet see any
    # western bits. Later observations require one extra bit per tick.
    if after:
        alternating = sum(1 << i for i in range(after % 2, after, 2))
        drive = tuple(pair(port+t) for t in range(34))
        x = x << after | rewind(alternating, after, drive, deadline)
    return Row(x, deadline+after, edge+957, edge)


def intervention(row, length, value):
    """Reset the running count using the high at the end of a prefix.

    Requires a nonempty prefix and a strictly smaller count than the
    actual one. The encoder and the unassisted observer do not use this.
    """
    tick = 725+112608*length+1224*value-130
    site = row.edge-length*WIDTH+178+tick
    if length <= 0 or value < 0 or tick >= row.through:
        raise ValueError("invalid diagnostic")
    return tick, site


def trace(row, reset=None):
    x = row.data
    for t in range(row.through+1):
        if reset is not None and t == reset[0]:
            bit = row.through-t+reset[1]
            assert (x >> bit) & 1
            x ^= 1 << bit
        if x >> (row.through-t) & 0x1ffff == PATTERN:
            yield t
        x = step(x)


def build(directory):
    exe = Path(directory) / "trace"
    subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "-o",
                    str(exe), str(Path(__file__).with_name("trace.cpp"))], check=True)
    return exe


def fast(exe, row, reset=None):
    data = row.data.to_bytes((row.data.bit_length()+63)//64*8, "little")
    words = [int.from_bytes(data[i:i+8], "little") for i in range(0, len(data), 8)]
    request = f"{row.through} {len(words)}\n" + " ".join(map(str, words))
    t, site = reset if reset else (row.through + 1, 1)
    request += f"\n{t} {row.through - t + site}\n"
    out = subprocess.run([str(exe)], check=True, capture_output=True, text=True, input=request)
    return tuple(map(int, out.stdout.split()))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("threshold", type=int)
    parser.add_argument("words", nargs="+")
    parser.add_argument("--after", type=int, default=0)
    parser.add_argument("--python", action="store_true")
    parser.add_argument("--reset", nargs=2, type=int, metavar=("PREFIX", "COUNT"))
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        engine = None if args.python else build(tmp)
        for payload in args.words:
            row = encode(payload, args.threshold, args.after)
            reset = intervention(row, *args.reset) if args.reset else None
            hits = tuple(trace(row, reset)) if args.python else fast(engine, row, reset)
            print("word", payload, "pin", row.pin, "through", row.through, "edit", reset, "hits", hits, flush=True)
