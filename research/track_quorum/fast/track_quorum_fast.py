"""One moving data ray per trial for the ordinary Queue.

The serial path is external and depends only on the program and time.
The strobe horizon is polynomial in the numeric label, exponential in
the number of cyclic tag steps. Calibration is a finite search.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import encode
from research.general.rule30.rule30 import Program, binary
from research.track_pair_read.overview.track_pair_read import plan as trial_plan
from research.track_pair_read.overview.track_pair_read_serial import Monitor, mark, panel, proposal


def deadline(steps):
    if steps < 0:
        raise ValueError("negative step count")
    return 48 << (4*(steps+1))


def label(strobe):
    if strobe < 0:
        raise ValueError("negative strobe")
    n = max(0, (strobe//24).bit_length()-1)//4
    payload = (strobe//24) >> (3*n)
    return "".join(str((payload >> i) & 1) for i in range(n))


def advance(x, mask, ticks):
    """One-sided causal update. Bit j is j sites west of the right edge."""
    for _ in range(ticks):
        x = (x ^ ((x << 1) | (x << 2))) & mask
    return x


@dataclass(frozen=True)
class Tape:
    ray: int
    trace: bytes
    dates: tuple[int, ...]


def sieve(trace, target):
    """All selected readings are zero precisely at the requested phase."""
    size = len(trace)
    half = size//2
    if size < 2 or size & (size-1) or not 0 <= target < size:
        raise ValueError("expected a power-of-two trace and a phase within it")
    if not all(trace[i] ^ trace[i+half] == 1 for i in range(half)):
        raise ValueError("the second half must complement the first")
    remaining = list(range(size))
    dates = []
    while len(remaining) > 1:
        r, s = remaining[:2]
        d = next(i for i in range(half) if trace[(r+i) % size] != trace[(s+i) % size])
        zeros = [i for i in remaining if not trace[(i+d) % size]]
        if 2*len(zeros) <= len(remaining):
            remaining = zeros
        else:
            remaining = [i for i in remaining if trace[(i+d) % size]]
            d += half
        dates.append(d)
    return tuple((d+remaining[0]-target) % size for d in dates)


@lru_cache(maxsize=64)
def calibrate(program, j):
    """Exact tap from the first changed ray, then a full strobe cycle."""
    if j < 0:
        raise ValueError("negative level")
    q = panel(program)
    k = j+2
    horizon = q.P << k
    width = len(q.header)+64
    while True:
        mask = (1 << width)-1
        origin = advance(int(q.header, 2), mask, 1)
        delta = origin ^ advance(origin, mask, horizon)
        if delta:
            break
        width *= 2
    depth = (delta & -delta).bit_length()-1
    ray = len(q.header)-1-depth
    x = origin
    trace = bytearray()
    for _ in range(1 << (k+1)):
        trace.append((x >> depth) & 1)
        x = advance(x, mask, q.P)
    trace = bytes(trace)
    return Tape(ray, trace, sieve(trace, 1 << j))


@dataclass(frozen=True)
class Block:
    first: int
    last: int
    ray: int
    dates: tuple[int, ...]


@lru_cache(maxsize=256)
def block(program, z):
    """Compile a clock label without consulting the input row."""
    h = proposal(z)
    trial = trial_plan(program, h)
    if trial is None:
        return None
    tick, j = trial
    tape = calibrate(program, j)
    first = (24*mark(z)) << (3*len(z))
    size = 1 << (j+3)
    dates = []
    for d in tape.dates:
        r = (tick//panel(program).P+d) % size
        while r % 3 != 1:
            r += size
        dates.append(first+r)
    return Block(first, first+3*size-1, tape.ray, tuple(dates))


def ray(program, strobe):
    """Add this offset to P*strobe to get the one observed site."""
    entry = block(program, label(strobe))
    if entry is not None:
        if strobe == entry.first or strobe == entry.last:
            return -2
        if strobe in entry.dates:
            return entry.ray
    return len(panel(program).header)


def replay(program, row, stop):
    """Replay every tick from a literal encoded patch. No phase reduction.

    The moving strip can discard all cells west of the least requested
    ray, because a moving site uses only itself and two cells to its east.
    """
    if stop <= 0:
        raise ValueError("the replay needs a positive number of strobes")
    q = panel(program)
    right = len(q.header)-1
    if row.left != "0" or row.right != "0" or row.start+len(row.data)-1 > right:
        raise ValueError("expected a blank exterior and a bounded eastern edge")
    path = [ray(program, t) for t in range(stop)]
    left = min(min(path), right)
    width = right-left+1
    mask = (1 << width)-1
    x = int("".join(str(row[i]) for i in range(left, right+1)), 2)
    monitor = Monitor()
    for t, offset in enumerate(path):
        if t:
            x = advance(x, mask, q.P)
        high = offset <= right and bool((x >> (right-offset)) & 1)
        yield high, monitor.read(t, high)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rules", default="")
    p.add_argument("--word", default="1")
    p.add_argument("--steps", type=int, default=1)
    a = p.parse_args()
    prog = Program(tuple(a.rules.split(",")))
    row = encode(prog, binary(a.word), "python")
    stop = deadline(a.steps)
    answer = next((t for t, (_, fire) in enumerate(replay(prog, row, stop)) if fire), None)
    if answer is None:
        print(f"No report before strobe {stop}. The queue needs more than {a.steps} steps.")
    else:
        print(f"First report at strobe {answer}, physical tick {answer*panel(prog).P}.")
        print(f"Deletion word {proposal(label(answer))!r}.")


if __name__ == "__main__":
    main()
