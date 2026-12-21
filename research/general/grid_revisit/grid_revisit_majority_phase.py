"""A dyadic Rule 30 phase and two independently loaded raw cells.

The pair-specific receiver is compiled once using the two alternatives.
During each replay all cells evolve under ordinary Rule 30.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit.grid_revisit_majority_rotor import tiles
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import TRACES, unscan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def _next(low, high, initial, size):
    """A moving ray over size ticks, using prefix parity in parallel."""
    mask = (1 << size) - 1
    toggles = low | high
    d = 1
    while d < size:
        toggles ^= (toggles << d) & mask
        d *= 2
    return ((toggles << 1) & mask) ^ (mask if initial else 0)


@lru_cache(maxsize=8)
def layout(k):
    """Return the raw pin indices and spike histories. Pin zero is oldest."""
    if k < 1:
        raise ValueError("empty phase word")
    size = 1 << k
    rays = [(1 << size) - 1]
    pins = []
    low = 0
    while len(pins) < k:
        low, new = rays[-1], _next(low, rays[-1], 0, size)
        if (new >> (1 << len(pins))) & 1:
            pins.append(len(rays))
        rays.append(new)
        if len(rays) > (1 << k)+1:
            raise RuntimeError("missed the leading front")
    return tuple(pins), tuple(rays)


def encode(word):
    """Oldest bit first. New bit choices leave all lower rays unchanged."""
    pins, columns = layout(len(binary(word)))
    delay = 0
    for j, (bit, pin) in enumerate(zip(word, pins)):
        if (columns[pin] >> delay) & 1 != int(bit):
            delay += 1 << j
    raw = "".join(str((col >> delay) & 1) for col in columns)
    return delay, raw


def load(word, extra, stock=""):
    if len(binary(extra)) != 2 or len(binary(word)) < 2:
        raise ValueError("need at least two phase bits and exactly two fresh bits")
    _, raw = encode(word)
    data = stock[::-1] + extra[::-1] + raw[::-1]
    return Row(data, 1-len(data))


def profile(row, width, size):
    """The trits emitted by the width-bit core, in chronological order."""
    low = high = 0
    for i in range(width):
        low, high = high, _next(low, high, row[-i], size)
    return "".join(str(int(a)+int(b)) for a, b in
                   zip(f"{high:0{size}b}"[::-1], f"{low | high:0{size}b}"[::-1]))


@dataclass(frozen=True)
class Receiver:
    width: int
    stock: str
    ticks: int
    bits: tuple[int, int]

    def read(self, row, backend="auto"):
        m = self.width + len(self.stock)
        engine, pairs = sample(row, ((t, t-m+1, 2) for t in range(self.ticks, self.ticks+12)), backend)
        trits = "".join(str(min(int(p, 2), 2)) for p in pairs)
        for i, tag in enumerate(TRACES):
            if trits.startswith(tag):
                return engine, i
        raise RuntimeError("no register marker")


def compile_pair(first, second):
    """For two equal-size states, return one common register receiver."""
    if len(first) != len(second) or first == second:
        raise ValueError("need different states of the same length")
    cores = [load(state[:-2], state[-2:]) for state in (first, second)]
    width = len(cores[0].data)
    size = (1 << (len(first)-1)) + 1
    a, b = (profile(row, width, size) for row in cores)
    j = next(i for i in range(size) if a[i] != b[i])
    # At a tie on the near bit both are low. Use the far bit directly.
    trim = int("2" not in (a[j], b[j]))
    raw = f"{0x36:08b}"[::-1] + unscan("0", tiles("11010000"))
    stock = unscan(a[:j], raw[trim:])
    return Receiver(width, stock, j+85, (int(a[j] < b[j]), int(a[j] > b[j])))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("first")
    parser.add_argument("second")
    args = parser.parse_args()
    receiver = compile_pair(args.first, args.second)
    print(f"Core {receiver.width} cells, receiver {len(receiver.stock)} cells, output tick {receiver.ticks}")
    for state, expected in zip((args.first, args.second), receiver.bits):
        seed = load(state[:-2], state[-2:], receiver.stock)
        engine, result = receiver.read(seed)
        if result != expected:
            raise RuntimeError("unexpected register output")
        print(f"{engine} {state} -> M{result}")
