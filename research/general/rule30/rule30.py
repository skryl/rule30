"""Reference dynamics on exact finite light cones, and a temporal input compiler."""

from dataclasses import dataclass
from itertools import product


def binary(bits: str) -> str:
    if not isinstance(bits, str) or set(bits) - {"0", "1"}:
        raise ValueError(f"not a binary word: {bits!r}")
    return bits


def words(bound: int):
    """All words of length at most bound, including the empty word."""
    if bound < 0:
        raise ValueError("negative input bound")
    for n in range(bound + 1):
        for bits in product("01", repeat=n):
            yield "".join(bits)


@dataclass(frozen=True)
class Row:
    """Finite patch in increasing site order, both periods indexed outwards."""

    data: str
    start: int = 0
    left: str = "0"
    right: str = "0"

    def __post_init__(self):
        binary(self.data)
        if not binary(self.left) or not binary(self.right):
            raise ValueError("empty period")

    def __getitem__(self, site: int) -> int:
        j = site - self.start
        if j < 0:
            return int(self.left[(-1 - j) % len(self.left)])
        if j < len(self.data):
            return int(self.data[j])
        return int(self.right[(j - len(self.data)) % len(self.right)])

    def cone(self, lo: int, hi: int, ticks: int):
        """Yield [lo, hi] at ticks 0 through ticks. No wrap or clamping."""
        if lo > hi or ticks < 0:
            raise ValueError("invalid window or time")
        x = tuple(self[i] for i in range(lo - ticks, hi + ticks + 1))
        for pad in range(ticks, -1, -1):
            yield x[pad : len(x) - pad]
            if pad:
                x = tuple(a ^ (b | c) for a, b, c in zip(x, x[1:], x[2:]))


def pack(word: str) -> str:
    return "".join(bit + "0" for bit in binary(word)) + "11"


def compile_trace(trace: str) -> Row:
    """Invert a finite vertical trace at site 0 on the all-zero background.

    Construct the left half of the cone backwards from the prescribed column.
    To its right we first evolve the blank half-line driven by that column.
    Reconstruct site i-1 at t from sites i at t+1 and i,i+1 at t.
    O(n²) time, O(n) space. This is an input encoder, not an append operation.
    """
    n = len(binary(trace))
    if n == 0:
        return Row("")
    center = list(map(int, trace))
    right = []
    tail = [0] * n
    for bit in center:
        right.append(tail[0])
        tail = [a ^ (b | c) for a, b, c in zip([bit] + tail, tail, tail[1:])]
    seed = []
    while center:
        seed.append(str(center[0]))
        left = [d ^ (b | c) for d, b, c in zip(center[1:], center, right)]
        right, center = center, left
    return Row("".join(reversed(seed)), 1 - n)


@dataclass(frozen=True)
class Program:
    rules: tuple[str, ...]

    def __post_init__(self):
        if not self.rules:
            raise ValueError("program needs at least one rule")
        for rule in self.rules:
            binary(rule)

    def states(self, word: str, steps: int, phase: int = 0):
        """Sample through the first halt, or through the step bound."""
        binary(word)
        if not 0 <= phase < len(self.rules) or steps < 0:
            raise ValueError("invalid initial phase or step bound")
        for _ in range(steps + 1):
            yield phase, word
            if not word:
                return
            word = word[1:] + (self.rules[phase] if word[0] == "1" else "")
            phase = (phase + 1) % len(self.rules)


def latch_input(word: str) -> Row:
    """Compile 0bb0 per input bit, a delimiter 0, then a constant high column.

    The initial left half is reconstructed using only the prescribed symbols
    and the driven right neighbor, never the result of running a tag program.
    The alternating half-line recedes by at most four sites per reverse tick.
    """
    bits = [int(c) for b in binary(word) for c in "0" + b + b + "0"] + [0]
    tail = [0] * len(bits)
    neighbors = []
    for bit in bits:
        neighbors.append(tail[0])
        tail = [a ^ (b | c) for a, b, c in zip([bit] + tail, tail, tail[1:])]
    # Columns in descending site order. The final slice is 1,0,1,0,... .
    y = [1]
    for bit, right in reversed(list(zip(bits, neighbors))):
        x = [right, bit]
        # Extend the known checkerboard by four before the inverse step.
        for out in y + [0, 1, 0, 1]:
            x.append(out ^ (x[-1] | x[-2]))
        y = x[1:-1]
    return Row("".join(map(str, reversed(y))), 1 - len(y), "01", "0")


def latch_samples(word: str, steps: int):
    """Yield the head ('0'/'1') or halt ('') at 4-tick boundaries.

    Also check the absence of signals between samples. Site 0 is read one
    tick after each clock, while the stop detector is monitored continuously.
    """
    if steps < 0:
        raise ValueError("negative step bound")
    cells = latch_input(word).cone(-3, 1, 4 * steps + 1)
    for t, row in enumerate(cells):
        if row == (0, 1, 1, 0, 0):
            if t % 4:
                raise RuntimeError(f"unexpected stop at {t}")
            yield ""
            return
        if t % 4 == 1:
            yield str(row[3])


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description="Read the all-ones tag family on Rule 30")
    parser.add_argument("word")
    parser.add_argument("--ones", type=int, default=2)
    parser.add_argument("--steps", type=int, default=8)
    args = parser.parse_args()
    if args.ones < 1:
        parser.error("--ones must be positive")
    program = Program(("1" * args.ones,))
    print("tick  observed  reference tape")
    for j, (head, (_, tape)) in enumerate(zip(latch_samples(args.word, args.steps),
                                              program.states(args.word, args.steps), strict=True)):
        print(f"{4*j:4}  {head or 'HALT':8}  {tape or 'empty'}")
        if head != tape[:1]:
            raise RuntimeError("unexpected head")
