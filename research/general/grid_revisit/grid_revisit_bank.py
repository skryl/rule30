"""An unsaturated pulse counter and its finite register on period-34 commands."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow import hidden_tile_follow_phase as phase


@dataclass(frozen=True)
class Result:
    backend: str
    arrival: int
    count: int
    nwords: int
    taps: tuple[int, ...]
    terminal: str


def reference(width, dates):
    """The prescribed boundary is only used to preload or independently check the run."""
    mask = (1 << width)-1
    x = previous = 0
    for t in dates:
        if t < previous:
            raise ValueError("reference dates must be ordered")
        for k in range(previous, t):
            x = phase.tick(x | phase.pair(18+k) << width) & mask
        previous = t
        yield f"{x:0{width}b}"[::-1]


def install(a, b, count=0):
    if count < 0:
        raise ValueError("negative count")
    board = phase.install(a, b)
    n = len(a)
    width = 68*(count+130*n+1)
    initial, = reference(width, [34*count + 78*n])
    return Row(initial + board.data, -width)


def taps(bits):
    width = 68*(1 << (bits-1))
    times = [34 << k for k in range(bits)]
    return tuple(word.rindex("1")-width for word in reference(width, times))


def replay(a, b, count=0, *, bits=None, backend="auto"):
    row = install(a, b, count)
    n = len(a)
    if bits is None:
        bits = n.bit_length()
    if n == 0 or bits < 1 or not (n < 2**bits <= 126*n):
        raise ValueError("need a nonempty program and N < 2**bits <= 126N")
    rays = taps(bits)
    # The observer predicts the event. The launcher above never evaluates the dot product.
    overlaps = sum(x == y == "1" for x, y in zip(a, b, strict=True))
    t = 4342*n-34*overlaps
    value = count+130*n-overlaps
    width = -row.start
    probes = [(24*n+34*k, 24*n+34*k+rays[-1], -rays[-1]) for k in range(2**bits)]
    probes.append((t, t-width, width+20))
    engine, values = sample(row, probes, backend)
    block, pulse = values[-1][:width], values[-1][width:]
    expected, = reference(width, [34*value])
    if block != expected or int(pulse[::-1], 2) != phase.CODE["low"][1]:
        raise AssertionError("counter and pulse did not arrive together")
    def word(data):
        return "".join(data[j] for j in rays)
    seen = {word(w) for w in values[:-1]}
    if len(seen) != 2**bits:
        raise AssertionError("missing digit pattern")
    return Result(engine, t, value, len(seen), rays, word(block))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a")
    parser.add_argument("b")
    parser.add_argument("--count", type=int, default=0)
    parser.add_argument("--bits", type=int)
    args = parser.parse_args()
    result = replay(args.a, args.b, args.count, bits=args.bits)
    print(f"{result.backend}, arrival at tick {result.arrival}, count {result.count}")
    print(f"{result.nwords} words at rays {result.taps}, terminal {result.terminal}")
