"""Select an arbitrary number of Climb requests on a common strip."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import count, islice

from research.canal.climb.canal_climb import cycle, medium
from research.watch_head_canal.parity.watch_head_canal_parity import fit_trace
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import PACKET, WALL


def pin(n):
    return 139*n + 135


def strips():
    """One more cycle costs sixteen inverse rows. Keep the western field."""
    word = next(cycle())[0][2]
    west = medium(123, 16) >> 16
    yield word
    for n in count(1):
        word = fit_trace([0]*16, west | word << 107, 107*n + 93)
        yield word


@lru_cache(maxsize=64)
def stock(n):
    return next(islice(strips(), n, None))


def plan(size, earliest=1):
    """Search in order of idle cycle count, independent of request bits."""
    if size < 0 or earliest < 0:
        raise ValueError("size and earliest cycle must be nonnegative")
    rows = []
    for m, idle in enumerate(strips()):
        rows.append(idle)
        if m < earliest+size:
            continue
        mask = 0
        choices = []
        for i in range(earliest, m):
            if not (idle ^ rows[i]) & mask:
                choices.append(i)
                mask = (1 << pin(i))-1
                if len(choices) == size:
                    break
        if len(choices) == size:
            return m, tuple(choices)


def blocks(m, choices):
    """Validate a plan and return the independent masks and two codes."""
    idle = stock(m)
    previous = 0
    for i in choices:
        if not 0 <= i < m or pin(i) <= previous:
            raise ValueError("cycle counts must increase and precede the idle endpoint")
        if (stock(i) ^ idle) % (1 << previous):
            raise ValueError("previous intervals differ from the idle row")
        width = pin(i) - previous
        mask = (1 << width)-1
        active = stock(i) | 1 << (pin(i)-1)
        low, high = idle >> previous & mask, active >> previous & mask
        assert low != high
        yield previous, width, low, high
        previous = pin(i)

def install(m, choices, flags):
    """Write every address locally, including all those after a one."""
    if len(binary(flags)) != len(choices):
        raise ValueError("one request bit per address")
    word = stock(m)
    for digit, (start, size, low, high) in zip(flags, blocks(m, choices), strict=True):
        mask = ((1 << size)-1) << start
        word = (word & ~mask) | ((low if digit == "0" else high) << start)
    return Row(f"{word:0{pin(m)}b}"[::-1], 1, WALL)


def replay(m, choices, flags, backend="auto"):
    row = install(m, choices, flags)
    index = next((k for k, bit in zip(choices, flags) if bit == "1"), None)
    stop = index if index is not None else m
    windows = [(16*i, 123*i+94, 42) for i in range(stop+1)]
    if index is not None:
        windows.extend((16*stop+349+129*j, 123*stop-41*j+1, 16)
                       for j in range(3*stop+1))
    name, cells = sample(row, windows, backend)
    trials = [i for i, x in enumerate(cells[:stop+1]) if x == "0"*41+"1"]
    assert trials == ([] if index is None else [index])
    assert all(int(x[::-1], 2) == PACKET for x in cells[stop+1:])
    end = first(row, "000", 403*stop+350, backend, vertical=True)[1]
    assert end == (None if index is None else 403*index+350)
    return name, index, end


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="010", type=binary)
    parser.add_argument("--earliest", type=int, default=1)
    args = parser.parse_args()
    m, choices = plan(len(args.bits), args.earliest)
    print("Request cycles", *choices, "idle endpoint", m)
    print("Runner, active cycle, first 000", replay(m, choices, args.bits))
