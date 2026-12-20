"""A 48-tick traveling Rule 30 carrier with a stationary countdown pin.

Bits in ENTRY, STOCK and load() are ordered by increasing ray, i.e. west
from the cut. The 717-ray launch receives Q^(28*m+b) F and a common
infinite stock. The probe occurs every 984 ticks at a single site.
"""
from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD, field
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


_ENTRY = int(
    "1116ffad875a4d571b3b41c3af673c7cef53f795e7de63aea6e2b382de89b97a15650b89cd808f55"
    "a89a8090639e415d89233615f11e6de32ab07fb4fceabc9daa842ea3e28f8bc62ea3e2ea3e28f8a3"
    "e2f18ba8f8bc62ea3e28", 16)
_STOCK = int(
    "ef31d7537159c16f44dcbd0b018b9e487014565c08d282254a76f84190852218a851e82902973ce9"
    "7ba737315a5ec56a926c0f5e170ef305b93ab778ea188b7fd6c3ad26ab8d9da0e1d7b39e3e77a9fb"
    "caf3", 16)
ENTRY = f"{_ENTRY:0717b}"[::-1]
STOCK = f"{_STOCK:0656b}"[::-1]
PULSE = "201221200212221212222021212212122121221202021222"
LEAD = ((PULSE[36:]+PULSE[:36])*10)[:444]
PERIOD = STOCK[164:]+STOCK[:164]


def load(n: int) -> str:
    """Return the first n raw rays of Crystal.load stock."""
    if n < 0:
        raise ValueError("expected nonnegative prefix length")
    return (ENTRY+PERIOD*(n//656+1))[:n]


_WHEEL = 0xb436847c57b906921f8ede4f3a5b2cda2d015d1f1a6e4e38873cf79cb296
WIND = "".join(str(_WHEEL >> (80+j) & 1) for j in range(20))
_RESET = field("110110100110110100000")


def background() -> Row:
    """No departure. Every stationary probe is high."""
    return Row(ENTRY[::-1], -539, PERIOD, WIND)


def board(i: int, bit=True) -> Row:
    """The finite input patch starts at site +178, strictly east of the pin."""
    if i < 0 or bit not in (False, True):
        raise ValueError("expected a natural count and one bit")
    pulses = 4*i+int(bit)
    rays = f"{HEAD[0]:016b}"[::-1]+field("0000")*pulses+_RESET
    n = len(rays)
    x = int(rays[::-1], 2)
    mask = (1 << n)-1
    for _ in range(24*pulses+240):
        x = (x ^ ((x << 1) | (x << 2))) & mask
    phase = n % len(WIND)
    return Row(ENTRY[::-1]+f"{x:0{n}b}", -539, PERIOD, WIND[phase:]+WIND[:phase])


def probe(j: int):
    if j < 0:
        raise ValueError("negative sample index")
    return 539+984*j, 0, 1


def arrival(k: int, j: int):
    """Stage k, candidate group index j, in ordinary time and site coordinates."""
    return 539+54*k+48*j, 48*j-28*k, 1


def observe(row, length, *, backend="auto"):
    if length < 1:
        raise ValueError("expected at least one sample")
    engine, cells = sample(row, [probe(j) for j in range(length)], backend)
    return engine, "".join(cells)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("delay", type=int, help="number of high samples before the first low")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    m = args.delay
    active = board(7*m)
    engine, empty = observe(background(), m+1, backend=args.backend)
    _, fired = observe(active, m+1, backend=args.backend)
    _, hold = observe(board(7*m, False), m+1, backend=args.backend)
    print("engine", engine, "west", len(PERIOD), "east", len(WIND))
    print("tick site no_departure extra_pulse no_extra_pulse")
    for j, (a, b, c) in enumerate(zip(empty, fired, hold, strict=True)):
        print(probe(j)[0], 0, a, b, c)
    if empty != "1"*(m+1) or fired != "1"*m+"0" or hold != empty:
        raise RuntimeError("crystal trace mismatch")


if __name__ == "__main__":
    main()
