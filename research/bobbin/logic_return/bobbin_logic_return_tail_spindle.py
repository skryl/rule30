"""Three pressure events in one autonomous cut register of the five-rule source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_quotient import Quotient

# The two source layouts end partway through one more copy.
UNIT = {2: '0031140001', 3: '000100311133333313333'}
CUT = {2: 4, 3: 14}
BIAS = {2: (4, 2, 1, 0, 3), 3: (0, 4, 2, 1, 4)}
GAIN = {2: 4, 3: 3}


class Report(NamedTuple):
    bits: int
    commands: int
    cursors: tuple[int, ...]


def source(factor, n):
    if factor not in UNIT or n < 0:
        raise ValueError('expected factor 2 or 3 and nonnegative unit count')
    u = UNIT[factor]
    c = Quotient()
    root = c.pool.pair(c.pool.copies(c.text(u), n), c.text(u[:CUT[factor]]))
    return c.literal(2, root)


def replay(factor, n):
    """No digit of n is examined to choose a sweep or a command."""
    raw, root = source(factor, n)
    size = raw.length[root]
    elapsed = 0
    phases = [size % 5]
    for _ in range(12-factor):
        width = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += width
        phases.append((elapsed+raw.length[root]) % 5)
    return Report(size, elapsed, tuple(phases))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('factor', type=int, choices=tuple(UNIT))
    parser.add_argument('units', type=int)
    args = parser.parse_args()
    print(replay(args.factor, args.units))


if __name__ == '__main__':
    main()
