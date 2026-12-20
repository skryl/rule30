"""Follow one five-rule source program through two controller returns."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.bobbin.logic_return.bobbin_logic_return_fold import sweep
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import generations

CONTROL = '3330330333'
UNIT = '33303333'


class Visit(NamedTuple):
    generation: int
    commands: int
    width: int
    cursor: int
    highs: str


def source(n):
    if n < 0:
        raise ValueError('negative count')
    return ''.join(SLOTS[int(d)] for d in CONTROL+UNIT*n)


def trace(n, steps=21):
    if steps < 0:
        raise ValueError('negative sweep limit')
    for i, (elapsed, word, state) in enumerate(generations(source(n), steps)):
        yield Visit(i, elapsed, len(word), state.write, ''.join(map(str, state.ones)))


def descendants(units):
    """Retain the ordered split of the two families for six sweeps."""
    p, head = 4, '30'
    for _ in range(6):
        q, head = sweep(p, head)
        p, units = sweep(q, units)
    return p, head, units


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?', default=8)
    parser.add_argument('--sweeps', type=int, default=21)
    args = parser.parse_args()
    for visit in trace(args.n, args.sweeps):
        print(visit)


if __name__ == '__main__':
    main()
