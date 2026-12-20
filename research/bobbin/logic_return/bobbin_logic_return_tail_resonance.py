"""Replay a self-timed register write in the ordinary five-appendant binary source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary


class Sample(NamedTuple):
    sweep: int
    consumed: int
    length: int
    cursor: int
    front: int | None


def repeat(raw, slot, count):
    result = 0
    while count:
        if count % 2:
            result = raw.join(result, slot)
        slot = raw.join(slot, slot)
        count //= 2
    return result


def install(x, n):
    if min(x, n) < 0:
        raise ValueError('nonnegative register values required')
    raw = Binary()
    a = repeat(raw, raw.literal('01000'), x)
    b = repeat(raw, raw.literal('0001000100'), n)
    return raw, raw.chain((a, raw.literal('00100'), b, raw.literal('0000')))


def trace(x, n, sweeps):
    """Sample a single continuously evolving queue at its sweep boundaries."""
    if sweeps < 0:
        raise ValueError('negative sweep count')
    raw, root = install(x, n)
    consumed = 0
    for i in range(sweeps+1):
        node = root
        while node > 2:
            node = raw.nodes[node][0]
        length = raw.length[root]
        yield Sample(i, consumed, length, (consumed+length) % 5, node-1 if node else None)
        if i < sweeps:
            raw, root = raw.sweep(root, consumed % 5)
            consumed += length


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('x', type=int)
    parser.add_argument('n', type=int)
    parser.add_argument('--sweeps', type=int, default=8)
    args = parser.parse_args()
    for sample in trace(args.x, args.n, args.sweeps):
        print(sample)


if __name__ == '__main__':
    main()
