"""Replay two autonomous stacks and the three-way comparison on Bobbin."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return import SLOTS

WEST = {'0': '220222', '2': '222202'}
EAST = {'2': '332333', '3': '333323', '4': '333233'}


def frame(bits):
    if set(bits)-{'0', '1'}:
        raise ValueError('operands must be binary words')
    return ''.join('1'+d for d in bits)+'0'


def encode(raw, bits, west):
    """The depth-n block is the literal n-fold substitution of one high."""
    code = WEST if west else EAST
    row = {d: raw.literal(SLOTS[int(d)]) for d in code}
    parts = []
    for bit in frame(bits):
        if bit == '1':
            parts.extend([row['2']]*(2 if west else 3))
        row = {d: raw.chain(row[k] for k in word) for d, word in code.items()}
    parts.append(row['2'])
    if west:
        parts.reverse()
    else:
        parts.append(raw.literal('00'))
    return raw.chain(parts)


def install(a, b):
    raw = Binary()
    return raw, raw.join(encode(raw, a, True), encode(raw, b, False))


def highs(raw, node):
    count = [0, 0, 1]
    for a, b in raw.nodes[3:]:
        count.append(count[a]+count[b])
    return count[node]


class Report(NamedTuple):
    order: str
    decision_sweeps: int
    commands: int
    initial_bits: int
    remaining_highs: int
    peak_nodes: int


def replay(a, b):
    """Determine the branch from the evolving binary queue alone."""
    raw, node = install(a, b)
    initial = raw.length[node]
    peak = len(raw.nodes)
    elapsed = 0
    # Two framing symbols per bit, then a terminator and one final pair of highs.
    for cycle in range(2*max(len(a), len(b))+2):
        for _ in range(2):
            size = raw.length[node]
            raw, node = raw.sweep(node, elapsed % 5)
            peak = max(peak, len(raw.nodes))
            elapsed += size
        cursor = (elapsed+raw.length[node]) % 5
        count = highs(raw, node)
        if not count:
            # Even a tape of lows needs to be consumed in the actual binary run.
            size = raw.length[node]
            raw, node = raw.sweep(node, elapsed % 5)
            elapsed += size
            if raw.length[node]:
                raise AssertionError('unexpected output from a high-free tape')
            order = 'equal'
        elif cursor == 2:
            continue
        elif cursor in (0, 4):
            order = 'smaller' if cursor == 0 else 'greater'
        else:
            raise AssertionError('unexpected outgoing cursor')
        return Report(order, 2*(cycle+1), elapsed, initial, count, peak)
    raise AssertionError('the framed words did not reach a decision')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('left')
    parser.add_argument('right')
    args = parser.parse_args()
    print(replay(args.left, args.right))


if __name__ == '__main__':
    main()
