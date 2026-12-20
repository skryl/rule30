"""Exact binary replay of the growing register and its two independent timers."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan

# Entry m accepts precisely the age residues selected by the five low bits of m.
MARKERS = (
    '0202',  # 0
    '00',  # 1
    '2',  # 2
    '02',  # 3
    '22',  # 4
    '0',  # 5
    '0020',  # 6
    '202000',  # 7
    '00020',  # 8
    '0000',  # 9
    '2000',  # 10
    '2200',  # 11
    '0000022',  # 12
    '022',  # 13
    '2202002',  # 14
    '00200222',  # 15
    '002',  # 16
    '0002020',  # 17
    '20202',  # 18
    '2002',  # 19
    '002200',  # 20
    '00200',  # 21
    '222',  # 22
    '000020',  # 23
    '2000022',  # 24
    '02020',  # 25
    '202202',  # 26
    '220',  # 27
    '002000',  # 28
    '000',  # 29
    '20220002200',  # 30
    '22220200200',  # 31
)


def timer(raw, age, enabled):
    if age < 1:
        raise ValueError('the age must be positive')
    if not enabled:
        return 0
    row = {d: raw.literal(SLOTS[int(d)]) for d in '03'}
    for _ in range(3*age-1):
        row = {d: raw.chain([row['3']]*r+[row['0']]+[row['3']]*(5-r))
               for d, r in (('0', 1), ('3', 4))}
    return row['3']


def install(word, age, a, b):
    if not word or set(word)-{'0', '2'}:
        raise ValueError('markers must be a nonempty word over 0 and 2')
    raw = Binary()
    data = raw.chain(raw.literal(SLOTS[int(d)]) for d in word)
    return raw, raw.chain([data, timer(raw, age, a), timer(raw, age, b), raw.literal('0000')])


def program(bits):
    """An arbitrary binary source state launched at a multiple of five."""
    q, word = scan(0, bits)
    blocks = []
    for d in word:
        r = (d+3) % 5
        blocks.append('0'*r+'2'+'0'*(5-r))
    return ''.join(blocks)+'0'*(5+(q+4) % 5)


class Report(NamedTuple):
    initial_bits: int
    commands: int
    released: State
    readback: State
    outcome: str


def replay(word, age, a=True, b=True, limit=36):
    """The two timers and all marker digits are present before the first command."""
    raw, node = install(word, age, a, b)
    initial = raw.length[node]
    elapsed = 0

    def advance():
        nonlocal raw, node, elapsed
        size = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size

    for _ in range(3*age):
        advance()
    released = scan(elapsed, raw.bits(node))
    advance()
    advance()
    readback = scan(elapsed, raw.bits(node))
    for k in range(limit+1):
        q, digits = scan(elapsed, raw.bits(node))
        if not raw.length[node]:
            outcome = 'exhausted'
        elif digits and ((q == 0 and max(digits) <= 2) or
                         (q == 4 and 3 not in digits) or
                         (q == 1 and set(digits) == {2})):
            outcome = 'live'
        elif k == limit:
            outcome = 'unknown'
        else:
            advance()
            continue
        return Report(initial, elapsed, released, readback, outcome)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mask', type=int, choices=range(32))
    parser.add_argument('age', type=int)
    parser.add_argument('a', nargs='?', default=1, type=int, choices=(0, 1))
    parser.add_argument('b', nargs='?', default=1, type=int, choices=(0, 1))
    args = parser.parse_args()
    word = MARKERS[args.mask]
    print('Markers', word)
    print(replay(word, args.age, args.a, args.b))


if __name__ == '__main__':
    main()
