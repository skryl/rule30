"""Run two independent expiry words and a growing register on the raw source."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan

LEFT = '3333'
RIGHT = '2222323322122232'

# Entries are selected by the marker field alone, independent of both ages.
MARKERS = (
    '00',  # 0
    '0',  # 1
    '02002',  # 2
    '002200',  # 3
    '22000',  # 4
    '22220',  # 5
    '02000',  # 6
    '20020000',  # 7
    '20200',  # 8
    '2',  # 9
    '2222220200',  # 10
    '00002',  # 11
    '22200',  # 12
    '22202',  # 13
    '22020',  # 14
    '2222220200022',  # 15
    '0220',  # 16
    '22022000',  # 17
    '02220',  # 18
    '2200202000',  # 19
    '0200',  # 20
    '220',  # 21
    '0000222000',  # 22
    '22000002220000',  # 23
    '02200',  # 24
    '202000',  # 25
    '2000',  # 26
    '2220',  # 27
    '00000022000',  # 28
    '0000',  # 29
    '20220002000200',  # 30
    '22220000220',  # 31
)


def lift(word):
    return ''.join('3'*r+'0'+'3'*(5-r) for d in word for r in [(int(d)+1) % 5])


def signal(raw, age, script):
    if age < 1:
        raise ValueError('both ages must be positive')
    row = {d: raw.literal(SLOTS[int(d)]) for d in '03'}
    for _ in range(3*age-1):
        row = {d: raw.chain(row[c] for c in lift(d)) for d in row}
    return raw.chain(row[c] for c in (lift(script)+'3'))


def install(word, left, right):
    if not word or set(word)-{'0', '2'}:
        raise ValueError('nonempty markers over 0 and 2 required')
    raw = Binary()
    marks = raw.chain(raw.literal(SLOTS[int(d)]) for d in word)
    return raw, raw.chain([marks, signal(raw, left, LEFT),
                           signal(raw, right, RIGHT), raw.literal('0000')])


def program(bits):
    """Target an arbitrary binary source state on a coincidence at a multiple of five."""
    q, digits = scan(0, bits)
    mid = ''.join('3'*r+'0'+'3'*(5-r) for d in digits for r in [(d+2) % 5])
    mid += '3'*((q+4) % 5)
    return ''.join('0'*r+'2'+'0'*(5-r) for d in mid for r in [(int(d)+4) % 5])+'0'


def positions(raw, root, phase, count):
    """Read a bounded prefix and the full high-position alphabet without expansion."""
    @cache
    def visit(node, p):
        if node < 3:
            return ((str(p), frozenset((p,))) if node == 2 else ('', frozenset()))
        a, b = raw.nodes[node]
        u, h = visit(a, p)
        v, g = visit(b, (p+raw.length[a]) % 5)
        return (u+v)[:count], h|g

    result = visit(root, phase)
    visit.cache_clear()
    del visit
    return result


class Report(NamedTuple):
    initial_bits: int
    commands: int
    sweeps: int
    simultaneous: bool
    memory: str
    cursor: int
    outcome: str


def replay(word, left, right, extra=50):
    """The first write-cursor change identifies the expiry sweep in the binary run."""
    raw, node = install(word, left, right)
    initial = raw.length[node]
    elapsed = 0
    memory = None
    # Use the larger input as a safety bound. State transitions only use TABLE.
    for k in range(1, 3*max(left, right)+extra+3):
        size = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size
        cursor = (elapsed+raw.length[node]) % 5
        if memory is None:
            if cursor == 4:
                continue
            if k % 3 or cursor not in (0, 1):
                raise AssertionError('unexpected expiry')
            memory = positions(raw, node, elapsed % 5, (k//3+1)*len(word))[0]
            same, expiry = cursor == 1, k
            continue
        _, alphabet = positions(raw, node, elapsed % 5, 0)
        if not raw.length[node]:
            outcome = 'exhausted'
        elif alphabet and ((cursor == 0 and max(alphabet) <= 2) or
                           (cursor == 4 and 3 not in alphabet) or
                           (cursor == 1 and alphabet == {2})):
            outcome = 'live'
        elif k >= expiry+2+extra:
            outcome = 'unknown'
        else:
            continue
        return Report(initial, elapsed, k, same, memory, cursor, outcome)
    raise AssertionError('expiry not reached')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mask', type=int, choices=range(32))
    parser.add_argument('left', type=int)
    parser.add_argument('right', type=int)
    args = parser.parse_args()
    word = MARKERS[args.mask]
    print('Markers', word)
    print(replay(word, args.left, args.right))


if __name__ == '__main__':
    main()
