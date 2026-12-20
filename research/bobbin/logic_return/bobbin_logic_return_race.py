"""Two independently set timers race, update an accumulator and run the winner."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_reel.bobbin_logic_reel import MASKS, digits, steer
from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert, single
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

ENTER = digits('432430'), digits('431240')
AIM = digits('314304'), digits('302404')
ROUTE = digits('34444444444334')
LEFT = tuple(map(digits, (
    '33111222211110000212222111100211122200002111211333',
    '3311122221122220211000021222211110021112220002111211333',
    '3311122221122220021100002122221111002111222002111211333',
    '3311122221122220002110000212222111100211122202111211333',
    '3311122221122220000211000021222211110021112222111211333',
)))
RIGHT = tuple(map(digits, (
    '33111222111122200002111021222200012122220211122221222202212211333',
    '3311122211112220000212222021121222200001222202212211333',
    '33111222111122200002212222021112222111102122220001222202212211333',
    '331112221111222000021222202211112200002111122122202212211333',
    '3311122211112220000211100002312112202221100002200003313431122221222202212211333',
)))


def layer(right, i):
    """Six sweeps to decode letter i or to erase it on the other timer's signal."""
    if right:
        return tuple(v for d in single((i,)) for v in RIGHT[d])
    return single(LEFT[i])


def timer(raw, slots, right, n, program):
    """Apply the same five substitution rules to every depth, sharing common blocks."""
    if n < 0 or any(i not in range(5) for i in program):
        raise ValueError('expected a nonnegative timer and digits from 0 to 4')
    rules = tuple(layer(right, i) for i in range(5))
    for _ in range(n):
        slots = tuple(raw.chain(slots[i] for i in w) for w in rules)
    trigger = convert(ENTER[right], AIM[right], program)
    return raw.chain(slots[i] for i in trigger)


def load(u, v, x, i, j):
    """The two timer words depend on separate operands. No order test in the loader."""
    if min(x, i, j) < 0:
        raise ValueError('negative operand')
    raw = Binary()
    slots = tuple(raw.literal(w) for w in SLOTS)
    a = timer(raw, slots, False, 2*i, u)
    b = timer(raw, slots, True, 2*j+1, v)
    r = raw.chain([slots[1]]*x+[slots[0]])
    return raw, raw.chain((a, b, r, raw.literal('0000')))


def read(raw, node, t):
    """Enumerate highs in order while skipping arbitrarily large all-low subtrees."""
    present = [False, False, True]
    for a, b in raw.nodes[3:]:
        present.append(present[a] or present[b])
    pending = [(node, t)]
    highs = []
    while pending:
        u, k = pending.pop()
        if not present[u]:
            continue
        if u == 2:
            highs.append(k % 5)
            continue
        a, b = raw.nodes[u]
        pending.append((b, k+raw.length[a]))
        pending.append((a, k))
    return State((t+raw.length[node]) % 5, tuple(highs))


def program(mask):
    if mask not in range(32):
        raise ValueError('expected a five-bit mask')
    return convert((4,)+ROUTE[:-1], ROUTE, steer(MASKS[mask]))


class Report(NamedTuple):
    bits: int
    commands: int
    sweeps: int
    winner: str
    value: int
    result: str
    peak_nodes: int


def replay(x, i, j, left_mask=1, right_mask=2):
    """Run the binary queue. Only the assertions inspect branch and register values."""
    u, v = program(left_mask), program(right_mask)
    raw, node = load(u, v, x, i, j)
    bits, t, peak = raw.length[node], 0, len(raw.nodes)
    deadline = min(2*i, 2*j+1)
    finish = 6*deadline+6
    value = x+2*deadline
    mask = left_mask if i <= j else right_mask
    for k in range(finish+21):
        if k == finish:
            actual = read(raw, node, t)
            if actual != State(4, (u if i <= j else v)+(4,)*value):
                raise AssertionError('wrong continuation or accumulator')
        if k == finish+15 and read(raw, node, t) != State(value % 5, MASKS[mask]):
            raise AssertionError('wrong mask or residue')
        width = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        peak = max(peak, len(raw.nodes))
        t += width
    final = read(raw, node, t)
    if not final.ones:
        result = 'no highs'
    elif final.write == 4 and 3 not in final.ones and any(d != 1 for d in final.ones):
        result = 'growing'
    else:
        raise AssertionError('unexpected outcome')
    if bool(mask & (1 << (value % 5))) != (result == 'no highs'):
        raise AssertionError('wrong outcome')
    return Report(bits, t, finish+21, 'left' if i <= j else 'right', value, result, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--x', type=int, default=1)
    parser.add_argument('--i', type=int, default=1)
    parser.add_argument('--j', type=int, default=2)
    parser.add_argument('--left-mask', type=int, default=1)
    parser.add_argument('--right-mask', type=int, default=2)
    args = parser.parse_args()
    print(replay(args.x, args.i, args.j, args.left_mask, args.right_mask))


if __name__ == '__main__':
    main()
