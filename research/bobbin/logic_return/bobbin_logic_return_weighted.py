"""Weighted comparison, live unary storage and three-way binary dispatch."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.bobbin.logic_return.bobbin_logic_return_compare import letters, packet
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_trio import (
    DIGITS, ENTER, GROW, SINK, SOURCE, Trio,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_end import suffixes
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import TABLE, scan

PUT_L = ('222333', '333')
PUT_R = ('3322', '33')
FIX_L = ('22', '22233')
FIX_R = ('33331113', '33322')
LETTERS = '01234'
PROGRAMS = ('1', '000', '101101')


def hide(d):
    k = (int(d)-3) % 5
    return '2'*k+'0'+'2'*(5-k)


def place(text, p):
    return ''.join(packet(p, d) for d in text)


def wrap(d):
    return place(packet(2, d), 2)


def last(program):
    q, digits = scan(0, program)
    return place(digits, 0)+'3'*q


def compile_targets(programs):
    """All three erase the quotient, then launch the selected binary state."""
    if len(programs) != 3:
        raise ValueError('three target programs required')
    machine = Trio()
    arms = []
    paths = suffixes([None]*3)
    for i, path in enumerate(paths):
        code = machine.text(last(programs[i]))
        node = machine.convert(SOURCE[i]+path, SINK[i]+path+'0', code)
        arms.append(machine.sub(node, machine.first+i))
    program = machine.pool.join(machine.left, *arms, machine.right)
    adapter = machine.convert('2'+GROW, GROW+'0', program)
    return machine.pool, adapter, len(ENTER[0])+len(paths[0])


def encode(raw, row, text):
    return raw.chain(row[d] for d in text)


def lift(raw, row, operation):
    return {d: encode(raw, row, operation(d)) for d in LETTERS}


def copies(raw, node, n):
    if n < 0:
        raise ValueError('negative copy count')
    result = 0
    while n:
        if n % 2:
            result = raw.join(result, node)
        node = raw.join(node, node)
        n //= 2
    return result


def front(raw, row, x, u):
    parts = []
    for a in [s for b in x for s in (1, int(b))]+[0]:
        middle = lift(raw, row, hide)
        parts.append(raw.join(encode(raw, middle, FIX_L[a]), encode(raw, row, PUT_L[a])))
        row = lift(raw, middle, hide)
    parts.append(encode(raw, row, '333'+place(u, 0)))
    return raw.chain(reversed(parts))


def rear(raw, row, y, weights, v, cursor, pool=None):
    parts = []
    for b, m in [s for d, w in zip(y, weights) for s in ((1, 0), (int(d), w))]+[(0, 0)]:
        parts.append(encode(raw, row, PUT_R[b]))
        middle = lift(raw, row, wrap)
        parts.extend((copies(raw, middle['2' if b else '0'], m), encode(raw, middle, FIX_R[b])))
        row = lift(raw, middle, wrap)
    final = {d: encode(raw, row, packet(0, d)) for d in LETTERS}
    if pool is None:
        data = encode(raw, final, v)
    else:
        @cache
        def fill(i):
            part = pool.nodes[i]
            if isinstance(part, tuple):
                return raw.join(fill(part[0]), fill(part[1]))
            return encode(raw, final, part)
        data = fill(v)
        fill.cache_clear()
        del fill
    parts.extend((data, copies(raw, row['3'], cursor), raw.literal('00')))
    return raw.chain(parts)


def install(x, y, weights, initial, u='', v='', cursor=0, pool=None):
    if (set(x) | set(y))-set('01') or len(y) != len(weights):
        raise ValueError('binary operands and one weight per right bit required')
    if min([initial, *weights]) < 0 or cursor not in range(5):
        raise ValueError('nonnegative counts and a valid cursor required')
    raw = Binary()
    row = {d: raw.literal(SLOTS[int(d)]) for d in LETTERS}
    prefix = front(raw, row, x, u)
    register = copies(raw, row['0'], initial)
    suffix = rear(raw, row, y, weights, v, cursor, pool)
    return raw, raw.chain((prefix, register, suffix))


def delay(x, y):
    for i, (a, b) in enumerate(zip(x, y)):
        if a != b:
            return 8*i+(6 if a < b else 7)
    return 8*min(len(x), len(y))+(4 if x == y else 2 if x < y else 3)


class Report(NamedTuple):
    outcome: str
    count: int | None
    initial_bits: int
    sweeps: int
    commands: int
    target: str | None
    target_line: str | None


def replay(x, y, weights, initial=0, programs=None):
    """Replay every raw binary sweep with no edits between calls."""
    duration = 0
    total = initial+sum(weights)
    if x == y and programs is not None and total % 5 not in DIGITS:
        raise ValueError('the final reader supports low digits 3, 1, 4')
    if programs is None:
        raw, node = install(x, y, weights, initial)
    else:
        pool, adapter, duration = compile_targets(programs)
        raw, node = install(x, y, weights, initial, v=adapter, cursor=2, pool=pool)
    bits, elapsed = raw.length[node], 0
    sweeps = delay(x, y)
    if x == y:
        sweeps += 1
        if programs is not None:
            sweeps += 19+duration+2
    for _ in range(sweeps):
        size = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size
    if x != y:
        p = (elapsed+raw.length[node]) % 5
        d = letters(raw, node, elapsed % 5)
        if x < y:
            if p != 0 or 2 not in d or not d <= {0, 1, 2}:
                raise AssertionError('cycle sector not established')
        elif p != 4 or 0 not in d or 3 in d:
            raise AssertionError('growth sector not established')
        return Report('cycle' if x < y else 'grow', None, bits, sweeps, elapsed, None, None)
    if programs is None:
        if not matches(raw, node, elapsed, (('0', total),), cursor=0):
            raise AssertionError('incorrect total')
        return Report('count', total, bits, sweeps, elapsed, None, None)
    target = programs[DIGITS.index(total % 5)]
    q, digits = scan(0, target)
    expected = ''.join(TABLE[d] for d in digits)
    if elapsed % 5 != q or raw.length[node] != len(expected) or raw.bits(node) != expected:
        raise AssertionError('the binary runs did not meet')
    return Report('launch', total, bits, sweeps, elapsed, target, expected)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('left')
    parser.add_argument('right')
    parser.add_argument('weights', type=int, nargs='*')
    parser.add_argument('--initial', type=int, default=0)
    parser.add_argument('--launch', action='store_true')
    args = parser.parse_args()
    print(replay(args.left, args.right, args.weights, args.initial,
                 PROGRAMS if args.launch else None))


if __name__ == '__main__':
    main()
