"""Fully expanded NAND projections on five-rule Bobbin.

A leaf is True, False or a zero-based variable index. A pair is NAND.
Every pin in the resulting tuple is one Boolean constant or variable index.
"""
from argparse import ArgumentParser
from ast import literal_eval

from research.bobbin.logic_return.bobbin_logic_return import replay
from research.bobbin.logic_return.bobbin_logic_return_complexity import LEVER


def depth(e):
    if type(e) is bool or type(e) is int and e >= 0:
        return 0
    if isinstance(e, tuple) and len(e) == 2:
        return max(map(depth, e))+1
    raise ValueError('expected Boolean, nonnegative variable index or NAND pair')


def _width(e, h, i):
    """Lengths in five-bit slots, in both orientations."""
    if not isinstance(e, tuple):
        base = 6**i
        return base, (5**h-1)*base
    a, b = _width(e[0], h, i-1)
    c, d = _width(e[1], h, i-1)
    high = 6**i
    total = 5**h*high
    bracket = a+b+2*(c+d+total)
    return bracket+high, bracket+total-high


def length(e):
    d = depth(e)
    return 5*(_width(e, d+1, d)[0]+1)


def _base(i, digits, pin, h):
    for _ in range(i):
        digits = ''.join(LEVER[int(x)] for x in digits)
    forward = tuple((int(x), pin) for x in digits)
    return forward, forward*(5**h-1)


def _join(p, q):
    return p[0]+q[0], q[1]+p[1]


def _comm(p, q):
    return _join(_join(_join(p, q), p[::-1]), q[::-1])


def _code(e, h, i):
    if not isinstance(e, tuple):
        return _base(i, '3', e, h)
    a, b = (_code(x, h, i-1) for x in e)
    lamp = _base(i-1, LEVER[1], True, h)
    high = _base(i, '3', True, h)
    return _join(_comm(a, _comm(b, lamp))[::-1], high)


def layout(e):
    d = depth(e)
    forward, _ = _code(e, d+1, d)
    return tuple(p if k == j else False
                 for j, p in forward+((0, True),) for k in range(5))


def install(pins, values):
    if set(values)-set('01'):
        raise ValueError('expected a binary assignment')
    return ''.join(('1' if p else '0') if type(p) is bool else values[p] for p in pins)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('formula', type=literal_eval)
    parser.add_argument('--input', help='binary assignment in index order, run raw sweeps')
    args = parser.parse_args()
    d = depth(args.formula)
    print(f'bits={length(args.formula)} sweeps={d+2}')
    if args.input is not None:
        queue = install(layout(args.formula), args.input)
        count, answer = replay(queue, d+2)
        print(f'commands={count} final_five={answer[-5:]} answer={answer[-3]}')


if __name__ == '__main__':
    main()
