"""Independent deadlines in Bobbin. Replay the full cyclic tag rules."""
from argparse import ArgumentParser, ArgumentTypeError
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import B, Y
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, load

WRAP = str.maketrans({'2': '323333', '3': '332333'})
ESCAPE = str.maketrans({'2': '1', '3': '2'})
FLIP = str.maketrans({'1': '2', '2': '1'})


class Comparison(NamedTuple):
    args: tuple[int, ...]
    due: int


def timer(k, depth):
    """A k-residue terminal that goes off after depth complete sweeps."""
    if k < 0 or depth < 0:
        raise ValueError('expected natural numbers')
    w = '3' * k
    for _ in range(depth):
        w = w.translate(WRAP)
    return w


def frame(args, due):
    return timer(4, due) + ''.join(timer(5, i) for i in args) + timer(1, due)


def seed(tests):
    return ''.join(frame(*p) for p in tests)


def tags(digits):
    return ''.join({'2': '100000', '3': '010000'}[r] for r in digits) + '0000'


def tape(tests, xy=True):
    digits = seed(tests)
    if xy:
        return load(tags(digits))
    return ''.join({'2': Y, '3': B}[r] for r in digits)


def cells(args, due, n):
    """Exact residues, in order, at the start of sweep n."""
    if n < 0 or due < 0 or any(i < 0 for i in args):
        raise ValueError('negative date or operand')
    if n <= due:
        return frame((i-n for i in args if i >= n), due-n)
    out = ''.join(timer(5, i-due-1) for i in args if i > due).translate(ESCAPE)
    return out.translate(FLIP) if (n-due-1) % 2 else out


def row(tests, n):
    return State(0, tuple(map(int, ''.join(cells(*p, n) for p in tests))))


def total(tests):
    """The number of permanent high positions after the last comparison."""
    return sum(5 * 6**(i-j-1) for xs, j in tests for i in xs if i > j)


def replay(tests, xy=True):
    """Use literal generation boundaries and check the closed form at each."""
    k = 2 if xy else 0
    deadline = max((p.due for p in tests), default=0)
    size = total(tests)
    previous = None
    for n, (t, w, s) in enumerate(literal(tape(tests, xy), k+deadline+4), -k):
        if n >= 0 and s != row(tests, n):
            raise AssertionError((n, s, row(tests, n)))
        yield n, t, w, s
        if not w:
            if size or (tests and n != deadline+2):
                raise AssertionError('unexpected exhaustion')
            return
        if n == deadline+2:
            previous = t, w
    if not size or previous != (t-10*size, w) or len(w) != 5*size:
        raise AssertionError('unexpected period')


def parse(text):
    """A comma-separated list of timers followed by /deadline."""
    try:
        xs, j = text.split('/')
        p = Comparison(tuple(map(int, xs.split(','))) if xs else (), int(j))
        if p.due >= 0 and all(i >= 0 for i in p.args):
            return p
    except ValueError:
        pass
    raise ArgumentTypeError('expected nonnegative operands/deadline, e.g. 2,0/1')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('tests', nargs='+', type=parse, metavar='i,.../j')
    parser.add_argument('--blocks', action='store_true', help='use Y and B directly')
    args = parser.parse_args()
    for n, t, w, s in replay(args.tests, not args.blocks):
        print(f'n={n} command={t} length={len(w)} q={s.write} ones={len(s.ones)} '
              f'front={"".join(map(str, s.ones[:18]))}')
    if w:
        print(f'permanently nonempty, period {10*total(args.tests)} commands')
    else:
        print(f'empty from command {t}')


if __name__ == '__main__':
    main()
