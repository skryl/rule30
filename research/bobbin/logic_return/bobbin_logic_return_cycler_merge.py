"""Run a positive weighted sum, with optional residue dispatch.

One copy of every unary unit occurs in the initial queue. Coefficients
select a finite timing word. The binary replay uses only the five source
appendants. The observed result does not drive the run.
"""
from argparse import ArgumentParser

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

from .bobbin_logic_return_cycler_dispatch import CLEAR, FINAL, LEFT, OUT, REST, RIGHT, Dispatch
from .bobbin_logic_return_tail_mirror_select import digits, run

COLLAPSE = '32444444324441344104444444444444144441144444444410444332444444333'
SUM = '02444444324441344104444444444444144441144444444410444332444444332'
LEFT_STEP = '14430'
RIGHT_STEP = '140'+LEFT_STEP


def route(j):
    """Coefficient j+2 on label 0, coefficient 1 on label 2."""
    if j < 0:
        raise ValueError('negative delay')
    return '04'+'444'*j+COLLAPSE+'3'


def plan(a, b):
    """Coefficient a on label 0 and b on label 2."""
    if min(a, b) < 1:
        raise ValueError('positive weights required')
    parts = ['00']
    while a != b:
        if a < b:
            parts.append(LEFT_STEP)
            b -= a
        else:
            parts.append(RIGHT_STEP)
            a, b = b, a-b
    parts.append(SUM)
    if a > 1:
        parts.append(route(a-2))
    return ''.join(parts)


class Merge(Dispatch):
    def frame(self, path, x, y, q, left, right):
        if min(x, y) < 0 or q not in range(5) or not path.startswith('0'):
            raise ValueError('nonnegative operands, final phase 0..4 and path starting at 0 required')
        row = self.pool.join(
            self.convert(path, path, left),
            self.pool.copies(self.text('2'), x),
            self.pool.copies(self.text('0'), y),
            self.convert(path, path[1:]+str(q), right),
        )
        return self.literal(0, row)

    def launch(self, path, x, y, k, arms):
        """Both continuations are present in the same program."""
        if k < 0 or len(arms) != 2 or any(q not in range(5) for q, _ in arms):
            raise ValueError('nonnegative passes and two successor states required')
        end = self.pool.pair(*(self.emit(b, self.convert(
            REST[b], CLEAR[b]+str(q), self.text(digits(word))))
            for b, (q, word) in enumerate(arms)))
        post = self.convert(OUT*k+FINAL, '020300'*k+'020334', end)
        return self.frame(path, x, y, 0, self.text(LEFT), self.pool.pair(self.text(RIGHT), post))


def weighted(a, b, x, y, q=0, left='', right=''):
    path = plan(a, b)
    c = Merge()
    return run(*c.frame(path, x, y, q, c.text(digits(left)), c.text(digits(right))), len(path))


def dispatch(j, x, y, k, arms=(State(0, ()), State(0, (0,)))):
    path = route(j)
    if (x+(j+2)*y+k) % 5 not in (0, 2):
        raise ValueError('branch contract requires a final residue of 0 or 2')
    return run(*Merge().launch(path, x, y, k, arms), len(path)+6*k+41)


def main():
    parser = ArgumentParser(description=__doc__)
    for name in ('a', 'b', 'x', 'y'):
        parser.add_argument(name, type=int)
    parser.add_argument('--passes', type=int, help='dispatch the result when a ≥ 2 and b = 1')
    args = parser.parse_args()
    if args.passes is None:
        print(weighted(args.a, args.b, args.x, args.y))
    elif args.a < 2 or args.b != 1:
        parser.error('use a ≥ 2 and b = 1 with --passes')
    else:
        print(dispatch(args.a-2, args.x, args.y, args.passes))


if __name__ == '__main__':
    main()
