"""Replay a sequence of multiply-adds on the literal five-rule source."""
from argparse import ArgumentParser
from functools import cache

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import bead, deposit
from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import ROUTES

from .bobbin_logic_return_cycler import Cycler
from .bobbin_logic_return_cycler_merge import COLLAPSE
from .bobbin_logic_return_tail_mirror_select import digits, run

PULSE = COLLAPSE + '34' + ROUTES['pop'][0]


class Product(Cycler):
    """Name literal words by nodes, including the guard-independent continuation."""

    def __init__(self):
        super().__init__()
        self.slot = cache(self._slot)

    def _slot(self, node, p):
        data = self.pool.nodes[node]
        if isinstance(data, tuple):
            q, x = self.slot(data[0], p)
            r, y = self.slot(data[1], q)
            return r, self.pool.pair(x, y)
        marker, drift = bead(7)
        units = []
        for d in data:
            q = (int(d) - 2) % 5
            units.append(self.text('1' * ((q - p - drift) % 5) + str(marker)))
            p = q
        return p, self.pool.join(*units)

    def script(self, tail):
        prepared = self.convert('4' + PULSE[:-1], PULSE, tail)
        q, draft = self.slot(prepared, 4)
        return self.pool.pair(draft, self.text('1' * ((4-q) % 5)))

    def controller(self, k, z, tail):
        if min(k, z) < 0:
            raise ValueError('nonnegative delay and addend required')
        t = 15 * k + 7
        return self.pool.join(
            self.text(deposit(t, (3, 3))), self.script(tail), self.text(deposit(t, (3, 3, 3))),
            self.pool.copies(self.text('11111'), z),
        )

    def install_chain(self, program, y, post=''):
        if y < 0:
            raise ValueError('nonnegative initial register required')
        tail = self.text(digits(post))
        for k, z in reversed(program):
            tail = self.controller(k, z, tail)
        return self.literal(4, self.pool.pair(tail, self.pool.copies(self.text('4'), y)))


def replay(program, y, post=''):
    """Read the queue only after all installed operations. No result is fed back."""
    raw, root = Product().install_chain(program, y, post)
    return run(raw, root, sum(15*k + 111 for k, _ in program))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('y', type=int)
    parser.add_argument('pairs', type=int, nargs='+', help='successive k z pairs for y ← (k+1)y+z')
    parser.add_argument('--post', default='')
    args = parser.parse_args()
    if len(args.pairs) % 2:
        parser.error('the list must consist of pairs')
    print(replay(list(zip(args.pairs[::2], args.pairs[1::2])), args.y, args.post))
