"""One shared multiply-add script on all three branches of the five-rule source."""

from argparse import ArgumentParser
from functools import cache
from struct import pack
import sys

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import deposit, guard
from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import ROUTES

from .bobbin_logic_return_cycler_merge import COLLAPSE
from .bobbin_logic_return_cycler_twin_product import Product
from .bobbin_logic_return_tail import JUMP
from .bobbin_logic_return_tail_mirror_select import digits, run
from .bobbin_logic_return_tail_trio import DIGITS, ENTER, GROW, SINK, SOURCE, Trio, deploy

# One permutation of the same nine packets for each emitted digit.
COMMON = ('000230524', '254002300', '052234000', '000053422', '004002352')
PATH = COLLAPSE + '34' + ROUTES['pop'][0][:-1] + '2' + GROW
FLAT = '4'*91
EXAMPLE = ((7, 1), (0, 4), (11, 3))


def stage(i, a):
    route = '3' if a else JUMP + '20'
    return route.rjust(98 - len(ENTER[i]), '1')


class Digit(Trio):
    def __init__(self):
        super().__init__()
        self.slot = cache(lambda node, p: Product._slot(self, node, p))
        self.common = len(self.items)
        self.items.append([self.text(deploy(code)) for code in COMMON])

    def shared(self, post):
        seed = self.convert(PATH, PATH[1:] + '0', post)
        p, slot = self.slot(seed, 4)
        slot = self.pool.pair(slot, self.text('1'*((4-p) % 5)))
        q, middle = self.drift(91, slot, 4)
        keep = self.pool.join(self.text(guard(44, 2)), middle,
                              self.text('1'*((4-q) % 5)), self.text(guard(44, 3)))
        return self.sub(keep, self.common)

    def menus(self, table):
        if len(table) != 3 or any(min(a, z) < 0 for a, z in table):
            raise ValueError('supply three nonnegative slopes and offsets')
        left, right = [self.left], []
        for i, (a, z) in enumerate(table):
            pad = stage(i, a)
            timer = 15*max(0, a-1) + 7
            first = self.pool.pair(self.repeat(self.text('11111'), z),
                                   self.text(deposit(timer, (3, 3))))
            last = self.text(deposit(timer, (3, 3, 0, 0, 0, 0, 3)))
            left.append(self.sub(self.convert(SOURCE[i]+pad, FLAT, first), self.first+i))
            right.append(self.sub(self.convert(FLAT, SINK[i]+pad+'4', last), self.first+i))
        return self.pool.join(*left), self.pool.join(*right, self.right)

    def terminal(self):
        """Erase the quotient and empty on residue 4, otherwise leave one fixed high."""
        arms = []
        for i, r in enumerate(DIGITS):
            pad = stage(i, 0)
            suffix = self.text('' if r == 4 else '0')
            node = self.convert(SOURCE[i]+pad, SINK[i]+pad+'0', suffix)
            arms.append(self.sub(node, self.first+i))
        return self.pool.join(self.left, *arms, self.right)

    def compile(self, program, post=''):
        node = self.terminal() if post is None else self.text(digits(post))
        for d in reversed(program):
            front, back = self.menus(d)
            node = self.pool.join(front, self.shared(node), back)
        return node

    def load(self, n, controller):
        return self.install_node(self.pool.pair(self.units(n), controller))


def predict(program, n):
    """Elapsed sweeps for the final observation and expected register for comparison."""
    elapsed = 0
    for d in program:
        x, r = divmod(n, 5)
        a, z = d[DIGITS.index(r)]
        n = a*x + z
        elapsed += 227 + 15*max(0, a-1)
    return elapsed, n


def replay(program, n, post=''):
    machine = Digit()
    controller = machine.compile(program, post)
    raw, root = machine.load(n, controller)
    elapsed, _ = predict(program, n)
    return run(raw, root, elapsed)



def dump(stream, program, n, post):
    """Emit one literal binary graph. Terminal mode supplies no observation time."""
    machine = Digit()
    raw, root = machine.load(n, machine.compile(program, post))
    elapsed = 0 if post is None else predict(program, n)[0]
    stream.write(pack('<IIII', len(raw.nodes), root, elapsed, post is None))
    for a, b in raw.nodes[3:]:
        stream.write(pack('<II', a, b))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?', default=6)
    parser.add_argument('--calls', type=int)
    parser.add_argument('--post', default='023')
    parser.add_argument('--dump', action='store_true', help='send the binary graph to the native runner')
    parser.add_argument('--terminal', action='store_true',
                        help='install the terminal test and dump without an observation time')
    args = parser.parse_args()
    calls = args.calls if args.calls is not None else (2 if args.terminal else 1)
    if min(args.n, calls) < 0:
        parser.error('nonnegative count and number of calls required')
    program = [EXAMPLE]*calls
    if args.dump or args.terminal:
        dump(sys.stdout.buffer, program, args.n, None if args.terminal else args.post)
    else:
        print(replay(program, args.n, args.post))
