"""Exact binary replay for two independent actors, array access and cyclic tag steps."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return import SWAP
from research.bobbin.logic_return.bobbin_logic_return_adder import Adder
from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder, steerer
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

SIGNALS = ('01040000', '01401400')
PULSES = ('001111', '111111')
BRIDGE = '1111334203312022221111222004311100010'
ACTOR = (
    (
        '2000222202000222202220022200002022020000220022020000222200220222200002200222020220200002002222000220002222',
        '20022200202202222022202020002222000022002200020222200222002222022200002002222000220002222',
        '200222002022220022202202200022200002022022000022202200002220222202022000220222000220002222',
        '20002222020022202220220020200022220000222202220222202220220020220202200222020220200002002222000220002222',
        '200022220200222022202200200020222200222202202220022200222202022202000222200020000202200022002220000220002222',
    ),
    (
        '2000222202002220222022002000220220000222022020002202222020222202220000200002220202002222000220002222',
        '200222002020222200200202200220222200022220022200220202200222020220200002002222000220002222',
        '200022220200222022202200022020220220222000220000202200002222022022220222002222022200002002222000220002222',
        '200022220200022220222002000022202002220222000020200022200002022002200002220222202022000220222000220002222',
        '200022220200022220022022000022022200200020000200220202200222020220200002002222000220002222',
    ),
)
ARRAY = (
    (
        '0313314314434001100012114303311110031403000',
        '00440001111211001112114300003311100331000',
        '000111434333311100400010033220433300',
        '0200041000012411140022200320033003403000',
        '333411014314114310111144200300033003403000',
    ),
    (
        '0011114011100010010214140033200033031140',
        '1110000412222000221144200033200331431140',
        '022200004112111400040032033100331000',
        '0200041000114114032000033003403000',
        '003133113411143440200300033100331000',
    ),
)


def word(bits):
    if set(bits)-set('01'):
        raise ValueError('expected a binary word')
    return bits


class Machine(Adder):
    """Each node is the literal sequence of high residues, represented as a DAG."""

    def __init__(self):
        super().__init__()
        self.items = [[self.text(w) for w in row] for row in ARRAY+ACTOR]
        self.items.append([self.pool.leaf(str(i).translate(SWAP)) for i in range(5)])
        self.key = steerer(self.pool)
        self.start = self.convert('0000', '0021', self.text(BRIDGE))

    def install_node(self, node):
        raw, _, encode = binary_encoder(self.pool)
        return raw, encode(node)

    def box(self, right, x, y):
        if not right:
            x, y = (self.key(z, 0, start=0, finish=0) for z in (x, y))
        pair = self.pool.join(self.pool.leaf('22222'), self.sub(x, 2), self.sub(y, 3))
        return pair if right else self.sub(pair, 4)

    def marker(self, origin, right, bit):
        s = SIGNALS[bit] if right else '0'+SIGNALS[bit]+'0'
        return self.convert(s, s[1:]+'0', 0) if origin else self.convert('0'+s[:-1], s, 0)

    def left(self, xs):
        node = self.box(False, 0, 0)
        for b in reversed(word(xs)):
            arm = self.pool.pair(self.marker(False, True, int(b)), node)
            node = self.box(False, arm, arm)
        return node

    def right(self, ys):
        node = 0
        ask = self.marker(True, False, 0)
        for b in reversed(word(ys)):
            node = self.box(True, *(self.pool.pair(node, ask if b == str(i) else 0)
                                    for i in range(2)))
        return node

    def compare(self, xs, ys):
        return self.install_node(self.pool.join(self.left(xs), self.right(ys),
                                                self.marker(True, False, 0)))

    def pair(self, words, src, dst):
        return self.pool.join(*(self.sub(self.convert(src, dst, u), i)
                                for i, u in enumerate(words)))

    def near(self, active, words):
        u = self.pair(words, '11', '11')
        if active:
            return self.convert('0000', '0201', self.pool.pair(u, self.text(BRIDGE)))
        return self.convert('0000', '0000', u)

    def far(self, first, last, words, consume=False):
        u = self.pair(words, '111', '110' if last else '111')
        if first:
            u = self.pool.pair(self.pool.leaf('3333'), u)
        return self.convert(('002' if consume else '020') if first else '111',
                            '000' if last else '111', u)

    def row(self, codes, xs):
        if len(codes) != len(xs)+1:
            raise ValueError('one control per gap is required')
        terms = [codes[0]]
        for b, f in zip(word(xs), codes[1:]):
            terms.extend((self.pool.leaf('2' if b == '1' else ''), f))
        return self.pool.join(*terms)

    def lookup(self, address, low, high):
        if len(low) != len(high) or not 0 <= address < len(low)-1:
            raise ValueError('invalid address or branch width')
        return tuple(self.near(i == address, arms) if i <= address else
                     self.far(i == address+1, i == len(low)-1, arms)
                     for i, arms in enumerate(zip(low, high)))

    def shift(self, n, suffixes, branches):
        def append(w, out):
            return out[:n]+(self.row(out[n:], w),)
        words = tuple(append(w, f) for w, f in zip(suffixes, branches))
        return (self.start,)+tuple(self.far(i == 0, i == n, arms, consume=True)
                                   for i, arms in enumerate(zip(*words)))

    def build(self, program, budget, width):
        """Unroll by remaining budget, command phase and width, with both bit choices."""
        if budget < 0 or width < 0 or not program:
            raise ValueError('expected a nonempty table and nonnegative budget and width')
        for w in program:
            word(w)

        @cache
        def compile_at(t, size):
            if not size:
                return (0,)
            if t == budget:
                return (self.pool.leaf('0'),)+(0,)*size
            suffixes = ('', program[t % len(program)])
            return self.shift(size-1, suffixes, tuple(compile_at(t+1, size-1+len(w))
                                                       for w in suffixes))
        return compile_at(0, width)


class Report(NamedTuple):
    bits: int
    commands: int
    sweeps: int
    result: str
    peak_nodes: int


def execute(raw, node, sweeps):
    """Apply the five original appendants at the ordinary binary command times."""
    length, t, peak = raw.length[node], 0, len(raw.nodes)
    for _ in range(sweeps):
        size = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        peak = max(peak, len(raw.nodes))
        t += size
    return length, t, peak, raw, node


def equal(xs, ys):
    m = Machine()
    raw, node = m.compare(xs, ys)
    # Only select an observation time. No request or match is supplied to the run.
    j = next((i for i, (x, y) in enumerate(zip(xs, ys)) if x != y), min(len(xs), len(ys)))
    duration = 18*j+(10 if j == len(xs) else 18)
    n, t, peak, raw, node = execute(raw, node, duration)
    present = [False, False, True]
    for x, y in raw.nodes[3:]:
        present.append(present[x] or present[y])
    if present[node] != (xs != ys):
        raise AssertionError('wrong comparison result')
    return Report(n, t, duration, 'different' if present[node] else 'equal', peak)


def replay(program, xs, budget):
    machine = Machine()
    controls = machine.build(program, budget, len(xs))
    raw, node = machine.install_node(machine.row(controls, xs))
    n, t, peak, raw, node = execute(raw, node, 12*budget)
    # Reference trajectory for comparison only.
    ys = xs
    for k in range(budget):
        if ys:
            ys = ys[1:]+(program[k % len(program)] if ys[0] == '1' else '')
    final = read(raw, node, t)
    if final != State(0, (0,)+(2,)*ys.count('1') if ys else ()):
        raise AssertionError('wrong terminal state')
    return Report(n, t, 12*budget, 'pending' if ys else 'drains', peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--program', nargs='+', default=['01', '', '0'])
    parser.add_argument('--input', default='10')
    parser.add_argument('--budget', type=int, default=3)
    parser.add_argument('--equal', nargs=2)
    args = parser.parse_args()
    print(equal(*args.equal) if args.equal else replay(args.program, args.input, args.budget))


if __name__ == '__main__':
    main()
