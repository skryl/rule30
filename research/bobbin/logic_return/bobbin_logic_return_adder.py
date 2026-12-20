"""Two independently installed five-rule programs exchange bit and carry signals."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_race import AIM, RIGHT, program, read
from research.bobbin.logic_reel.bobbin_logic_reel import MASKS, digits
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert, guard, single
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

ACTIVE = tuple(map(digits, (
    '33111222111122221111031233111331110111410000222312110000220000222202002233',
    '331112221111222000021110000211331331114111124311222200001222202212211333',
    '3311122211112220000212222021112222021000212221111222200033434341431333',
    '331112221111222000021222202111222331331222231111000012122202212211333',
    '331112221111222000021222233343111014311222111122220001222122202212211333',
)))
SINGLE = tuple(single((i,)) for i in range(5))
INCOMING = '431430'
OUTGOING = '314304'
EMISSION = '31430422444414444444444444114'
ARRIVAL = '4'+EMISSION[:-1]


def bits(n, width):
    if width < 0 or not 0 <= n < 1 << width:
        raise ValueError('the operand must fit the nonnegative bit width')
    return tuple((n >> i) & 1 for i in range(width))


class Adder(Compiler):
    """Each node names a whole residue program. The inputs are compiled separately."""

    def __init__(self):
        super().__init__()
        self.sub = cache(self._sub)
        self.items = [[self.text(w) for w in table] for table in (RIGHT, ACTIVE, SINGLE)]

    def _sub(self, node, mode):
        pool = self.pool
        v = pool.nodes[node]
        if isinstance(v, tuple):
            return pool.pair(self.sub(v[0], mode), self.sub(v[1], mode))
        return pool.join(*(self.items[mode][int(c)] for c in v))

    def transmit(self, bit, node):
        if bit:
            return self.convert(INCOMING, OUTGOING, node)
        q, w = self.drift(6, node, 4)
        return self.pool.join(self.text(guard(2, 2)), w,
                              self.pool.leaf('1'*((4-q) % 5)), self.text(guard(2, 3)))

    def listen(self, right, low, high):
        if right:
            low, high = self.sub(low, 2), self.sub(high, 2)
        mix = self.pool.pair(self.sub(low, 0), self.sub(high, 1))
        return mix if right else self.sub(mix, 2)

    def west(self, operand, target):
        """Every reply selects which pending write survives."""
        key = self.text(convert((4,)+AIM[0][:-1], AIM[0], target))

        def install(k, tail):
            if k == len(operand):
                return tail

            def arm(bit):
                data = self.pool.pair(tail, self.pool.leaf('1' if bit else ''))
                return install(k+1, self.convert(ARRIVAL, EMISSION, data))

            return self.transmit(operand[k], self.listen(False, arm(0), arm(1)))

        return install(0, key)

    def east(self, operand):
        """The incoming bit selects both a reply and the carry for the next column."""
        later = [0, self.pool.leaf('1')]
        for b in reversed(operand):
            def arm(c, a):
                return self.transmit((c+b+a) % 2, later[(c+b+a)//2])
            later = [self.listen(True, arm(c, 0), arm(c, 1)) for c in range(2)]
        return later[0]

    def install(self, u, v):
        raw, _, binary = binary_encoder(self.pool)
        return raw, raw.chain((binary(u), binary(v), raw.literal('0000')))


def load(width, a, b, target):
    compiler = Adder()
    west = compiler.west(bits(a, width), target)
    east = compiler.east(bits(b, width))
    return compiler.install(west, east)


class Report(NamedTuple):
    bits: int
    commands: int
    sweeps: int
    register: int
    result: str
    peak_nodes: int


def replay(width, a, b, mask=1):
    """Use the raw binary rules and inspect the register only at handoff."""
    target = program(mask)
    raw, node = load(width, a, b, target)
    length, t, peak = raw.length[node], 0, len(raw.nodes)
    finish = 41*width+6
    for k in range(finish+21):
        if k == finish and read(raw, node, t) != State(4, target+(4,)*(a+b)):
            raise AssertionError('wrong sum or continuation')
        if k == finish+15 and read(raw, node, t) != State((a+b) % 5, MASKS[mask]):
            raise AssertionError('wrong mask or residue')
        size = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        peak = max(peak, len(raw.nodes))
        t += size
    final = read(raw, node, t)
    if not final.ones:
        result = 'no highs'
    elif final.write == 4 and 3 not in final.ones and any(d != 1 for d in final.ones):
        result = 'growing'
    else:
        raise AssertionError('unexpected final state')
    if bool(mask & (1 << ((a+b) % 5))) != (result == 'no highs'):
        raise AssertionError('wrong outcome')
    return Report(length, t, finish+21, a+b, result, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--width', type=int, default=2)
    parser.add_argument('--a', type=int, default=3)
    parser.add_argument('--b', type=int, default=1)
    parser.add_argument('--mask', type=int, default=16)
    args = parser.parse_args()
    print(replay(args.width, args.a, args.b, args.mask))


if __name__ == '__main__':
    main()
