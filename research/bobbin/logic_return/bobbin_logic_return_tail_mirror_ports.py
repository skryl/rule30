"""Nine-sweep register selection in the five-rule source and exact 47-sweep subset tests."""
from argparse import ArgumentParser
from functools import cache

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_latch import high
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import (
    KICK, SELECT_FRONT, SELECT_PACKET, SELECT_REAR, Select, digits, run,
)
from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import ROUTES

OUTWARD = '22200202200002220002222'
INWARD = '2002202220000222200022'
BASE = '0000'


def clock(west, keep):
    """Every selected unit gives one zero. Every other unit disappears."""
    if keep:
        return ('3' if west else '0')+'0'*37
    return ('2' if west else '4')+ROUTES['clear'][0]


class Ports(Select):
    def __init__(self):
        super().__init__()
        self.write = cache(self._write)
        self.words = cache(self._words)

    def _words(self, packet, node):
        """Replace each high by the decoder packet for that branch."""
        v = self.pool.nodes[node]
        if isinstance(v, tuple):
            return self.pool.pair(*(self.words(packet, w) for w in v))
        return self.pool.join(*(self.text(SELECT_PACKET[5*packet+int(i)]) for i in v))

    def _write(self, p, node):
        v = self.pool.nodes[node]
        if isinstance(v, tuple):
            return self.pool.pair(*(self.write(p, w) for w in v))
        return self.pool.join(*(self.text(high(p, int(i))) for i in v))

    def wire(self, start, end, p, q, node):
        data = self.pool.pair(self.write(p, node), self.text('3'*((q-p) % 5)))
        return self.convert(start, end, data)

    def bridge(self, word):
        return self.wire(BASE, BASE, 0, 0, self.text(word))

    def gap(self, arms):
        word = self.pool.join(*(self.words(b, v) for b, v in enumerate(arms)))
        return self.wire(BASE, BASE, 0, 0, word)

    def build(self, counts, b, gaps, cursors):
        if len(counts) != len(gaps) or not counts or any(n < 0 for n in counts):
            raise ValueError('one gap per nonnegative register required')
        if any(len(g) != 2 for g in gaps) or len(cursors) != 2 or any(p not in range(5) for p in cursors):
            raise ValueError('two possible continuations and two output phases required')
        start = self.wire('0410', BASE, 4, 0, self.text(SELECT_FRONT))
        tune = KICK[0]*((cursors[0]-4) % 5)+KICK[1]*((4-cursors[1]) % 5)
        end = self.wire(BASE, '4144', 0, 4, self.text(tune+SELECT_REAR))
        parts = [self.bank(counts[0], b), start, self.gap(gaps[0])]
        for n, arms in zip(counts[1:], gaps[1:]):
            parts.extend((self.bridge(OUTWARD), self.pool.copies(self.text('0'), n),
                          self.bridge(INWARD), self.gap(arms)))
        raw, _, fill = binary_encoder(self.pool)
        return raw, fill(self.pool.join(*parts, end))

    def install_words(self, counts, b, gaps, cursors=(0, 0)):
        commands = [tuple(self.text(digits(v)) for v in g) for g in gaps]
        return self.build(counts, b, commands, cursors)

    def subset(self, counts, b, off, on):
        arms = []
        cursor = []
        for mask in off, on:
            if not counts or len(mask) != len(counts) or set(mask)-set('01'):
                raise ValueError('one selection bit per register required in each mask')
            clocks = [clock(i == 0, c == '1') for i, c in enumerate(mask)]
            cursor.append(int(clocks[0][0]))
            clocks.append(clocks[0][1:]+'0')
            arms.append([self.convert(s, t, 0) for s, t in zip(clocks, clocks[1:])])
        return self.build(counts, b, list(zip(*arms)), cursor)


def replay(counts, b, off, on):
    return run(*Ports().subset(counts, b, off, on), 47)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bit', type=int, choices=(0, 1))
    parser.add_argument('off', help='selected registers when the low bit is clear')
    parser.add_argument('on', help='selected registers when the low bit is set')
    parser.add_argument('counts', type=int, nargs='+')
    args = parser.parse_args()
    answer = replay(args.counts, args.bit, args.off, args.on)
    print(f'{answer.bits:,} binary input bits, {answer.commands:,} commands, {answer.sweeps} sweeps')
    print(f'Selected total {len(answer.state.ones)}, source exhausts {not answer.state.ones}')


if __name__ == '__main__':
    main()
