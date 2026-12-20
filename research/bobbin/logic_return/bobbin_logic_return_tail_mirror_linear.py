"""Apply conditional 0/2 substitutions to one saved word in the five-appendant source."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_ports import BASE
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_ribbon import (
    FRONT, PACKET, REAR, Ribbon, run, tape,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

CLOCK = {
    's': '140',
    'a': '14430',
    'm': '0244444432444134410444444444134444444444444144444444444444130',
}
SUBST = {'s': ('1', '0'), 'a': ('0', '01'), 'm': ('0101', '010')}
DIVIDE = '044444444343444444444441244444444444444042434411144010311244104413444444443310'
DIAGONAL = ('', '', 'asmsaasa', 'asaaasm', 'asaaaasas')
EMPTY = State(0, ())


def compile_matrix(a, b, c, d):
    if any(x not in range(5) for x in (a, b, c, d)) or (a*d-b*c) % 5 == 0:
        raise ValueError('an invertible matrix modulo 5 is required')
    if a == 0:
        return compile_matrix(c, d, a, b)+'s'
    r = c*a**3 % 5
    z = (d-r*b) % 5
    t = b*z**3 % 5
    return DIAGONAL[a]+'s'+DIAGONAL[z]+'s'+'a'*t+'s'+'a'*r+'s'


def schedule(ops):
    if set(ops)-set(CLOCK):
        raise ValueError('use a for add, s for swap or m for mix')
    return ''.join(CLOCK[o] for o in ops)


def substitute(w, ops):
    for op in ops:
        w = ''.join(SUBST[op][int(k)] for k in w)
    return w


class Program(Ribbon):
    def _words(self, packet, node):
        v = self.pool.nodes[node]
        if isinstance(v, tuple):
            return self.pool.pair(*(self.words(packet, w) for w in v))
        return self.pool.join(*(self.text(PACKET[5*packet+int(i)]) for i in v))

    def script(self, path, after):
        q, data = after
        if q not in range(5) or any(d not in range(5) for d in data):
            raise ValueError('invalid successor state')
        return self.convert('00'+path, '0'+path+str(q), self.text(data))

    def choose(self, w, bit, options, after):
        if len(options) != 2 or len(after) != 2:
            raise ValueError('two alternatives required')
        paths = (schedule(s) for s in options)
        controls = tuple(self.script(p, state) for p, state in zip(paths, after))
        first = self.wire('0410', BASE, 4, 0, self.text(FRONT))
        last = self.wire(BASE, '4144', 0, 4, self.text(REAR))
        root = self.pool.join(self.bank(0, bit), first, self.text(tape(w)), self.gap(controls), last)
        raw, _, fill = binary_encoder(self.pool)
        return raw, fill(root)

    def grouped(self, w, after):
        blocks = ''.join(c*5 for c in tape(w))
        raw, _, fill = binary_encoder(self.pool)
        return raw, fill(self.pool.pair(self.text(blocks), self.script(DIVIDE, after)))


def replay(w, bit, ops, after=(EMPTY, EMPTY)):
    return run(*Program().choose(w, bit, ops, after), 12+len(schedule(ops[bit])))


def weighted(w, after=EMPTY):
    return run(*Program().grouped(w, after), 80)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bit', type=int, choices=(0, 1))
    parser.add_argument('word')
    parser.add_argument('off')
    parser.add_argument('on')
    args = parser.parse_args()
    print(replay(args.word, args.bit, (args.off, args.on)))


if __name__ == '__main__':
    main()
