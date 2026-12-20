"""Conditional rewriting or execution of a contiguous binary data word on five-rule Bobbin."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_ports import BASE, Ports
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import digits, run
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan

FRONT = '22122213000311112214112322344003222300422202222'
REAR = '2211442222000231122221022000020111222112220032022223'
KICK = ('22114422220002312200032030322111122232211222', '2211442222000231220111211421122230023003222300422221222')
PACKET = (
    '22114111240023000133000011100211000110030342002222',
    '20010002442000223000411222032234003222300422202222',
    '22112223200222203200002221230000103211222232002222',
    '221122232212221120212232300003222300422202222',
    '2211442002200031230022210002344003222300422202222',
    '2211411121100040002300113234004003222300422202222',
    '22132200002221111022230304004003222300422202222',
    '200003111001211112200003230322111122232002222',
    '22114422220002312203200003003334322220234003222300422202222',
    '2211411124002300012121122211000041130213003222300422202222',
)
GROW = ('221141112400230000111323000032223212221222', '23022200012132212222000222234003222300422202222')


def tape(bits):
    if set(bits)-set('01'):
        raise ValueError('expected binary data')
    return bits.replace('1', '2')


def code(state):
    p, data = state
    if p not in range(5) or any(x not in range(5) for x in data):
        raise ValueError('invalid source state')
    return ''.join('1'*k+'0'+'1'*(5-k) for x in data for k in [(x-3) % 5])+'1'*(5+(p-2) % 5)


class Ribbon(Ports):
    def piece(self, op, word):
        if op == 'write':
            if len(word) != 2:
                raise ValueError('two alternatives required')
            return self.bridge(''.join(PACKET[5*b+d] for b, s in enumerate(word) for d in digits(s)))
        if op == 'literal':
            return self.text(tape(word))
        if op == 'expand':
            return self.pool.join(self.bridge(GROW[0]), self.text(tape(word)), self.bridge(GROW[1]))
        raise ValueError('unknown instruction')

    def assemble(self, n, b, body, phases):
        if len(phases) != 2 or any(p not in range(5) for p in phases):
            raise ValueError('two exit phases required')
        first = self.wire('0410', BASE, 4, 0, self.text(FRONT))
        tune = KICK[0]*phases[0]+KICK[1]*phases[1]+REAR
        last = self.wire(BASE, '4144', 0, 4, self.text(tune))
        parts = [self.bank(n, b), first, *(self.piece(*s) for s in body), last]
        raw, _, fill = binary_encoder(self.pool)
        return raw, fill(self.pool.join(*parts))

    def boot(self, state, b):
        return self.assemble(0, b, [('literal', code(state))], (0, 2))


def replay(state, b, sweeps=12):
    return run(*Ribbon().boot(state, b), sweeps)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bit', type=int, choices=(0, 1))
    parser.add_argument('source', help='binary input for the fixed five-rule queue')
    args = parser.parse_args()
    source = scan(0, args.source)
    print(f'Original state {source}')
    for sweeps in (10, 12):
        print(replay(source, args.bit, sweeps))


if __name__ == '__main__':
    main()
