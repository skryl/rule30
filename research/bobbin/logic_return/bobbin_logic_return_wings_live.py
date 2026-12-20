"""A live branch between two growing Wings counts followed by arithmetic.

The same binary queue continues into a multiply-add and an optional
three-way low-digit instruction. The code does not take the counts as
arguments. The replay below checks supported residues as a precondition.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from .bobbin_logic_return_calls import execute
from .bobbin_logic_return_index import binary_encoder
from .bobbin_logic_return_tail import matches
from .bobbin_logic_return_tail_factor import Op
from .bobbin_logic_return_tail_trio import DIGITS, EXAMPLE, GROW, UNIT, Trio
from .bobbin_logic_return_wings import A, B, C, D, EXIT, H, values

ENTER = ('3140', '1021')
PULSE = ('3341', '1443')
CLEAR = ('13120420400131121042222030041411', '24031430041244241401022302233001')
FINISH = ('304033030414402214121011213143342', '043431030310124341142200333301221')
ALIGN = '001000033140000311133100111'
PACKETS = (
    (
        '11003311140000311331000033433122220000301111000100111',
        '11003311140000311331000033111433122220301111000100111',
        '110033400003113311333342222000311101111000100111',
        '110033111400003113310000111012111100001101111000100111',
        '11000111100100001110121111000011011110001000033111433300111',
    ),
    (
        '11000111100100001110003133113311011110001000033111433300111',
        '110001111001000033140003334111003311140003322220003000111',
        '110001111001000011104100003311433311110001000033433300111',
        '1100334000031133100001110410000331143331111000100111',
        '110033111400003113310000111333111033001101111000100111',
    ),
)

LOW = (0, 3)
GAIN = (4, 2)
SCALE = (Op(1, 0, 0, 1), Op(0, 1, 0, 0))
TARGETS = ('31', '4230')


class Live(Trio):
    def __init__(self):
        super().__init__()
        self.starting = len(self.items)
        self.items.extend([[self.text(w) for w in row] for row in PACKETS])

    def prepare(self, k, code=SCALE, again=False):
        """Both operand-independent scripts, including all their successors."""
        if k < 0 or len(code) != 2:
            raise ValueError('nonnegative clock and two multiply-adds needed')
        times = []
        arms = []
        for b, op in enumerate(code):
            if again:
                suffixes = [self.text(TARGETS[b]+str(i)) for i in range(3)]
                node, ticks = self.program(EXAMPLE, suffixes)
            else:
                node, ticks = self.text(TARGETS[b]), 0
            s = op.clock()+GROW
            after = self.pool.pair(self.units(op.add), node)
            command = self.convert('1'+s, s+'0', after)
            branch = self.convert(FINISH[b], CLEAR[b]+'1', command)
            arms.append(self.sub(branch, self.starting+b))
            times.append(6*k+41+1+len(s)+ticks)
        body = self.pool.join(self.text(ALIGN), *arms)
        clock = self.convert(H*k+'1221', EXIT*k+'2210', body)
        return clock, times

    def install(self, program, m, n):
        if min(m, n) < 0:
            raise ValueError('negative counter')
        p = self.pool
        registers = p.join(self.text(A), self.repeat(self.text('1'), m), self.text(B),
                           self.text(C), self.repeat(self.text('2'), n), self.text(D))
        raw, _, encode = binary_encoder(p)
        return raw, raw.join(encode(p.pair(registers, program)), raw.literal('0'))


class Result(NamedTuple):
    counts: tuple[int, int]
    branch: int
    operand: int
    transformed: int
    final: int
    destination: str
    sweeps: int
    bits: int
    commands: int
    peak_nodes: int


def run(k, m, n, code=SCALE, again=False):
    machine = Live()
    program, times = machine.prepare(k, code, again)
    raw, node = machine.install(program, m, n)
    x, y = values(k, m, n)
    if y % 5 not in LOW:
        raise ValueError('the second count must end in digit 0 or 3 in base five')
    b = LOW.index(y % 5)
    operand = x+GAIN[b]
    transformed = final = code[b].evaluate(operand)
    destination = TARGETS[b]
    if again:
        quotient, d = divmod(transformed, 5)
        if d not in DIGITS:
            raise ValueError('the second instruction needs residue 3, 1 or 4')
        i = DIGITS.index(d)
        final, destination = EXAMPLE[i].evaluate(quotient), destination+str(i)
    # Use the reference only to select a sweep boundary for observation.
    bits, t, peak, raw, node = execute(raw, node, times[b])
    if not matches(raw, node, t, ((UNIT, final), (destination, 1)), cursor=0):
        raise AssertionError('affine result or successor mismatch')
    return Result((x, y), b, operand, transformed, final, destination,
                  times[b], bits, t, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int)
    parser.add_argument('m', type=int)
    parser.add_argument('n', type=int)
    parser.add_argument('--again', action='store_true', help='apply a second low-digit instruction')
    args = parser.parse_args()
    print(run(args.k, args.m, args.n, again=args.again))


if __name__ == '__main__':
    main()
