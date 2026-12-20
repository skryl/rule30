"""Exact five-rule binary replay of rewritten selectors and Boolean folds."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_ages import Ages
from research.bobbin.logic_return.bobbin_logic_return_calls import execute, word
from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.general.grid_revisit import grid_revisit_phase_wheel as wheel

FRONT = '4'*14+'1'
BEAT = FRONT+'0210123'
RESET = FRONT+'0221434'
FINISH = BEAT[1:]+'4'
COUNT = FRONT+'2020123'
RELEASE = FRONT+'2121434'
JOINER = '000014442421440000111'
ROUTE = (FRONT+'4443002', FRONT+'4040142')
LEFT = '11440000111401102000114424000400100011'
RIGHT = '111011442100020014420111100204002010001'
OPENING = '11000'+LEFT
CLOSING = RIGHT+'1114444'
LATCH = '44212200011442110022'
CHANGE = (('001', '0'), ('10', '1'))

START = ('4022440002204424', '2000110111')
ENTER = ('012140110212024211001144421440004242110011', '1440044400002044010001102144044242110011')
EXIT = ('11101144244201024442201424444001201114444', '1110114424420210001122110122014')
STOP = ('4422202024', '140142221124')

# One block per output residue. The unselected branch emits nothing.
BLOCKS = (
    (
        '1110114421000200144204040000421114444010011001221101121440121444044242110011',
        '111011442442022424042124424210020044001001214440440111001121440004242110011',
        '11440004424400112140014442144400001121424442120214201021440121444044242110011',
        '111011401110112144220001211014442144204011421101144010001144424421242110011',
        '1110114421000200144204040000400100112142144010001102214000400242110011',
    ),
    (
        '1110114421000200144201114242142400004440000100011204211011100121444044242110011',
        '11101144210002001442101121442110001420211202044242144001114440214044242110011',
        '1110114421000200144200004001121401400004400044244440400421444000400100011',
        '111011442442021424021440010211014420211011404011100114442140004242110011',
        '1110114424421442001440020000111442142040042024211001144421440004242110011',
    ),
)

# Print the same symbol on both branches, or the rail complement.
EMIT = (
    '1110114424420114400444000111444400140004212444200444002044010001100214044242110011',
    '111011442100020014420000401121402044422011000112140004421000111000121444044242110011',
    '114440442000444240011214240111214214440100011100121444044242110011',
    '11101144212440202110011444214401000121211011100121444044242110011',
    '11440044214020001202144401000114000110002000014214440000400100011',
)
MIRROR = '1110114221000200144201111024040042022140004401110000200142110011'


def transform(bit, payload):
    return ''.join(CHANGE[bit][int(c)] for c in word(payload))


def op(mask, b, d):
    """Mask bit 2*b+d is the result. 0b0111 means NAND."""
    if mask not in range(16) or b not in (0, 1) or d not in (0, 1):
        raise ValueError('expected a four-bit truth table and two bits')
    return (mask >> (2*b+d)) & 1


class Code(NamedTuple):
    left: int = 0
    right: int = 0
    clock: int = 0


class Switch(Ages):
    """Each integer in a Code names an exact concatenation of stored highs."""

    def __init__(self):
        super().__init__()
        self.items = [[self.text(w) for w in row] for row in BLOCKS+(EMIT,)]
        self.join = self.pool.join
        self.once = self.convert(RESET, FINISH, 0)
        self.twice = self.convert(RESET, FINISH, self.once)

    def choose(self, lo, hi):
        return self.join(self.sub(lo, 0), self.sub(hi, 1))

    def symbol(self, b):
        if b not in (0, 1):
            raise ValueError('expected a bit')
        return self.text('24'[b])

    def encode(self, payload):
        return self.text(''.join('24'[int(b)] for b in word(payload)))

    def install(self, node):
        raw, _, encode = binary_encoder(self.pool)
        return raw, raw.join(encode(node), raw.literal('0000'))

    def judge(self):
        return Code(self.join(self.text(OPENING), self.choose(self.symbol(0), 0)),
                    self.text(CLOSING), self.once)

    def machine(self, c, b, payload):
        return self.install(self.join(self.symbol(1-b), c.left, self.encode(payload),
                                      c.right, self.symbol(b), c.clock))

    def prepare(self, mask, d, c):
        # Compile all four possible continuations before installing either operand.
        left, right = [], []
        for b in range(2):
            bits = [op(mask, b, x) for x in range(2)]
            front = self.choose(*(self.join(self.symbol(1-i), c.left) for i in bits))
            back = self.choose(*(self.join(c.right, self.symbol(i), c.clock) for i in bits))
            left.append(self.join(self.text(ENTER[b]), front))
            right.append(self.join(back, self.text(EXIT[b])))
        return Code(
            self.join(self.text(OPENING), self.choose(*map(self.text, START)),
                      self.symbol(1-d), self.choose(*left)),
            self.join(self.choose(*right), self.symbol(d), self.choose(*map(self.text, STOP)),
                      self.text(CLOSING)), self.twice)

    def plan(self, program, halt=False):
        c = self.judge() if halt else Code()
        for mask, operand in reversed(program):
            c = self.prepare(mask, operand, c)
        return c

    def counted(self, n, payload):
        # The two homogeneous runs are the only parameters carrying the count.
        z = self.repeat(self.text('0'), n)
        return self.install(self.join(
            z, self.text(LEFT), self.text(MIRROR), self.encode(payload), self.text('4'),
            self.text(RIGHT), self.repeat(z, 4), self.text(JOINER),
            self.convert(COUNT, COUNT[1:]+'4', 0)))


class Report(NamedTuple):
    bits: int
    commands: int
    peak_nodes: int
    sweeps: int
    highs: str
    drained: bool


def observe(board, sweeps):
    length, elapsed, peak, raw, node = execute(*board, sweeps)
    state = read(raw, node, elapsed)
    if state[0] != 4:
        raise ArithmeticError('incorrect write phase')
    return Report(length, elapsed, peak, sweeps, ''.join(map(str, state[1])), node == 0)


def replay(program, bit, payload='', halt=False):
    if halt and payload:
        raise ValueError('a terminal fold uses the empty payload')
    m = Switch()
    board = m.machine(m.plan(program, halt), bit, payload)
    # One final sweep consumes all remaining low bits when the verdict is true.
    return observe(board, 44*len(program)+(23 if halt else 0))


def script(program):
    """Independent 8-slot templates for the data bit and the gate alongside it."""
    code = []
    table = wheel.library()
    for mask, d in program:
        if d not in (0, 1):
            raise ValueError('expected a bit')
        code.append(table[tuple(2*(i == 1)+d for i in range(4))])
        code.append(table[tuple(op(mask, i//2, i%2) for i in range(4))])
    return ''.join(code)


class Physical(NamedTuple):
    engine: str
    pairs: tuple
    result: int
    date: int
    reports: tuple | None


def physical(program, bit, *, alarm=True, backend='auto'):
    """Read actual pairs. A shorter receiver is useful for checking just the gates."""
    if bit not in (0, 1):
        raise ValueError('expected a bit')
    code = script(program)
    n = len(code)
    row, dock = wheel.install(bit, n, alarm=alarm, program=code)
    windows = [(2647*k+35, wheel.origin(dock.deadline, n-k)+33, 2) for k in range(0, n, 8)]
    windows.append((2647*n+1393, dock.port+1542, 1))
    if alarm:
        windows.extend((t, -194, len(wheel.turn.MARKER))
                       for t in range(dock.date-1, dock.date+2))
    engine, raw = wheel.sample(row, windows, backend)
    pairs = tuple(tuple(int(b == '0') for b in text) for text in raw[:n//8])
    value = int(raw[n//8])
    reports = None
    if alarm:
        reports = tuple(t for (t, _, _), text in zip(windows[-3:], raw[-3:])
                        if text == wheel.turn.MARKER)
    return Physical(engine, pairs, value, dock.date, reports)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bit', type=int, choices=(0, 1))
    parser.add_argument('program', nargs='*', help='hex truth table and operand, e.g. 71 is NAND 1')
    parser.add_argument('--payload', type=word, default='')
    parser.add_argument('--halt', action='store_true')
    parser.add_argument('--physical', choices=('gates', 'alarm'),
                        help='replay Rule 30 either through the result or the full receiver')
    args = parser.parse_args()
    if any(len(s) != 2 or s[1] not in '01' or s[0].lower() not in '0123456789abcdef'
           for s in args.program):
        parser.error('instructions use a hex truth table followed by one bit')
    if args.halt and args.payload:
        parser.error('--halt requires an empty payload')
    program = [(int(a, 16), int(b)) for a, b in args.program]
    if args.physical and (args.payload or not args.halt):
        parser.error('the physical fold corresponds to --halt')
    print(replay(program, args.bit, args.payload, args.halt))
    if args.physical:
        print(physical(program, args.bit, alarm=args.physical == 'alarm'))


if __name__ == '__main__':
    main()
