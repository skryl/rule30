"""A persistent low digit, a unary register and a conditional generator on Bobbin."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_counter import meter
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_pending import positions
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import deposit


MARK = ('2', '0')
LOAD = ('443214014', '443210110')
PATHS = {
    'C': ('42'+'4'*12+'1'+'4'*14+'14', '42'+'4'*12+'13'+'4'*13+'14'),
    'G': ('444', '444'),
    'H': ('00', '00'),
    '0': LOAD,
    '1': LOAD,
}
START = ('44321423'+'4'*13+'104', '4432103'+'4'*14+'104')
POLICIES = (
    '2431',  # 0
    '11110011',  # 1
    '33330121',  # 2
    '0222',  # 3
    '11100',  # 4
    '11001111',  # 5
    '33330122',  # 6
    '03300322',  # 7
    '3301',  # 8
    '43300',  # 9
    '33330343',  # 10
    '3040303',  # 11
    '311103',  # 12
    '3300033',  # 13
    '33330001',  # 14
    '33330042',  # 15
    '422',  # 16
    '322202',  # 17
    '311211',  # 18
    '30220220',  # 19
    '11110330',  # 20
    '11100330',  # 21
    '02030111',  # 22
    '333103222',  # 23
    '33222220',  # 24
    '330',  # 25
    '31214410',  # 26
    '10042433',  # 27
    '43003122',  # 28
    '1033012',  # 29
    '4331000330',  # 30
    '34103313314313313333',  # 31
)


def data(n, b):
    if n < 0 or b not in (0, 1):
        raise ValueError('expected a nonnegative register and a low bit')
    return '1'*n+MARK[b]


def execute(n, b, program):
    """Independent arithmetic specification, excluded from the compiler."""
    for op in program:
        if op == 'C':
            n, b = n+2*b, 1-b
        elif op == 'G':
            n += 1
        elif op in '01':
            n, b = n+1+b, int(op)
        elif op != 'H':
            raise ValueError('unknown command')
    return n, b


class Carry(Compiler):
    def wrap(self, age, body, route, gift=0):
        x, y = route
        prior = '4'*age
        frame = prior+'4'*len(x)
        left = self.convert(frame, prior+x, 0)
        right = self.convert(prior+y, frame, gift)
        return len(frame), self.pool.join(left, body, right)

    def install(self, n, b, program, *, beats=None, mask=None):
        if set(program)-PATHS.keys():
            raise ValueError('commands are C, G, H, 0 and 1')
        if beats is not None and beats < 0:
            raise ValueError('negative delay')
        if mask is not None and (mask not in range(32) or beats is None):
            raise ValueError('a terminal mask needs a delay and a value from 0 to 31')
        data(0, b)
        if n < 0:
            raise ValueError('negative register')
        body = self.pool.pair(self.pool.copies(self.text('1'), n), self.text(MARK[b]))
        age = 0
        for op in program:
            replacement = self.text(MARK[int(op)]) if op in '01' else 0
            age, body = self.wrap(age, body, PATHS[op], replacement)
        if beats is not None:
            timer = 0 if mask is None else self.text(deposit(
                3*beats, tuple(map(int, meter(POLICIES[mask])))))
            age, body = self.wrap(age, body, START, timer)
        raw, _, fill = binary_encoder(self.pool)
        return raw, raw.join(fill(body), raw.literal('0000')), age


class Report(NamedTuple):
    initial_bits: int
    sweeps: int
    commands: int
    outcome: str
    digits: tuple[int, ...] | None


def replay(n, b, program, *, beats=None, mask=None):
    """Every sweep applies the original binary appendants on a shared DAG."""
    raw, node, base = Carry().install(n, b, program, beats=beats, mask=mask)
    initial, elapsed = raw.length[node], 0
    target = base+3*(beats or 0)
    if mask is not None:
        target += 5
    for j in range(target+46):
        size = raw.length[node]
        if j == target and mask is None:
            q, digits = read(raw, node, elapsed)
            if q != 4:
                raise AssertionError('departure from the program frame')
            return Report(initial, j, elapsed, 'stored' if beats is None else 'running', digits)
        if j >= target:
            if not size:
                return Report(initial, j, elapsed, 'exhausted', None)
            q = (elapsed+size) % 5
            _, a = positions(raw, node, elapsed % 5, 0)
            if a and ((q == 0 and max(a) <= 2) or (q == 4 and 3 not in a)
                      or (q == 1 and a == {2})):
                return Report(initial, j, elapsed, 'live', None)
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size
    raise AssertionError('terminal policy failed to settle')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('units', type=int)
    parser.add_argument('bit', type=int, choices=(0, 1))
    parser.add_argument('program', help='C carry, G grow, H hold, 0 or 1 load')
    parser.add_argument('--beats', type=int, help='enter generator mode and wait this many beats')
    parser.add_argument('--mask', type=int, help='install the delayed terminal test')
    args = parser.parse_args()
    print(replay(args.units, args.bit, args.program, beats=args.beats, mask=args.mask))


if __name__ == '__main__':
    main()
