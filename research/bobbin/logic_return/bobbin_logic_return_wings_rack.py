"""A cyclic-tag update on individually growing Wings registers.

The compiler sees a program, a depth and a width. It does not see
the data bits or the higher digits of the register counts. The binary
source then executes all sweeps with its five ordinary appendants.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from .bobbin_logic_return_adder import Adder
from .bobbin_logic_return_calls import execute, word
from .bobbin_logic_return_index import binary_encoder
from .bobbin_logic_return_tail import matches
from .bobbin_logic_return_wings import A, B, C, D, EXIT, H

HOME = H+'3'
MIDDLE = '4201221'
END = EXIT[:-1]+'30'
POINT = ('1300', '4223')
HEAD = ('2220', '0342')
DRAIN = ('00124134231334014100', '33313341100143120000')
REST = ('42043402113221123400', '22100121111030403100')
LANE = ('2220', '0144')
WASH = ('10422344124130141101', '41222120020141400414')
PULSE = ('3330', '1023')
AFTER = ('24203342121411433211', '10313323401341224132')
ALIGN = '33300031143222200301111000'
TURN = '001000033400003111033111000033100033'
STOP = '11333'
PACKETS = (
    (
        '0010000331114000031113311331333111',
        '10000331114000031133121111000',
        '1000033114000031133101103310003114331111000',
        '100003311400003111331000033111400410003114331111000',
        '100003311140000311113311331110110003114331111000',
    ),
    (
        '111141110000331000433200301111000',
        '31222331032220311100021111000',
        '1000033140000311103311103310004333001111000',
        '10000331110003133400100003343331111000',
        '00100003340000311133100003311100031334',
    ),
)


def fresh(bits):
    return tuple(5 if b == '1' else 2 for b in word(bits))


def bit(x):
    if x < 0 or x % 5 not in (0, 2):
        raise ValueError('use nonnegative counts with residues 0 or 2')
    return int(x % 5 == 0)


def decode(counts):
    return ''.join(str(bit(x)) for x in counts)


def place(p, d):
    k = (d+4-p) % 5
    return '3'*k+'2'+'3'*(5-k)


class Rack(Adder):
    def __init__(self):
        super().__init__()
        self.items = [[self.text(w) for w in row] for row in PACKETS]
        self.items.extend([[self.text(place(p, d)) for d in range(5)] for p in range(2)])

    def segment(self, front, n):
        return self.pool.join(self.text(A if front else C),
                              self.pool.copies(self.text('1' if front else '2'), n),
                              self.text(B if front else D))

    def chain(self, front, code, counts):
        if len(code) != len(counts):
            raise ValueError('one code word is needed after each register')
        terms = []
        for i, (n, g) in enumerate(zip(counts, code)):
            terms.extend((self.segment(front and i == 0, n), g))
        return self.pool.join(*terms)

    def close(self, front, target):
        return self.pool.pair(self.sub(target, 2 if front else 3), self.text('3' if front else ''))

    def payload(self, i, last, b, code, append):
        front = i == 0
        before = 0 if front else self.close(
            i == 1, self.pool.pair(self.text(B if i == 1 else D), code[i-1]))
        if last:
            after = self.close(front, self.chain(front, code[i:], append))
        else:
            after = self.pool.pair(self.sub(self.text(A if front else C), 2 if front else 3),
                                   self.text('22' if b else ''))
        return self.pool.pair(before, after)

    def gap(self, front, last, arms):
        branches = []
        for b, arm in enumerate(arms):
            tail = DRAIN[b][1:]+'0' if last else WASH[b]
            source = REST[b] if front else AFTER[b]
            branches.append(self.sub(self.convert(source, tail, arm), b))
        bank = self.pool.join(self.text(ALIGN if front else ''), *branches,
                              self.text(STOP if last else TURN))
        return self.convert(MIDDLE if front else HOME, END if last else MIDDLE, bank)

    def compile(self, program, depth, width):
        if min(depth, width) < 0 or not program:
            raise ValueError('nonnegative depth and width and nonempty program required')
        table = tuple(fresh(w) for w in program)

        @cache
        def stage(t, n):
            if not n or t == depth:
                return (0,)*n
            append = ((), table[t % len(table)])
            following = tuple(stage(t+1, n-1+len(a)) for a in append)
            return tuple(self.gap(i == 0, i == n-1, [
                self.payload(i, i == n-1, b, following[b], append[b]) for b in range(2)
            ]) for i in range(n))
        return stage(0, width)

    def install(self, code, counts):
        decode(counts)
        node = self.chain(True, code, counts)
        raw, _, encode = binary_encoder(self.pool)
        return raw, raw.join(encode(node), raw.literal('0'))


class Result(NamedTuple):
    queue: str
    counts: tuple[int, ...]
    sweeps: int
    bits: int
    commands: int
    peak_nodes: int


def replay(program, counts, depth):
    machine = Rack()
    code = machine.compile(program, depth, len(counts))
    raw, node = machine.install(code, counts)
    size, t, peak, raw, node = execute(raw, node, 32*depth)
    # Compute the reference trajectory after the run, with no edits or timed decisions.
    xs = tuple(counts)
    for i in range(depth):
        if xs:
            b = bit(xs[0])
            xs = (tuple(n+(10 if b else 5) for n in xs[1:]) +
                  (fresh(program[i % len(program)]) if b else ()))
    parts = []
    for i, n in enumerate(xs):
        parts.extend(((C if i else A, 1), ('2' if i else '1', n), (D if i else B, 1)))
    if not matches(raw, node, t, parts, cursor=1):
        raise AssertionError('wrong queue, counter values, controls or write phase')
    if not xs:
        after, key = raw.sweep(node, t % 5)
        if after.length[key] != 0:
            raise AssertionError('last padding did not empty')
    return Result(decode(xs), xs, 32*depth, size, t, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bits')
    parser.add_argument('--program', nargs='+', default=['01', '', '0'])
    parser.add_argument('--depth', type=int, default=1)
    args = parser.parse_args()
    print(replay(args.program, fresh(args.bits), args.depth))


if __name__ == '__main__':
    main()
