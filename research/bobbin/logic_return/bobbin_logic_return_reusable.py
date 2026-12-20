"""Seven-instruction programs with exact dormant returns on guard failure."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_latch import Latch, identical

UNIT = '331333133313334'
MAKE = '444443434444441'
TEST = '0144441114444444111044444444104414444444331'
REPLY = '1201441124444444111044444444144411444444332'
REST = '0'*40
INPUT, OUTPUT = '01'+'0'*56, '1'+'0'*57
PATH = {'0': '0'*15, '1': '0'*14+'1', '2': '0'*14+'2', UNIT: MAKE}
HALT = ('halt',)
CHOOSE = ('x-', ('y?', ('x?', HALT)), ('x+', ('x?', HALT)))


class Frame(NamedTuple):
    banks: tuple[int, int, int]
    first: str = '0'
    second: str = '0'


class Reusable(Latch):
    def deliver(self, after, s, t, node):
        k = 1 if after else 2
        if s[:k] != t[:k] or s[:k] != ('1' if after else '01'):
            raise ValueError('mismatched release phases')
        return self.key(self.convert(s[k+1:], t[k+1:], node),
                        3 if after else 4, int(s[k]), int(t[k]))

    def guard(self, side, successor):
        f, m, b = successor.banks
        x, y = PATH[successor.first], PATH[successor.second]
        if side == 'x':
            spare = '114'+REST+y
            return Frame((self.deliver(False, INPUT, TEST+x, f),
                          self.deliver(True, REPLY+x, spare, m),
                          self.deliver(True, spare, OUTPUT, b)), UNIT, '2')
        if side == 'y':
            spare = '014'+REST+x
            return Frame((self.deliver(False, INPUT, spare, f),
                          self.deliver(False, spare, TEST+y, m),
                          self.deliver(True, REPLY+y, OUTPUT, b)), '1', UNIT)
        raise ValueError('choose x or y')

    def adapt(self, successor):
        f, m, b = successor.banks
        x, y = PATH[successor.first], PATH[successor.second]
        return (self.convert(PATH['0'], x, f), self.convert(x, y, m),
                self.convert(y, PATH['0'], b))

    def build(self, plan):
        """Both continuations are compiled without seeing the input."""
        if plan == HALT:
            return Frame(self.program((), 0))
        op, *args = plan
        if op in ('x?', 'y?') and len(args) == 1:
            return self.guard(op[0], self.build(args[0]))
        if op in ('x+', 'y+') and len(args) == 1:
            return Frame(self.put(op[0], self.adapt(self.build(args[0]))))
        if op in ('x-', 'y-') and len(args) == 2:
            pos, zero = (self.adapt(self.build(a)) for a in args)
            return Frame(self.read(op[0], zero, pos))
        raise ValueError(f'invalid plan {plan}')

    def install_frame(self, frame, x, y):
        f, m, b = frame.banks
        return self.load((f, self.text(frame.first), m, self.text(frame.second), b), x, y)


class Report(NamedTuple):
    length: int
    commands: int
    sweeps: int
    state: str
    peak_nodes: int


def replay(raw, node, limit=1000):
    """Inspect only the binary word and command cursor during the run."""
    size, peak = raw.length[node], len(raw.nodes)
    previous = [None, None]
    t = 0
    for i in range(limit+1):
        if not node:
            return Report(size, t, i, 'exhausted', peak)
        old = previous[i % 2]
        if old is not None and (t-old[2]) % 5 == 0 and identical(old[0], old[1], raw, node):
            return Report(size, t, i, 'returned', peak)
        if i == limit:
            break
        previous[i % 2] = raw, node, t
        width = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        peak = max(peak, len(raw.nodes))
        t += width
    raise ValueError('sweep limit reached')


def run(plan, x, y):
    machine = Reusable()
    code = machine.build(plan)
    return replay(*machine.install_frame(code, x, y))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--x', type=int, default=2)
    parser.add_argument('--y', type=int, default=1)
    args = parser.parse_args()
    print(run(CHOOSE, args.x, args.y))


if __name__ == '__main__':
    main()
