"""Replay a three-way unframed call on the five original Bobbin appendants."""

from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_ages import (
    A, SUFFIX, UNIT, X, Ages, value,
)
from research.bobbin.logic_return.bobbin_logic_return_calls import PULSES, execute, word
from research.bobbin.logic_return.bobbin_logic_return_tail import FINAL, JUMP, Report, matches

# In the order 0, 1, empty. These are the certificates checked by
# BobbinLogicTailTriple, BobbinLogicTailRoute and BobbinLogicTailAdapter.
END = '322232411323012120'+'1'*63
START = A+(END,)
OUTPUT = X+(END,)
FIRST = ('001001', '100001', '414000')
SERVICE = tuple('1'+s for s in PULSES+(PULSES[1],))
PATH = tuple(a+b for a, b in zip(FIRST, SERVICE))
SHARED = (
    '11211121111001112211221111012221112202211110122111',
    '112111211110122111101112211221111012221112212111122221111012111102221222111',
)
TERMINAL = (
    '11211121111001112211221111012222110122211110122111',
    '11211122112111010122211122221122112111101222111221111002221222111',
    '11211122112210111012211122211211110122221111201222111102221222111',
    '112111221122101211012211122211222211110122221111002221222111',
    '1121112111101222111101112211221111012111101111221111012211222211122111',
)
SOURCE = (
    '431114114104111011104444332121111111111111111111111111111111111111102342443',
    '441412244444444410310444444441412444444444441144441444433244444433402342443',
    '402441331333111111111111111111111111111111111111111111111111111111111111111',
)
SINK = (
    '002241444441222142444443224111111111111111111111111111111111111111023424433',
    '011012444444444110201234444414004444444444413444411444334444444333023424433',
    '402124121201111111111111111111111111111111111111111111111111111111111111113',
)
LAUNCH = '33300333030333003033303333030300330003303330300333'
LAND = '3333030330333303303033030330303333033303303303330333033330330333303'
PREPARE = '1331133311133331111333133313131133313333133311333313331333133111333113331113333113331133313333111333'
RETURN = '3311131113331313313333131113331133133311131333313311133331131113333133313133'


def cost(appendants):
    if len(appendants) != 2:
        raise ValueError('supply one appendant per bit')
    return max(0, 37*max(len(word(w)) for w in appendants)-68)


def widen(s, q, tail=8):
    return s[:-tail]+'1'*q+s[-tail:]


def windows(appendants):
    q = cost(appendants)
    return tuple((JUMP*len(w)).ljust(68+q, '1') for w in appendants)+('1'*(60+q)+SUFFIX,)


def constraints():
    """Necessary phase paths for each pair of branches of a reusable echo."""
    final = tuple(a[1:]+'3' for a in START)
    passive = tuple(p+w for p, w in zip(PATH, windows(('0', '1'))))
    for i, j in [(1, 0), (1, 2), (0, 2)]:
        for name, s, t in [('middle', OUTPUT, passive), ('last', passive, final)]:
            yield ' '.join((f'direct-{name}-{i}{j}', s[i], s[j], t[i], t[j]))


def moves(d):
    shifts = (d+2) % 5
    return '3'*shifts+'1'+'3'*(-shifts % 5)


def lift(w):
    return ''.join(SHARED[d == '3'] for d in w)


class Direct(Ages):
    """Compile one call with three independently specified continuations."""

    def __init__(self):
        super().__init__()
        self.data = len(self.items)
        self.items.append([self.text(lift(moves(i))) for i in range(5)])
        self.end = len(self.items)
        self.items.append([self.text(w) for w in TERMINAL])
        before = self.convert(SOURCE[2][:7], SERVICE[2], 0)
        after = self.convert(SERVICE[2], SINK[2][:7], 0)
        self.left = self.pool.join(self.text(LAUNCH), self.text(lift(PREPARE)),
                                   self.sub(before, self.end))
        self.right = self.pool.join(self.text(lift(RETURN)), self.sub(after, self.end),
                                    self.text(LAND))

    def dispatch(self, nodes):
        a, b, c = nodes
        data = self.pool.pair(self.sub(a, 0), self.sub(b, 1))
        terminal = self.convert(SERVICE[2], SERVICE[2], c)
        return self.pool.pair(self.sub(data, self.data), self.sub(terminal, self.end))

    def passive(self, y):
        return self.repeat(self.text('2'), y)

    def assemble(self, appendants, targets, on_end, empty):
        if len(targets) != 2:
            raise ValueError('supply one successor per bit')
        q = cost(appendants)
        payloads = [(self.pool.pair(m, self.passive(value(w[::-1]))), t)
                    for w, (m, t) in zip(appendants, targets)]
        payloads.append((0, 0 if empty else self.pool.pair(*on_end)))
        middle, terminal = [], []
        for i, (window, (m, t)) in enumerate(zip(windows(appendants), payloads)):
            middle.append(self.convert(widen(SOURCE[i][7:], q), window, m))
            terminal.append(self.convert(window, widen(SINK[i][7:], q, 9), t))
        return (self.pool.pair(self.left, self.dispatch(middle)),
                self.pool.pair(self.dispatch(terminal), self.right))

    def board(self, controls, front, pending):
        m, t = controls
        node = self.pool.join(self.units(value(front)), m, self.passive(value(pending[::-1])), t)
        return self.install3(node)


def replay(front, pending, appendants, empty=False):
    if empty and pending:
        raise ValueError('the empty control state requires an empty pending stack')
    machine = Direct()
    target = tuple(map(machine.text, FINAL))
    controllers = machine.assemble(appendants, (target, target), target, empty)
    raw, node = machine.board(controllers, front, pending)
    # Both the controller and the observation time are independent of the front.
    duration = 81+cost(appendants)
    bits, t, peak, raw, node = execute(raw, node, duration)
    if front:
        pending += appendants[int(front[0])]
        result, front = 'pop and push', front[1:]
    elif empty:
        result = 'drains'
    else:
        result, front, pending = 'change stacks', pending[::-1], ''
    expected = () if result == 'drains' else (
        (UNIT, value(front)), (FINAL[0], 1), ('2', value(pending[::-1])), (FINAL[1], 1))
    if not matches(raw, node, t, expected):
        raise AssertionError('incorrect five-rule source state')
    return Report(bits, t, peak, duration, result, front, pending)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--front', default='10')
    p.add_argument('--pending', default='01')
    p.add_argument('--empty', action='store_true', help='begin in the pending-empty state')
    p.add_argument('--appendants', nargs=2, default=('', '10'))
    p.add_argument('--constraints', action='store_true', help='print input for tail_search.cpp')
    args = p.parse_args()
    if args.constraints:
        print(*constraints(), sep='\n')
        return
    print(replay(args.front, args.pending, args.appendants, args.empty))


if __name__ == '__main__':
    main()
