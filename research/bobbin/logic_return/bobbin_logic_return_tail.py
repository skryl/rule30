"""Simultaneous pop and push, stack change and exhaustion on the original binary source."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_ages import (
    A, LEFT, RIGHT, SUFFIX, UNIT, X, Ages, value,
)
from research.bobbin.logic_return.bobbin_logic_return_calls import PULSES, execute, word
from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import ROUTES

JUMP = '3'+ROUTES['push'][0][:-1]+'2'
FINAL = ('4', '04')


def mark(w):
    return ''.join('1'+d for d in word(w))


def stack(w):
    return value(mark(w)+'0')


def cost(appendants):
    if len(appendants) != 2:
        raise ValueError('supply one appendant per bit')
    return max(0, 2*max(map(len, appendants))-2)


def paths(q):
    def widen(s):
        return s[:-len(SUFFIX)]+'1'*(37*q)+SUFFIX
    return [(widen(x)[6:], widen(a)[7:]+'3') for x, a in zip(X, A)]


def constraints():
    """Necessary boundary histories of the four words in a returning echo block."""
    final = tuple(a[1:]+'3' for a in A)
    data = tuple(pulse+JUMP*2+'1' for pulse in PULSES)
    test = (PULSES[0]+'1'*67+SUFFIX, '1'*81)
    for label, s, t in (('data-last', data, final), ('data-middle', X, data),
                        ('test-last', test, final), ('test-middle', X, test)):
        yield ' '.join((label, *s, *t))


class Stacks(Ages):
    """Each pair of nodes gives a middle control word and a terminal one."""

    def slots(self, q, windows, outputs):
        middle = [self.text(LEFT)]
        terminal = []
        for i, ((s, t), (u, v), (m, z)) in enumerate(zip(paths(q), windows, outputs)):
            middle.append(self.sub(self.convert(s, u, m), i))
            terminal.append(self.sub(self.convert(v, t, z), i))
        return self.pool.join(*middle), self.pool.join(*terminal, self.text(RIGHT))

    def passive(self, y):
        return self.repeat(self.text('2'), y)

    def data(self, appendants, targets):
        q = cost(appendants)
        windows, outputs = [], []
        for bits, (m, t) in zip(appendants, targets):
            data = mark(bits[::-1])
            run = (JUMP*len(data)).ljust(75+37*q, '1')
            windows.append((run, run))
            outputs.append((self.pool.pair(m, self.passive(value(data))), t))
        return self.slots(q, windows, outputs)

    def header(self, empty, on_data, on_end):
        if empty:
            switch = ('20'+'1'*73, '23'+'1'*73)
            terminal = 0
        else:
            switch = ('1'*67+SUFFIX,)*2
            terminal = self.pool.join(on_end[0], self.passive(3), on_end[1])
        return self.slots(0, [switch, ('1'*75,)*2], [(0, terminal), on_data])

    def prepare(self, appendants, empty=False):
        target = tuple(map(self.text, FINAL))
        return self.header(empty, self.data(appendants, (target, target)), target)

    def board(self, controls, front, pending):
        m, t = controls
        node = self.pool.join(self.units(stack(front)), m,
                              self.passive(stack(pending[::-1])), t)
        return self.install3(node)


def matches(raw, node, elapsed, parts, cursor=3):
    """Compare all highs with a sequence of repeated patterns without expanding either tape."""
    highs = [0, 0, 1]
    for a, b in raw.nodes[3:]:
        highs.append(highs[a]+highs[b])
    if (elapsed+raw.length[node]) % 5 != cursor:
        return False
    if highs[node] != sum(len(pattern)*n for pattern, n in parts):
        return False

    @cache
    def literal(i, phase, pattern, k):
        if not highs[i]:
            return True
        if i == 2:
            return phase == int(pattern[k])
        a, b = raw.nodes[i]
        return (literal(a, phase, pattern, k) and
                literal(b, (phase+raw.length[a]) % 5, pattern, (k+highs[a]) % len(pattern)))

    def interval(i, phase, start):
        if not highs[i]:
            return True
        offset = 0
        for pattern, n in parts:
            end = offset+len(pattern)*n
            if start < end:
                if start+highs[i] <= end:
                    return literal(i, phase, pattern, (start-offset) % len(pattern))
                a, b = raw.nodes[i]
                return (interval(a, phase, start) and
                        interval(b, (phase+raw.length[a]) % 5, start+highs[a]))
            offset = end
        return False

    return interval(node, elapsed % 5, 0)


class Report(NamedTuple):
    bits: int
    commands: int
    peak_nodes: int
    sweeps: int
    result: str
    front: str
    pending: str


def replay(front, pending, appendants, empty=False):
    """Run one prepared call. The empty flag is the control state on entry."""
    if empty and pending:
        raise ValueError('the empty control state requires an empty pending stack')
    m = Stacks()
    controls = m.prepare(appendants, empty)
    raw, node = m.board(controls, front, pending)
    duration = 162+37*cost(appendants) if front else 81
    bits, t, peak, raw, node = execute(raw, node, duration)

    # Only the assertion inspects the selected appendant or predicts the outcome.
    if front:
        pending += appendants[int(front[0])]
        result, front = 'pop and push', front[1:]
    elif empty:
        result = 'drains'
    else:
        result, front, pending = 'change stacks', pending[::-1], ''
    expected = () if result == 'drains' else (
        (UNIT, stack(front)), (FINAL[0], 1), ('2', stack(pending[::-1])), (FINAL[1], 1))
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
