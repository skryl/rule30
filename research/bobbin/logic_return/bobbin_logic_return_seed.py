"""Reconstruct the complete framed Bobbin controller table from one normalized word."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_ages import A, SUFFIX, UNIT, X, value
from research.bobbin.logic_return.bobbin_logic_return_calls import PULSES, word
from research.bobbin.logic_return.bobbin_logic_return_tail import JUMP, cost, mark, paths
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send

IDLE = '1'*81
END = PULSES[0]+'1'*67+SUFFIX
DRAIN = PULSES[0]+'23'+'1'*73
CLEAR = PULSES[0]+'20'+'1'*73
FINAL = tuple(a[1:]+'3' for a in A)
ECHO = ('0', '1')


class Program(NamedTuple):
    middle: str
    last: str


class Block(NamedTuple):
    test: Program
    data: Program


class Plan(NamedTuple):
    active: tuple
    moving: tuple


def drive(phases, u):
    v = tuple(map(int, u))
    end = []
    for x in phases:
        p, v = send(int(x), v)
        end.append(str(p))
    return ''.join(end), ''.join(map(str, v))


def below(phases, u):
    return drive(phases, u)[1]


def shifted(u, delta):
    return ''.join(str((int(x)+delta) % 5) for x in u)


def constraints():
    """Feed this line to tail_search.cpp to enumerate necessary seed paths."""
    return ' '.join(('empty-test-last', IDLE, DRAIN, FINAL[1], FINAL[0]))


def passes(seed):
    if set(seed)-set('01234'):
        raise ValueError('seed digits must be residues 0 through 4')
    return (drive(IDLE[1:], seed)[0] == FINAL[1][1:] and
            drive(DRAIN[1:], shifted(seed, 4)) == (FINAL[0][1:], ''))


def packed(c, n):
    return c.middle+'2'*n+c.last


def unpack(x, y):
    n = 0
    for a, b in zip(reversed(x), reversed(y)):
        if a != b:
            break
        n += 1
    return Program(x[:len(x)-n], x[len(x)-n+3:])


def trial(x):
    p, u = 3, tuple(map(int, UNIT*81+x))
    for _ in range(162):
        p, u = send(p, u)
    return ''.join(map(str, u[3*len(UNIT):]))


def block(c):
    return Block(c, Program(below(X[1], c.middle), below(IDLE, c.last)))


def window(rules, b):
    q = cost(rules)
    return PULSES[b]+(JUMP*(2*len(rules[b]))).ljust(75+37*q, '1')


def wires(rules, b):
    s, t = paths(cost(rules))[b]
    return X[b][:6]+s, window(rules, b), FINAL[b][:6]+t


def charge(rules, b):
    return value(mark(rules[b][::-1]))


def trim(n, u):
    return u[:max(0, len(u)-n)]


def after_middle(rules, b, t):
    s, _, _ = wires(rules, b)
    return trim(charge(rules, b), below(s, below(X[1], t)))


def cycle(rules, j, start, operation):
    """Exactly the route of length N+i-startPhase in the Lean reconstruction."""
    n = len(rules)
    i = (j+1) % n
    u = start
    visits = []
    for k in range(2*n-i):
        if i+k >= n:
            visits.append(u)
        if i+k+1 < 2*n:
            u = operation(rules[(i+k) % n], u)
    return visits


def instructions(table, j):
    if not 0 <= j < len(table) or not table[j]:
        raise ValueError('select a phase with a nonempty appendant')
    return tuple(('', word(x)) for x in table)


def rebuild(table, j, seed):
    """Always returns a candidate. Only a validated candidate implements the table."""
    rules = instructions(table, j)
    if set(seed)-set('01234'):
        raise ValueError('seed digits must be residues 0 through 4')
    data = below(IDLE[1:], seed)
    last = [cycle(rules, j, below(window(rules[j], 1-e), data),
                  lambda r, u: below(window(r, 0), below(IDLE, u)))
            for e in (0, 1)]
    moving, empty = [], []
    for i in range(len(table)):
        x = below(END, last[0][i])
        m = unpack(x, trial(x))
        moving.append(block(m))
        empty.append(trim(3+len(last[1][i]), below(END, m.last)))
    middle = [cycle(rules, j, after_middle(rules[j], 1, empty[j]),
                    lambda r, u: after_middle(r, 0, u)), empty]
    active = tuple(tuple(block(Program(middle[e][i], last[e][i])) for e in (0, 1))
                   for i in range(len(table)))
    return Plan(active, tuple(moving))


def valid(empty, rules, c, targets, on_end):
    for b in (0, 1):
        mid = IDLE if b else CLEAR if empty else END
        east = IDLE if b else DRAIN if empty else END
        if drive(X[b], c.test.middle) != (mid, c.data.middle if b else ''):
            return False
        end = c.data.last if b else '' if empty else packed(on_end, 3)
        if drive(east, c.test.last) != (FINAL[b], end):
            return False
        s, p, q = wires(rules, b)
        route, payload = drive(s, c.data.middle)
        n = charge(rules, b)
        if route != p or len(payload) != len(targets[b].middle)+n:
            return False
        if payload != targets[b].middle+'2'*n:
            return False
        if drive(p, c.data.last) != (q, targets[b].last):
            return False
    return True


def closed(table, plan):
    if not table or len(table) != len(plan.active) or len(table) != len(plan.moving):
        return False
    for i, rule in enumerate(table):
        active = plan.active[i]
        moving = plan.moving[i]
        if not valid(False, ECHO, moving, (moving.test,)*2, active[1].test):
            return False
        rules = ('', rule)
        successor = plan.active[(i+1) % len(table)]
        for e in (0, 1):
            targets = tuple(successor[e and not r].test for r in rules)
            if not valid(e, rules, active[e], targets, moving.test):
                return False
    return True


def candidate(table, j, seed):
    instructions(table, j)
    return passes(seed) and closed(table, rebuild(table, j, seed))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--table', nargs='+', default=['01', '', '0'])
    parser.add_argument('--phase', type=int, default=0)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--constraints', action='store_true')
    group.add_argument('--seed')
    args = parser.parse_args()
    if args.constraints:
        print(constraints())
    else:
        print('accepted' if candidate(args.table, args.phase, args.seed) else 'rejected')


if __name__ == '__main__':
    main()
