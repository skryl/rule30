"""Single-word reconstruction and next-sweep checks for unframed two-stack tables."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT, value
from research.bobbin.logic_return.bobbin_logic_return_seed import (
    ECHO, Plan, Program, cycle, drive, instructions, shifted, trim,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_direct import (
    OUTPUT, PATH, START, cost, widen, windows,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def sweep(p, w):
    q, u = send(p, tuple(map(int, w)))
    return q, ''.join(map(str, u))


def spell(p, w):
    """A canonical representative with send(0) equal to (p,w)."""
    parts = []
    a = 0
    for d in map(int, w):
        b = (d+4) % 5
        parts.append('3'*((b-a) % 5)+'2')
        a = b
    return ''.join(parts)+'3'*((p-a) % 5)


def encode(c):
    return Program(spell(1, c.middle), spell(3, c.last))


def fixed(m):
    return PATH[m]+'1'*59, START[m][1:73]


def constraints():
    """Universal necessary paths, independent of the length of each appendant."""
    x, t = fixed(0)
    y, u = fixed(2)
    return ' '.join(('direct-seed-02', x, y, t, u))


def passes(z):
    if set(z)-set('01234'):
        raise ValueError('expected residues modulo five')
    for m, u in ((0, z), (2, shifted(z, 4))):
        s, t = fixed(m)
        if drive(s[1:], u)[0] != t[1:]:
            return False
    return True


class Wires(NamedTuple):
    source: str
    passive: str
    exit: str


def wire(rules, m):
    q = cost(rules)
    s = widen(OUTPUT[m], q)
    t = widen(START[m], q)[1:]+'3'
    return Wires(s, PATH[m]+windows(rules)[m], t)


def successor(p, phases, w):
    """Use the literal representative on the first sweep and normalize after the last."""
    return sweep(0, drive(phases, spell(p, w))[1])[1]


def last_step(rules, m, w):
    return successor(3, wire(rules, m).passive, w)


def middle_step(rules, b, w):
    out = successor(1, wire(rules, b).source, w)
    return trim(value(rules[b][::-1]), out)


def trial(w):
    phase, head = sweep(3, UNIT)
    if phase != 0:
        raise AssertionError('unit failed to expose the zero cursor')
    p, u = 4, head+w
    for _ in range(81):
        p, u = sweep(p, u)
    return shifted(u, 2)


def split(w, extended):
    n = 0
    for a, b in zip(reversed(w), reversed(extended)):
        if a != b:
            break
        n += 1
    return Program(w[:len(w)-n], shifted(w[len(w)-n:], 4))


def unpack(w):
    return split(w, trial(w))


def rebuild(table, j, seed):
    """Recover representatives. Validation of every branch is separate."""
    rules = instructions(table, j)
    if set(seed)-set('01234'):
        raise ValueError('expected residues modulo five')
    last = [cycle(rules, j, last_step(rules[j], 1-e, seed),
                  lambda r, u: last_step(r, 0, u)) for e in (0, 1)]
    moving, empty = [], []
    for i, r in enumerate(rules):
        m = unpack(last_step(r, 2, last[0][i]))
        moving.append(encode(m))
        empty.append(trim(len(last[1][i]), last_step(ECHO, 2, m.last)))
    occupied = cycle(rules, j, middle_step(rules[j], 1, empty[j]),
                     lambda r, u: middle_step(r, 0, u))
    active = tuple(tuple(encode(Program(u[i], last[e][i]))
                         for e, u in enumerate((occupied, empty))) for i in range(len(table)))
    return Plan(active, tuple(moving))


def sends_to(s, a, t, b):
    route, out = drive(s, a)
    return route == t and sweep(0, out) == sweep(0, b)


def valid(empty, rules, c, targets, on_end):
    for m in (0, 1, 2):
        s, p, t = wire(rules, m)
        if m == 2:
            terminal = '' if empty else on_end.middle+on_end.last
            if not sends_to(s, c.middle, p, ''):
                return False
        else:
            terminal = targets[m].last
            cursor, out = drive(s, c.middle)
            if cursor != p:
                return False
            n = value(rules[m][::-1])
            q, u = sweep(0, out)
            a, v = sweep(0, targets[m].middle)
            if (q != a or len(u) != len(v)+n or u != v+str((a+1) % 5)*n):
                return False
        if not sends_to(p, c.last, t, terminal):
            return False
    return True


def closed(table, plan):
    if not table or len(plan.active) != len(table) or len(plan.moving) != len(table):
        return False
    for i, appendant in enumerate(table):
        rules = ('', appendant)
        active = plan.active[i]
        moving = plan.moving[i]
        if not valid(False, ECHO, moving, (moving, moving), active[1]):
            return False
        future = plan.active[(i+1) % len(table)]
        for e in (0, 1):
            targets = tuple(future[e and not w] for w in rules)
            if not valid(e, rules, active[e], targets, moving):
                return False
    return True


def candidate(table, j, z):
    instructions(table, j)
    if not passes(z):
        return False
    d = rebuild(table, j, z)
    return sweep(0, d.active[j][1].last)[1] == z and closed(table, d)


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
