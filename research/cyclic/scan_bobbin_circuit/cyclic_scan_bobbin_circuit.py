"""Neutral Boolean gates and arbitrary generated inputs to the five-rule Bobbin source.

The compiler emits fixed five-bit slots. The raw replay symbolically reads no
gate values. It removes one literal tape bit per command and appends the rule
word for a high head. A full queue snapshot is made only at each boundary.
"""
from collections import deque
from functools import cache
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan

BOTH = '3100AA000AAA13AB03AAB0AAABBB11AA11AA0033'
NEITHER = '3100AAA111AA13AAAABBBB13AAABBBB0333AABB0033AAA00AAA0033'
ADAPTER = '3103310033A002B000033C3410000B0110004004110033'
BACK = str.maketrans(dict(zip('01234', ('0', '2', '1', '333033', '333303'))))
DRAW = tuple('0'*r + '1' + '0'*(4-r) for r in range(5))


class Snapshot(NamedTuple):
    time: int
    tape: str

    @property
    def state(self):
        return scan(self.time, self.tape)


def generations(word, count):
    """Literal source sweeps, each reading exactly the queue present on entry."""
    queue = deque(word)
    time = 0
    yield Snapshot(time, word)
    for _ in range(count):
        for _ in range(len(queue)):
            if queue.popleft() == '1':
                queue.extend(TABLE[time % 5])
            time += 1
        yield Snapshot(time, ''.join(queue))


def follow(snapshot, count):
    """Later individual commands, keeping exhaustion absorbing."""
    time, tape = snapshot
    queue = deque(tape)
    yield tape
    for _ in range(count):
        if queue and queue.popleft() == '1':
            queue.extend(TABLE[time % 5])
        time += 1
        yield ''.join(queue)


def both(left, right):
    return BOTH, left, right


def neither(left, right):
    return NEITHER, left, right


def read(wire, assignment):
    return wire if isinstance(wire, bool) else assignment[wire]


def value(formula, assignment):
    if not isinstance(formula, tuple):
        return read(formula, assignment)
    gate, left, right = formula
    a, b = value(left, assignment), value(right, assignment)
    return a and b if gate == BOTH else not (a or b)


def depth(formula):
    if not isinstance(formula, tuple):
        return 0
    return 1 + max(depth(formula[1]), depth(formula[2]))


def delay(n, digits):
    """A residue string whose n-th neutral descendant is digits."""
    for _ in range(n):
        digits = digits.translate(BACK)
    return digits


def span(n):
    return (5**(n+1)-1)//4


def on_wire(digits, wire=True):
    return tuple((int(r), wire) for r in digits)


def fixed(n, digits):
    return on_wire(delay(n, digits))


def install(plan, n, a, b):
    slots = {'A': a, 'B': b}
    slots.update((r, fixed(n, r)) for r in set(plan) - set(slots))
    return tuple(pin for c in plan for pin in slots[c])


@cache
def layout(formula, levels):
    if not isinstance(formula, tuple):
        return on_wire(delay(3*levels, '3'), formula)
    if levels <= 0:
        raise ValueError("gate below input level")
    gate, left, right = formula
    return install(gate, 3*(levels-1), layout(left, levels-1), layout(right, levels-1))


def cost(formula, levels):
    """Exact number of slots without expanding the formula."""
    if not isinstance(formula, tuple):
        return span(3*levels)
    if levels <= 0:
        raise ValueError("gate below input level")
    gate, a, b = formula
    x, y = cost(a, levels-1), cost(b, levels-1)
    s = span(3*(levels-1))
    if gate == BOTH:
        return 15 + 5*s + 15*x + 5*y
    return 15 + 10*s + 20*x + 10*y


def probe(formula):
    """The resulting queue empties exactly for a true signal."""
    return layout(formula, depth(formula)) + ((0, True),)


def route(n, r, pins):
    lead = (r+2) % 5
    return (fixed(n+2, '3'*lead) + install(BOTH, n, pins, pins)
            + fixed(n+2, '3'*(5-lead)))


def rounds(formulas):
    return 3*max(map(depth, formulas), default=0)+3


def compile_list(formulas):
    """Fixed board emitting the exact FIFO scan of a generated binary word."""
    n = rounds(formulas)-3
    row = tuple(pin for j, g in enumerate(formulas)
                for pin in route(n, j % 5, layout(g, n//3)))
    return row + fixed(n+2, '3'*(len(formulas) % 5))


def input_size(formulas):
    """Number of binary cells in the complete compiled board."""
    n = rounds(formulas)-3
    total = sum(15 + 5*span(n) + 20*cost(g, n//3) + 5*span(n+2)
                for g in formulas)
    return 5*(total+(len(formulas) % 5)*span(n+2))


def draw(board, assignment):
    return ''.join(DRAW[r] if read(wire, assignment) else '00000' for r, wire in board)


def cap(n, q, digits):
    return delay(n, '3'*q) + digits + delay(n, '3'*(5-q))


def adapt(n, digits):
    """Turn four copies of an n-generation []/0⁵ comparator into []/[3]."""
    first = cap(n, 4, digits)
    mid = cap(n+1, 0, first)
    data = {'A': cap(n+2, 0, cap(n+1, 1, first)),
            'B': cap(n+2, 1, mid), 'C': cap(n+2, 3, mid)}
    data.update((r, delay(n+3, r)) for r in '01234')
    return ''.join(data[c] for c in ADAPTER)


def replay(formulas, assignment, commands=100):
    """Check the generated cursor, the queued ones and every later raw word."""
    word = draw(compile_list(formulas), assignment)
    target = ''.join(str(int(value(g, assignment))) for g in formulas)
    trace = list(generations(word, rounds(formulas)+1))
    launched, advanced = trace[-2:]
    direct = list(generations(target, 1))[-1]
    if any(frame.state.write for frame in trace[:-2]):
        raise AssertionError("nonneutral intermediate cursor")
    if launched.state != scan(0, target):
        raise AssertionError("incorrect generated FIFO")
    if advanced.time % 5 != len(target) % 5:
        raise AssertionError("cursor drift")
    if list(follow(advanced, commands)) != list(follow(direct, commands)):
        raise AssertionError("later raw queue diverged")
    return target, launched, advanced


def main():
    formulas = [both('a', 'b'), neither('a', 'b'), 'a', 'b', True, False]
    print('source cells', input_size(formulas), 'sweeps', rounds(formulas))
    for a, b in product((False, True), repeat=2):
        target, launch, after = replay(formulas, {'a': a, 'b': b})
        print(f'{int(a)}{int(b)} -> {target}  FIFO at {launch.time} {launch.state}'
              f'  raw queue at {after.time} {after.tape}')


if __name__ == '__main__':
    main()
