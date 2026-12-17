"""Compile Boolean gates with an assignment-independent absolute launch date."""
from functools import cache
from itertools import product
from typing import NamedTuple

from research.cyclic.scan_bobbin_circuit import cyclic_scan_bobbin_circuit as c
from research.cyclic.scan_bobbin_clock.cyclic_scan_bobbin_clock import literal

PREFIX = '31033114000033'
SUFFIX = '3342200222333'
CHANNEL = '3100AA00033AAA0ABBBB0AABBBB1AAABB11AA11AA0033'
EQUALIZER = '31000AA00BB0000033BBB00AAA0033'
SHORT = '31AA0000033AAA000033'
TRIM = 'AAAAA'
PRICE = {c.BOTH: 2015, c.NEITHER: 2275}


def flip(plan):
    return plan.translate(str.maketrans('AB', 'BA'))


def plan(gate):
    balance = CHANNEL*5 + flip(CHANNEL)*5 + EQUALIZER
    if gate == c.BOTH:
        tail = flip(SHORT + TRIM)
    else:
        tail = SHORT*3 + TRIM*3 + flip(SHORT + TRIM*2)
    return PREFIX + gate + SUFFIX + balance + tail


class Module(NamedTuple):
    pins: tuple
    charge: int

    @property
    def date(self):
        return 5*len(self.pins)+self.charge


@cache
def static(n, digits):
    charge = 0
    for _ in range(n):
        digits = digits.translate(c.BACK)
        charge += 5*len(digits)-4*digits.count('3')
    return Module(c.on_wire(digits), charge)


def combine(items, extra=0):
    return Module(tuple(pin for item in items for pin in item.pins),
                  extra + sum(item.charge for item in items))


def stage(n, pattern, left, right, fee):
    pieces = {'A': left, 'B': right}
    pieces.update((r, static(n, r)) for r in set(pattern)-set(pieces))
    return combine([pieces[r] for r in pattern], fee)


@cache
def build(levels, formula):
    if not levels:
        if isinstance(formula, tuple):
            raise ValueError('formula exceeds assigned depth')
        return Module(((3, formula),), 0)
    if isinstance(formula, tuple):
        gate, left, right = formula
    else:
        gate, left, right = c.both(formula, formula)
    a, b = build(levels-1, left), build(levels-1, right)
    return stage(4*(levels-1), plan(gate), a, b, PRICE[gate])


def outlet(levels, r, formula):
    n = 4*levels
    j = (r+2) % 5
    x = build(levels, formula)
    return combine([static(n+2, '3'*j), stage(n, c.BOTH, x, x, 135),
                    static(n+2, '3'*(5-j))])


def panel(formulas):
    levels = max(map(c.depth, formulas), default=0)
    modules = [outlet(levels, r, f) for r, f in enumerate(formulas)]
    modules.append(static(4*levels+2, '3'*(len(formulas) % 5)))
    return combine(modules)


def replay(module, formulas, assignment):
    """No readout or intervention at an intermediate sweep boundary."""
    word = c.draw(module.pins, assignment)
    levels = max(map(c.depth, formulas), default=0)
    for now in c.generations(word, 4*levels+3):
        pass
    expected = ''.join(str(int(c.value(f, assignment))) for f in formulas)
    if now.time != module.date or now.tape != literal(expected):
        raise AssertionError("incorrect raw word or arrival date")
    return now


def main():
    formulas = [c.both('a', 'b'), c.neither('a', 'b')]
    module = panel(formulas)
    print('input cells', 5*len(module.pins), 'appointment', module.date)
    for a, b in product((False, True), repeat=2):
        now = replay(module, formulas, {'a': a, 'b': b})
        print(int(a), int(b), now.time, now.tape)


if __name__ == '__main__':
    main()
