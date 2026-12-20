"""Move and test a running residue in the five-rule Bobbin source."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import (
    Report, digits, run,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_quotient import HISTORY, Quotient

CHARGED = '4444444444444414444444444444433243441131330321304414'
PLAIN = '44444444444444144444444444444333444414323001201214234444331144433'


BUD = '222223'*6


def instruction(text):
    if ':' in text:
        k, n = map(int, text.split(':'))
        if k in range(5) and n >= 0:
            return k, n
    elif int(text) in range(5):
        return int(text)
    raise ValueError('expected a digit 0..4 or k:n with digit k and nonnegative weight n')


class Cycler(Quotient):
    """One fixed setup plus the individually compiled instructions."""

    def program(self, code):
        front, rear = [], []
        for op in code:
            if type(op) is int and op in range(5):
                front.append(self.text('3'*op))
                rear.append(self.text('3'*(5-op)))
            elif (type(op) is tuple and len(op) == 2 and type(op[0]) is int
                  and op[0] in range(5) and type(op[1]) is int and op[1] >= 0):
                k, n = op
                offset = (2-k) % 5
                front.extend((self.text('3'*offset), self.pool.copies(self.text('00000'), n),
                              self.text('3'*(5-offset))))
            else:
                raise ValueError('expected a move digit or a (digit, weight) test')
        return self.pool.join(*front, *reversed(rear))

    def start(self, code, continuation=0, plain=False):
        route = PLAIN if plain else CHARGED
        setup = self.convert('00'+route, '0'+route+'0', continuation)
        return self.literal(0, self.pool.pair(setup, self.program(code)))


def replay(code, plain=False):
    return run(*Cycler().start(code, plain=plain), 67 if plain else 54)


def branch(code, arms=('021', '340')):
    """Read both dates in the same run. The observed population is never fed back."""
    c = Cycler()
    site = c.site(0, tuple(c.text(digits(word)) for word in arms))
    raw, root = c.start(code, site)
    bits = raw.length[root]
    elapsed = 0
    log = []
    for step in range(1, 92):
        width = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += width
        if step in (90, 91):
            log.append(Report(bits, step, elapsed, read(raw, root, elapsed)))
    return tuple(log)


def growth(k, n=1, i=0, continuation=''):
    """Supply k common passes. No per-location controls occur in the bank."""
    if min(k, n) < 0 or i not in range(5):
        raise ValueError('expected nonnegative passes, multiplicity and an address 0..4')
    c = Cycler()
    p = str(i)+PLAIN+'0'+HISTORY[5]
    if not k:
        return run(*c.literal(0, c.pool.pair(c.text(digits(continuation)),
                                             c.pool.copies(c.text(BUD), n))), 0)
    setup = c.convert(('0'+p[:-1])*k, p*k, c.text(digits(continuation)))
    bank = c.pool.copies(c.text(BUD), 5**k*n)
    return run(*c.literal(0, c.pool.pair(setup, bank)), 105*k)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('code', type=instruction, nargs='+',
                   help='digit d adds d, k:n emits n units if the running sum is k modulo 5')
    opt = p.add_mutually_exclusive_group()
    opt.add_argument('--plain', action='store_true', help='emit plain twos instead of charged units')
    opt.add_argument('--next', action='store_true', help='install a quotient reader and print both dates')
    a = p.parse_args()
    if a.next:
        for report in branch(a.code):
            print(report)
    else:
        print(replay(a.code, a.plain))


if __name__ == '__main__':
    main()
