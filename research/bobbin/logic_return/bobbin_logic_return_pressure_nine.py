"""Nine-sweep packet histories and a literal replay of four autonomous divisions."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.bobbin.logic_return.bobbin_logic_return_fold import drive
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import TABLE, scan

TRACE = (
    '041100123', '041110123', '041120123', '141220123', '141220220',
    '141220340', '101220340', '111220340', '211230340', '221230340',
    '231230340', '231330301', '231431301', '341431301', '341031301',
    '341131401', '341232001', '341333101', '441434101', '441044111',
    '441100112', '441200112', '441300112', '041400123', '041000123',
)
TOKEN = ('1', '1', '23', '2', '2')
GAINS = (10, 13, 14, 15, 18)


def count(k):
    q, r = divmod(k, 25)
    return 5*q+sum(i < r for i in GAINS)


def target(i):
    return count(i) % 5


def strip(i, n):
    return ''.join(TOKEN[j % 5] for j in range(i, i+n))


class Cut(NamedTuple):
    start: int
    stop: int
    control: str

    def choice(self):
        p = (int(TRACE[self.start][1])-self.control.count('3')) % 5
        return self.stop+5*((p-(self.stop >= 3)) % 5)

    def step(self):
        i, j = self.start, self.choice()
        e, c = drive(TRACE[j], self.control)
        if e[:-1] != TRACE[i][1:]:
            return None
        d = target(i)
        k = d+5*((int(e[-1])-(d >= 3)) % 5)
        return Cut(k, target(j), c)

    def accepted(self, n):
        return n >= 0 and (self.start+n) % 25 == self.choice() and self.step() is not None


FOUR = (
    Cut(11, 1, '34012001142420121012031343421221010111001233442414411401101111412414'
               '122414124414402034342421004410440444440240224420310434220421202000'),
    Cut(16, 4, '31140033434343420412142431101011021024324214340344110024431410020001'),
    Cut(14, 2, '3344133422242200240414104320'),
    Cut(2, 0, '3404334311'),
    Cut(0, 0, ''),
)


def replay(n):
    if n < 0:
        raise ValueError('expected a nonnegative parameter')
    width = 2730+3125*n
    start = FOUR[0]
    highs = strip(start.start, width)+start.control
    tape = ''.join(SLOTS[int(c)] for c in highs)+'0'*int(TRACE[start.start][0])
    elapsed = 0
    for stage, cut in enumerate(FOUR):
        p, row = scan(elapsed, tape)
        if p != int(TRACE[cut.start][0]) or ''.join(map(str, row)) != strip(cut.start, width)+cut.control:
            raise AssertionError('wrong literal source configuration')
        yield stage*9, elapsed, width, len(cut.control)
        if stage == len(FOUR)-1:
            if width != 5+5*n:
                raise AssertionError('unexpected output width')
            return
        # These nine sweeps use only the original five binary appendants.
        for _ in range(9):
            before = len(tape)
            tape = ''.join(TABLE[(elapsed+i) % 5] for i, b in enumerate(tape) if b == '1')
            elapsed += before
        width = count(cut.start+width)-count(cut.start)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('parameter', type=int, nargs='?', default=0)
    a = parser.parse_args()
    print('sweeps commands packets control')
    for row in replay(a.parameter):
        print(*row)


if __name__ == '__main__':
    main()
