"""Three-way base-25 stack operation on the original five binary appendants."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_ages import Ages
from research.bobbin.logic_return.bobbin_logic_return_base25 import UNIT
from research.bobbin.logic_return.bobbin_logic_return_calls import execute, word
from research.bobbin.logic_return.bobbin_logic_return_tail import FINAL, JUMP, Report, matches

# Modes 0 and 1 are the two bits. Mode 2 is an empty input.
WEIGHTS = (5, 4)
A = ('024014414022111244441132041302044410131410441',
     '004410032034001041244303041302044410131410441',
     '024014414022111244441130341310000000000000000')
X = ('024014414022111244441103112002044411131410441',
     '334412020022001041244323212002044411131410441',
     '024014414022111244441130341310000000000000000')
GROW = '33424444444324131042444444444124441411441'
PULSES = ('103010', '401011')
LEFT = ('14020311', '0312241331100033241111003')
RIGHT = ('1003311021100003343322', '331331400312032220')
PACKETS = (
    (
        '111011103310334311341433311003',
        '1033120331143330033111100003',
        '10033403314003334100320311100003',
        '331021111001200320003101111003',
        '331331431112222121143300331100003',
    ),
    (
        '3310121343431334003240110311000111003',
        '1111203300100003311100003',
        '3310111100100302000311101111003',
        '3310033431411112243443331111003',
        '1003340101033341112313033241111003',
    ),
)


def code(xs):
    n = 0
    for b in reversed(word(xs)):
        n = 25*n+WEIGHTS[int(b)]
    return n


def cost(appendants):
    if len(appendants) != 2:
        raise ValueError('supply one appendant per bit')
    return max(12, 37*max(len(word(w)) for w in appendants)-8)


def phases(m, q, n):
    """Return the four histories used in the Lean certificate for one mode."""
    width = 17+2*q
    if m not in (0, 1, 2) or q < 12 or n < 0 or (m != 2 and width < 74*n):
        raise ValueError('invalid mode or insufficient sweep budget')

    def widen(s):
        return s[:-1]+'0'*(2*q)+s[-1]

    a, x = widen(A[m]), widen(X[m])
    window = GROW.rjust(width, '1') if m == 2 else (JUMP*(2*n)).ljust(width, '1')
    p = PULSES[m == 1]+'1'*16+PULSES[m == 2]+window
    return a, x, p, a[1:]+'0'


class Switch(Ages):
    """Build the two controls using a common branch at each of two cuts."""

    def __init__(self):
        super().__init__()
        self.items = [[self.text(w) for w in row] for row in PACKETS]

    def units(self, n):
        return self.repeat(self.text(UNIT), n)

    def passive(self, n):
        return self.repeat(self.text('2'), n)

    def select(self, last, later, low, high):
        pair = self.pool.pair(self.sub(low, 0), self.sub(high, 1))
        if last:
            return self.pool.pair(pair, self.text(RIGHT[later]))
        return self.pool.pair(self.text(LEFT[later]), pair)

    def control(self, last, signals, targets):
        def part(m, start, end, node):
            left, right = signals[m][1+last:3+last]
            return self.convert(left[start:end], right[start:end], node)

        final = [part(m, 28, None, targets[m][last]) for m in range(3)]
        low = self.select(last, True, final[0], final[2])
        high = part(1, 22, 28, final[1])
        return self.select(last, False, part(0, 6, 22, low), part(1, 6, 22, high))

    def prepare(self, appendants, empty=False):
        q = cost(appendants)
        signals = [phases(m, q, len(appendants[m]) if m < 2 else 0) for m in range(3)]
        u, v = map(self.text, FINAL)
        targets = [(self.pool.pair(u, self.passive(code(w[::-1]))), v) for w in appendants]
        targets.append((0, 0 if empty else self.pool.pair(u, v)))
        return tuple(self.control(last, signals, targets) for last in (False, True))

    def board(self, controls, front, pending):
        u, v = controls
        return self.install_node(self.pool.join(self.units(code(front)), u,
                                                self.passive(code(pending[::-1])), v))


def replay(front, pending, appendants, empty=False):
    """Install one call. The installer reads the controls and both raw stacks."""
    if empty and pending:
        raise ValueError('pending-empty control requires an empty pending stack')
    m = Switch()
    controls = m.prepare(appendants, empty)
    raw, node = m.board(controls, front, pending)
    duration = 45+2*cost(appendants)
    bits, t, peak, raw, node = execute(raw, node, duration)

    # Select only the reference output for the assertion after binary execution.
    if front:
        pending += appendants[int(front[0])]
        result, front = 'pop and push', front[1:]
    elif empty:
        result = 'drains'
    else:
        result, front, pending = 'change stacks', pending[::-1], ''
    expected = () if result == 'drains' else (
        (UNIT, code(front)), (FINAL[0], 1), ('2', code(pending[::-1])), (FINAL[1], 1))
    if not matches(raw, node, t, expected, cursor=0):
        raise AssertionError('incorrect five-rule source state')
    return Report(bits, t, peak, duration, result, front, pending)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--front', default='10')
    parser.add_argument('--pending', default='01')
    parser.add_argument('--empty', action='store_true')
    parser.add_argument('--appendants', nargs=2, default=('', '10'))
    args = parser.parse_args()
    print(replay(args.front, args.pending, args.appendants, args.empty))


if __name__ == '__main__':
    main()
