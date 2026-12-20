"""Replay the 230022 divider, two-way or with an additional empty-stack branch."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_calls import PULSES, execute, word
from research.bobbin.logic_return.bobbin_logic_return_tail import FINAL, JUMP, Report, matches
from research.bobbin.logic_return.bobbin_logic_return_tail_direct import Direct, PATH, lift

UNIT = '230022'
END = '310224001140220'+'1'*26
START = ('32433124001044444444444441424441044411',
         '3341320243421234444441244444100000', END)
ACTIVE = ('42430241121144444444444441134441044411',
          '0341103004141431444441044444110000', END)
FINISH = ('040', '1444100', '')
GROW = '344244434344443344110'
EARLY = ('0444444444441330441204411', '433444441044444110000', '20'+'1'*26)
LATE = ('444444444441014441444410', '13444441233444100000', '1'*27)
LAUNCH = '3330333303000333033033033303030003333003030330333'
LAND = '333033303330333300333303300330003303333033330303303330333033'
ENTER_DATA = '1133113131313333111333111313333133113113331333313133133311133313131111311311333113131113313311131'
LEAVE_DATA = '3311333311311131113333111311333311313333133331311133311133133'
ENTER_EMPTY = '001110210000221'
LEAVE_EMPTY = '004433114241100'
PAIR_FIRST = '3143101102200022331141111401111011140334000010000'
PAIR_LAST = '0222211142400121111000431220002220300'


def number(bits):
    n = 0
    for b in reversed(word(bits)):
        n = 5*n+1+int(b)
    return n


def cost(appendants, pair=False):
    if len(appendants) != 2:
        raise ValueError('provide one appendant per bit')
    need = 37*max(len(word(w)) for w in appendants)
    return max(0, need+1-(35 if pair else 28))//2


def phases(m, q, n, pair=False):
    width = (35 if pair else 28)+2*q
    if m not in range(2 if pair else 3) or min(n, q) < 0 or (m < 2 and width < 37*n):
        raise ValueError('invalid mode or insufficient sweep budget')
    post = '0'*(2*q)+FINISH[m]
    a, x = START[m]+post, ACTIVE[m]+post
    window = GROW.rjust(width, '1') if m == 2 else (JUMP*n).ljust(width, '1')
    p = (PULSES if pair else PATH)[m]+window
    return a, x, p, a[1:]+'3'


class Short(Direct):
    """Use the same two selectors with new entry, exit and window histories."""

    def __init__(self):
        super().__init__()
        self.left = self.pool.join(self.text(LAUNCH), self.text(lift(ENTER_DATA)),
                                   self.sub(self.text(ENTER_EMPTY), self.end))
        self.right = self.pool.join(self.text(lift(LEAVE_DATA)),
                                    self.sub(self.text(LEAVE_EMPTY), self.end), self.text(LAND))

    def units(self, n):
        return self.repeat(self.text(UNIT), n)

    def assemble(self, appendants, targets, on_end, empty, pair=False):
        q = cost(appendants, pair)
        if len(targets) != 2 or (pair and empty):
            raise ValueError('expected two successors and a compatible empty branch')
        payloads = [(self.pool.pair(m, self.passive(number(w[::-1]))), t)
                    for w, (m, t) in zip(appendants, targets)]
        if not pair:
            payloads.append((0, 0 if empty else self.pool.pair(*on_end)))
        middle, terminal = [], []
        for i, (m, t) in enumerate(payloads):
            _, x, p, e = phases(i, q, 0 if i == 2 else len(appendants[i]), pair)
            if pair:
                middle.append(self.sub(self.convert(x[6:], p[6:], m), i))
                terminal.append(self.sub(self.convert(p[6:], e[6:], t), i))
            else:
                post = '0'*(2*q)+FINISH[i]
                middle.append(self.convert(EARLY[i]+post, p[13:], m))
                terminal.append(self.convert(p[13:], LATE[i]+post+'3', t))
        if pair:
            return (self.pool.join(self.text(PAIR_FIRST), *middle),
                    self.pool.join(*terminal, self.text(PAIR_LAST)))
        return (self.pool.pair(self.left, self.dispatch(middle)),
                self.pool.pair(self.dispatch(terminal), self.right))

    def board(self, controls, front, pending):
        m, t = controls
        node = self.pool.join(self.units(number(front)), m, self.passive(number(pending[::-1])), t)
        return self.install3(node)


def replay(front, pending, appendants, empty=False, pair=False):
    if (empty and pending) or (pair and not front):
        raise ValueError('the selected operation does not support this input')
    machine = Short()
    target = tuple(map(machine.text, FINAL))
    controls = machine.assemble(appendants, (target, target), target, empty, pair)
    raw, node = machine.board(controls, front, pending)
    duration = 41+2*cost(appendants, pair)
    bits, t, peak, raw, node = execute(raw, node, duration)
    if front:
        pending += appendants[int(front[0])]
        result, front = 'pop and push', front[1:]
    elif empty:
        result = 'drains'
    else:
        result, front, pending = 'change stacks', pending[::-1], ''
    expected = () if result == 'drains' else (
        (UNIT, number(front)), (FINAL[0], 1), ('2', number(pending[::-1])), (FINAL[1], 1))
    if not matches(raw, node, t, expected):
        raise AssertionError('unexpected five-rule source result')
    return Report(bits, t, peak, duration, result, front, pending)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--front', default='10')
    parser.add_argument('--pending', default='01')
    parser.add_argument('--appendants', nargs=2, default=('0', '1'))
    variant = parser.add_mutually_exclusive_group()
    variant.add_argument('--pair', action='store_true', help='require nonempty front stack')
    variant.add_argument('--empty', action='store_true', help='prepare for an empty pending stack')
    args = parser.parse_args()
    print(replay(args.front, args.pending, args.appendants, args.empty, args.pair))


if __name__ == '__main__':
    main()
