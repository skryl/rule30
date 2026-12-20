"""A width-independent base-25 pop and a width-dependent cyclic tag append."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_ages import Ages, Report, population
from research.bobbin.logic_return.bobbin_logic_return_calls import execute, word
from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder

UNIT = '313231323323'
DIGITS = (2, 1)
MERGED = '3040134121012412321134023'
ENTRY = ('144014410201401044441422', '124411411411001041144303')
EXIT = ('024014414022111244441132', '334412020022001041244303')
RESTORE = '041302044410131410441'
LINK = '1110003111122110012224322003111003'
PACKETS = (
    (
        '110010400312133100021100033140011',
        '140200311112333203110000111100111',
        '1114203113404020301100033114114111',
        '110010003111133103300111100111',
        '110001431222243030033400311120330331',
    ),
    (
        '1431122223311031341111000111',
        '1431032030111011000033114111',
        '143110320301110110000331',
        '1431113311103310011',
        '110001140031112111410330331',
    ),
)


def value(xs):
    n = 0
    for b in reversed(word(xs)):
        n = 25*n+DIGITS[int(b)]
    return n


class Base25(Ages):
    """Compile the two branches without looking at the input digit."""

    def __init__(self):
        super().__init__()
        self.items = [[self.text(w) for w in row] for row in PACKETS]

    def units(self, n):
        return self.repeat(self.text(UNIT), n)

    def controller(self, nodes):
        if len(nodes) != 2:
            raise ValueError('two successor words are required')
        arms = (self.sub(self.convert(EXIT[b][6:], ENTRY[b][7:]+'0', v), b)
                for b, v in enumerate(nodes))
        return self.pool.join(*arms, self.text(LINK))

    def resume(self, v):
        return self.convert(RESTORE, RESTORE[1:]+'1', v)

    def program(self, width, w, f=(0, 0)):
        if width < 1:
            raise ValueError('pop requires a nonempty input')
        extra = self.units(25**(width-1)*value(w))
        return self.controller((self.resume(f[0]), self.resume(self.pool.pair(extra, f[1]))))

    def queue(self, xs, controller):
        raw, _, encode = binary_encoder(self.pool)
        node = encode(self.pool.pair(self.units(value(xs)), controller))
        return raw, raw.join(node, raw.literal('0'))


def replay(xs, w='', merge_only=False):
    machine = Base25()
    if merge_only:
        if not xs or w:
            raise ValueError('merge-only replay needs a nonempty input and no appendant')
        controls = machine.controller((0, 0))
        duration, unit, cursor = 24, MERGED, 0
    else:
        controls = machine.program(len(xs), w)
        duration, unit, cursor = 45, UNIT, 1
    raw, node = machine.queue(xs, controls)
    n, t, peak, raw, node = execute(raw, node, duration)
    m = population(raw, node, t, unit=unit, cursor=cursor)
    expected = xs[1:]+(w if xs[0] == '1' else '')
    if m != value(expected):
        raise AssertionError('wrong appendant or remaining stack')
    return Report(n, t, duration, expected, m, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--input', default='10110')
    parser.add_argument('--append', default='')
    parser.add_argument('--merge-only', action='store_true')
    args = parser.parse_args()
    print(replay(args.input, args.append, args.merge_only))


if __name__ == '__main__':
    main()
