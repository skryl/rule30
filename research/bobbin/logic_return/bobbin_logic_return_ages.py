"""One end controller for a stack of arbitrary width on the original Bobbin rules."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_calls import Machine, execute, word
from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder

UNIT = '030403'
DIGITS = (3, 1)
SUFFIX = '02342443'
A = ('332130020044144444124412444444332111111111111111111111111111111111111111102342443',
     '340344441324444444444410340444444441011444444444441344441144433444444433302342443')
X = ('424410324444144444124414444444333111111111111111111111111111111111111111102342443',
     '002444441440444444444412310444444441412444444444441144441444433244444433402342443')
LEFT = '31011001110001104333111411110311141143114011'
RIGHT = '0111141101001100021224033003'


def value(w):
    n = 0
    for b in reversed(word(w)):
        n = 5*n+DIGITS[int(b)]
    return n


class Ages(Machine):
    """Indices name literal, possibly shared, segments of the installed tape."""

    def repeat(self, node, n):
        if n < 0:
            raise ValueError('negative repetition count')
        out = 0
        while n:
            if n % 2:
                out = self.pool.pair(out, node)
            node = self.pool.pair(node, node)
            n //= 2
        return out

    def units(self, n):
        return self.repeat(self.text(UNIT), n)

    def controller(self, nodes):
        if len(nodes) != 2:
            raise ValueError('two successor words are required')
        pair = self.pool.pair(*(self.sub(self.convert(X[b][6:], A[b][7:]+'3', node), b)
                                for b, node in enumerate(nodes)))
        return self.pool.join(self.text(LEFT), pair, self.text(RIGHT))

    def install3(self, node):
        raw, _, encode = binary_encoder(self.pool)
        return raw, raw.join(encode(node), raw.literal('000'))

    def program(self, width, w, f=(0, 0)):
        if width < 1:
            raise ValueError('pop requires a nonempty input')
        extra = self.units(5**(width-1)*value(w))
        return self.controller((f[0], self.pool.pair(extra, f[1])))

    def queue(self, xs, controller):
        return self.install3(self.pool.pair(self.units(value(xs)), controller))


def population(raw, node, t, unit=UNIT, cursor=3):
    """Verify every high in the compressed result and count complete units."""
    if (t+raw.length[node]) % 5 != cursor:
        raise ValueError('wrong write cursor')
    count = [0, 0, 1]
    for a, b in raw.nodes[3:]:
        count.append(count[a]+count[b])
    if count[node] % len(unit):
        raise ValueError('incomplete unit')
    seen = set()
    pending = [(node, t % 5, 0)]
    while pending:
        u, p, i = key = pending.pop()
        if key in seen or u < 2:
            continue
        seen.add(key)
        if u == 2:
            if p != int(unit[i]):
                raise ValueError('wrong high residue')
        else:
            a, b = raw.nodes[u]
            pending.extend(((a, p, i), (b, (p+raw.length[a]) % 5, (i+count[a]) % len(unit))))
    return count[node]//len(unit)


class Report(NamedTuple):
    bits: int
    commands: int
    sweeps: int
    remaining: str
    copies: int
    peak_nodes: int


def replay(xs, w):
    machine = Ages()
    control = machine.program(len(xs), w)
    raw, node = machine.queue(xs, control)
    n, t, peak, raw, node = execute(raw, node, 81)
    m = population(raw, node, t)
    expected = xs[1:]+(w if xs[0] == '1' else '')
    if m != value(expected):
        raise AssertionError('wrong appendant or remaining stack')
    return Report(n, t, 81, expected, m, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--input', default='10110')
    parser.add_argument('--append', default='011')
    args = parser.parse_args()
    print(replay(args.input, args.append))


if __name__ == '__main__':
    main()
