"""Replay a controller made from the previous pilot's descendants and raw bits."""
from argparse import ArgumentParser

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.bobbin.logic_return.bobbin_logic_return_subst import block
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import digits
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_choice import substitute
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_launch import encode
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_quotient import (
    DURATION, FRONT, TRACK, Quotient, Report,
)
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_twice import CONTROL, UNIT

SETUP = '00000424133'
PULSE = '34432444140'
LINK = encode('2110022220433403312221000122220214111433031')
ROUTE = ('24401031124410441344444444333', '2311021442344443313444332')


def slots(bits):
    if set(bits) - {'0', '1'}:
        raise ValueError('expected binary pins')
    return ''.join('0000'+b for b in bits)


class Seed(Quotient):
    def panel(self, arms):
        if len(arms) != 2:
            raise ValueError('both continuations are required')
        nodes = []
        for b, route in enumerate(ROUTE):
            code = self.convert('1'+route[:-1], str(b)+TRACK[b][1:], arms[b])
            table = tuple(self.text(block(('', a) if b else (a, ''))) for a in '01234')
            nodes.append(substitute(self, code, table))
        left = self.pool.join(self.text(LINK), *nodes, self.text(FRONT))
        return self.convert(SETUP, PULSE, left)

    def install(self, arms, pins):
        left = self.panel(arms)
        spacer = self.convert(PULSE, SETUP, 0)
        timer = self.convert('0000', '0000', self.text(CONTROL+UNIT*8))
        right = self.pool.pair(spacer, timer)
        raw, _, fill = binary_encoder(self.pool)
        return raw, raw.chain((fill(left), raw.literal(slots(pins)), fill(right)))


def replay(arms, pins):
    """Read the live cursor at sweep 12 to choose the observation time only."""
    c = Seed()
    raw, root = c.install(tuple(c.text(digits(w)) for w in arms), pins)
    bits = raw.length[root]
    elapsed = 0
    for _ in range(12):
        size = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += size
    b = (elapsed+raw.length[root]-1) % 5
    if b > 1:
        raise ValueError('the number of set bits must be 0 or 1 modulo 5')
    for _ in range(DURATION[b]-1):
        size = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += size
    return Report(bits, b, 11+DURATION[b], elapsed, read(raw, root, elapsed))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('pins')
    parser.add_argument('--off', default='021')
    parser.add_argument('--on', default='340')
    args = parser.parse_args()
    print(replay((args.off, args.on), args.pins))


if __name__ == '__main__':
    main()
