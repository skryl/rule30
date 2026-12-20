"""A three-way affine update by the standard five binary appendants."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_ages import Ages
from research.bobbin.logic_return.bobbin_logic_return_calls import execute
from research.bobbin.logic_return.bobbin_logic_return_fold import spell
from research.bobbin.logic_return.bobbin_logic_return_tail import matches
from research.bobbin.logic_return.bobbin_logic_return_tail_factor import Op

# The six packet images and their programs match BobbinLogicTailTrio.lean.
PACKETS = (
    '1100111001111440100011000011100011100110001110001111411000040111121221110000111121111001100011100011100011201110141011000111',
    '1100111001111441110111000011110000111440101100001211110122110000211000111001111411141110011114100111141002101111000100111410141011000111',
    '110011100111144010001100001110001110011000111000111100111141100001111401110000111223200003000011133302111410001144100011201110141011000111',
    '110011100111140100001011141110002122111100011100300003001110001313000010302111001000111141111000111144100011201110141011000111',
    '1100111001111441000111001101111001111000033220014000021000111001100011100014113303021410000111141002101111000100111410141011000111',
    '11001110011114411101110000111400400111100001000033001001111000111334111401114212200003111100211300333310001110021101110141011000111',
)
SINGLE = (
    ('0003222', '0300222', '000030000222', '0030222', '3000222'),
    ('002411', '00024000011', '400112', '240011', '024011'),
    ('50000111222', '25000011122', '22500001112', '22250000111', '12500001122'),
)
PULSES = (
    '0144320',
    '1123300',
    '2230100',
)

# Low digits, divider paths and the two ten-phase adapters.
DIGITS = (3, 1, 4)
UNIT = '0013223'
GROW = '334342444444444410'
ENTER = (
    '024412120223131444443304131444444332',
    '032444142010314111042344443331444334',
    '04343333344444444444411312121344444444124124410144444444332',
)
LEAVE = (
    '124412403420241444443304131444444332',
    '234444102130012012142344443311444330',
    '32343322244444444444411311111144444444144144411144444444332',
)
SOURCE = (
    '03320241444443304131444444332',
    '21130012012142344443311444330',
    '4304444444444411311111144444444144144411144444444332',
)
SINK = (
    '2223131444443304131444444332',
    '2010314111042344443331444334',
    '023444444444411312121344444444124124410144444444332',
)
LAUNCH = '30333000033303303303333000330333033033303333000300333300330000330030000333303300003303330033330033033303003333030003333000300033330300333300003303333003333030003333030333033033330300333300030003333'
LAND = '3003333003000333300300003330033000333303000333300003000333300030330330003330330303333003003333000300033330030003333000300033330030000333300003000033330303333033303303003033330033300033003'
PRE = '0000111222'
POST = '001122'

EXAMPLE = (Op(1, 0, 0, 1), Op(0, 1, 0, 2), Op(1, 1, 0, 3))
TARGETS = ('44', '04', '14')


def deploy(indices):
    return ''.join(spell(0, PACKETS[i]) for i in map(int, indices))


def suffixes(code):
    if len(code) != 3:
        raise ValueError('supply three affine instructions')
    width = max(len(p)+len(d.clock()) for p, d in zip(ENTER, code))
    return [d.clock().ljust(width-len(p), '1')+GROW for p, d in zip(ENTER, code)]


class Trio(Ages):
    def __init__(self):
        super().__init__()
        base = [self.text(spell(0, w)) for w in PACKETS]

        def emit(indices):
            return self.pool.join(*(base[i] for i in map(int, indices)))

        self.first = len(self.items)
        self.items.extend([[emit(w) for w in lane] for lane in SINGLE])
        self.left = self.pool.pair(self.text(LAUNCH), emit(PRE))
        self.right = self.pool.pair(emit(POST), self.text(LAND))

    def units(self, n):
        return self.repeat(self.text(UNIT), n)

    def program(self, code, targets):
        if len(targets) != 3:
            raise ValueError('supply one continuation per input digit')
        arms = []
        suffix = suffixes(code)
        for i, s in enumerate(suffix):
            v = self.pool.pair(self.units(code[i].add), targets[i])
            node = self.convert(SOURCE[i]+s, SINK[i]+s+'0', v)
            arms.append(self.sub(node, self.first+i))
        return self.pool.join(self.left, *arms, self.right), len(ENTER[0])+len(suffix[0])


class Report(NamedTuple):
    initial: int
    result: int
    marker: str
    sweeps: int
    bits: int
    commands: int
    peak_nodes: int


def replay(count, code=EXAMPLE):
    n, r = divmod(count, 5)
    if n < 0 or r not in DIGITS:
        raise ValueError('low digit must be 1, 3 or 4')
    machine = Trio()
    program, sweeps = machine.program(code, tuple(map(machine.text, TARGETS)))
    raw, node = machine.install_node(machine.pool.pair(machine.units(count), program))
    bits, t, peak, raw, node = execute(raw, node, sweeps)
    i = DIGITS.index(r)
    y = code[i].evaluate(n)
    if not matches(raw, node, t, ((UNIT, y), (TARGETS[i], 1)), cursor=0):
        raise AssertionError('unexpected source output or cursor')
    return Report(count, y, TARGETS[i], sweeps, bits, t, peak)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--count', type=int, default=29)
    print(replay(parser.parse_args().count))


if __name__ == '__main__':
    main()
