"""Run the Wings register writers and a selected continuation on the same queue.

Both continuations and a finite clock are installed before the two
counter values. The runner rejects inputs outside the two-address
promise. Only the binary queue and command phase drive execution.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan

from .bobbin_logic_return import sweep
from .bobbin_logic_return_adder import Adder
from .bobbin_logic_return_calls import execute, word
from .bobbin_logic_return_index import binary_encoder
from .bobbin_logic_return_wings import A, B, C, D, EXIT, H, values

ADDRESSES = ((3, 0), (1, 3))
SIGNAL = ('11134', '40101')
CLEAR = ('114433002303024112310220100', '044000243211422324411043300')
REST = ('1413411201243423024141201030', '4001433410233434303401112214')
PACKETS = (
    (
        '33111100100001000033111433311110121110003303',
        '33111101331110403331001111210001110003300003',
        '33111101331040031133110001200334004333100003303',
        '33111101133101101133001000222000300100003303',
        '33111100100210033114332203011110100003300003',
    ),
    (
        '331111011000331114011140000143331110003303',
        '3310011001110033111400333100011140100003303',
        '331140101100003311143331110003303',
        '013310000331140043331110003300003',
        '3311110110003314000400143331110003303',
    ),
)


class Choice(Adder):
    def __init__(self):
        super().__init__()
        self.items = [[self.text(v) for v in row] for row in PACKETS]

    def program(self, k, false, true):
        """Construct the program once, before either count is known."""
        if k < 0:
            raise ValueError('negative clock')
        arms = []
        for b, target in enumerate((false, true)):
            p, w = scan(0, word(target))
            command = self.convert(REST[b], CLEAR[b]+str(p), self.text(w))
            arms.append(self.sub(command, b))
        return self.convert(H*k+'1221', EXIT*k+'2213', self.pool.join(*arms))

    def install(self, program, m, n):
        if min(m, n) < 0:
            raise ValueError('negative counter')
        p = self.pool
        registers = p.join(self.text(A), p.copies(p.leaf('1'), m), self.text(B),
                           self.text(C), p.copies(p.leaf('2'), n), self.text(D))
        raw, _, encode = binary_encoder(p)
        return raw, raw.join(encode(p.pair(registers, program)), raw.literal('0'))


class Result(NamedTuple):
    address: tuple[int, int]
    branch: int
    length: int
    commands: int
    sweeps: int
    phase: int
    queue: str


def run(k, m, n, false='', true='10000'):
    machine = Choice()
    program = machine.program(k, false, true)
    raw, node = machine.install(program, m, n)
    address = tuple(z % 5 for z in values(k, m, n))
    if address not in ADDRESSES:
        raise ValueError(f'address {address} outside {ADDRESSES}')
    # This includes the selected target's first complete sweep.
    count = 6*k+38
    length, t, _, raw, node = execute(raw, node, count)
    b = ADDRESSES.index(address)
    cursor, queue = sweep(0, (false, true)[b])
    if t % 5 != cursor % 5 or raw.length[node] != len(queue) or raw.bits(node) != queue:
        raise AssertionError('continuation mismatch')
    return Result(address, b, length, t, count, t % 5, queue)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, help='full register periods')
    parser.add_argument('m', type=int, help='first count')
    parser.add_argument('n', type=int, help='second count')
    parser.add_argument('--false', default='', help='continuation for (3,0)')
    parser.add_argument('--true', default='10000', help='continuation for (1,3)')
    args = parser.parse_args()
    print(run(args.k, args.m, args.n, args.false, args.true))


if __name__ == '__main__':
    main()
