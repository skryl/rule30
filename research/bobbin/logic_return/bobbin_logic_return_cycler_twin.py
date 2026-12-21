"""Local checks and an individual transition replay for the two-stack source.

The replay installs the paths of one designated low digit. It does not
materialize the enormous common all-input controller whose existence
is proved in BobbinLogicReturnCyclerTwinHalt.lean.
"""
from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State

from .bobbin_logic_return_cycler_merge import route
from .bobbin_logic_return_cycler_relay import block
from .bobbin_logic_return_fold import sweep
from .bobbin_logic_return_index import binary_encoder
from .bobbin_logic_return_program import Compiler
from .bobbin_logic_return_race import read
from .bobbin_logic_return_tail import JUMP

UNIT = '303'
ROOT = '2323434'
RENEW = '33433'
RESTORE = '3'+'4'*10+'333'
WEST = ('402', '42', '44'+RESTORE, '410')
EAST = ('42', '1', '3'+RESTORE, '00')
BASE = (
    '40140433444113444104444444410144444444412',
    '42421101044144444124444444413144444444334',
    '44110121344102444104444444410144444444412',
    '41210430444113444104444444410144444444412',
    '43043111144100444134444444411144444444332',
)
REPLY = (
    '40140433444113444104444444410144444444412',
    '12421101144144444124444444413144444444334',
    '34120333344102444104444444410144444444412',
    '01321101044144444124444444413144444444413',
    '23110121344102444104444444410144444444333',
)


class Op(NamedTuple):
    scale: int
    add: int
    show: bool


class Control(NamedTuple):
    front: str
    mid: str
    last: str


class Replay(NamedTuple):
    bits: int
    sweeps: int
    commands: int
    sample: bool
    final: State


def factor(a):
    if a < 0:
        raise ValueError('expected a nonnegative coefficient')
    if a == 0:
        return JUMP+'20'
    if a == 1:
        return ''
    if a == 625:
        return JUMP*4
    return '4'+route(a-2)+'2'


def paths(left, r, op):
    """Three entering and exiting histories in west-to-east order."""
    if r not in range(4) or op.add < 0:
        raise ValueError('expected digit 0..3 and nonnegative addend')
    v = factor(op.scale)
    tell = '00' if op.show else '11'
    marker = WEST[r].ljust(41, '1') + tell + '1'*(5+len(v))
    passive = (EAST if left else WEST)[r].ljust(41, '1') + tell + '1'*len(v) + RENEW
    active = BASE[r] + tell + '11111' + v
    result = REPLY[r] + tell + '11111' + v
    final = marker[1:]+'4'
    if left:
        return ((marker, active), (result, passive), (passive, final))
    return ((marker, passive), (passive, active), (result, final))


def control_word(left, c, n, y):
    first, second = UNIT*n, '2'*y
    if not left:
        first, second = second, first
    return c.front + first + c.mid + second + c.last


def checks(left, r, op, c, v):
    """Decide the joint one-sweep condition Twin.Check on explicit controls."""
    edges = paths(left, r, op)
    actual = [block(source, w) for (source, _), w in zip(edges, c)]
    if any(route_out != actual_out for (_, route_out), (actual_out, _) in zip(edges, actual)):
        return False
    residual = Control(*(w for _, w in actual))
    for x, y in product(range(2), repeat=2):
        a = control_word(not left, residual, y, op.scale*x)
        b = control_word(not left, v, y, op.scale*x+op.add)
        if sweep(0, a) != sweep(0, b):
            return False
    return True


def selected(left, r, op, x, y, v=Control('', '', '')):
    """Specialize to one input digit. The quotient and second register stay free."""
    if min(x, y) < 0:
        raise ValueError('expected nonnegative register sizes')
    c = Compiler()
    edges = paths(left, r, op)
    outputs = (v.front, '2'*(op.add if left else 0)+v.mid,
               '2'*(0 if left else op.add)+v.last)
    a, b, d = (c.convert(s, t, c.text(w)) for (s, t), w in zip(edges, outputs))
    first = c.pool.copies(c.text(UNIT), 25*x+r)
    second = c.pool.copies(c.text('2'), y)
    if not left:
        first, second = second, first
    body = c.pool.join(c.text('2'), a, first, b, second, d)
    raw, _, fill = binary_encoder(c.pool)
    node = raw.join(fill(body), raw.literal('0000'))
    return raw, node, len(edges[0][0])


def bit(raw, node, index):
    if index < 0 or index >= raw.length[node]:
        raise ValueError('no such binary source position')
    while node > 2:
        a, b = raw.nodes[node]
        if index < raw.length[a]:
            node = a
        else:
            node = b
            index -= raw.length[a]
    return node == 2


def replay(left, r, op, x, y, v=Control('', '', '')):
    """Apply only the five binary appendants once the initial queue is built."""
    raw, node, count = selected(left, r, op, x, y, v)
    bits = raw.length[node]
    elapsed = 0
    show = None
    for j in range(count):
        width = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += width
        if j == 42:
            show = bit(raw, node, 2)
    return Replay(bits, count, elapsed, show, read(raw, node, elapsed))


def constraints():
    """After the forced prefix in Front.drift, only its tail is unknown.

    The synthetic zero in each column makes tail_search.cpp test the
    same literal normalized word on both lanes, with no translation.
    """
    for name, left, a, labels in (('head', True, 625, (0, 2)), ('take', False, 1, (0, 1))):
        ins, outs = [], []
        for r in labels:
            marker, target = paths(left, r, Op(a, 0, False))[0]
            q, _ = block(marker[1:], ROOT)
            ins.append('0'+q)
            outs.append('0'+target[1:])
        yield ' '.join((name, *ins, *outs))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('digit', type=int, choices=range(4))
    parser.add_argument('quotient', type=int)
    parser.add_argument('passive', type=int)
    parser.add_argument('--east', action='store_true')
    parser.add_argument('--scale', type=int, default=1)
    parser.add_argument('--add', type=int, default=0)
    parser.add_argument('--show', action='store_true')
    a = parser.parse_args()
    op = Op(a.scale, a.add, a.show)
    print(replay(not a.east, a.digit, op, a.quotient, a.passive))


if __name__ == '__main__':
    main()
