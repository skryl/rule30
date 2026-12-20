"""Two consecutive comparisons on independent binary fields of the Bobbin source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_race import (
    LEFT, RIGHT, lift, positions, program,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan

EVENT = '22223303232000'


def slots(raw):
    return {str(d): raw.literal(SLOTS[d]) for d in range(5)}


def put(raw, row, word):
    return raw.chain(row[d] for d in word)


def expand(raw, row, function):
    return {d: put(raw, row, function(d)) for d in row}


def timer(raw, row, depth):
    for _ in range(depth):
        row = expand(raw, row, lift)
    return row


def pulse(raw, row, depth, script):
    return put(raw, timer(raw, row, depth), lift(script)+'3')


def first(d):
    r = (int(d)+4) % 5
    return '0'*r+'2'+'0'*(5-r)


def second(d):
    r = (int(d)+2) % 5
    return '3'*r+'0'+'3'*(5-r)


def block(raw, k, bits):
    """The k field also supplies a fixed continuation. It never sees n, m or h."""
    outer = expand(raw, slots(raw), first)
    middle = expand(raw, outer, lift)
    inner = expand(raw, middle, second)
    data = timer(raw, inner, 2)
    memory = put(raw, data, ''.join('1111'+d for d in program(bits)))
    fresh = pulse(raw, data, 15*k+2, LEFT)
    return raw.chain([memory, fresh, put(raw, middle, '333'), put(raw, outer, '333')])


def install(k, n, m, h, bits=''):
    if min(k, n, m, h) < 0:
        raise ValueError('use nonnegative integers')
    raw = Binary()
    row = slots(raw)
    return raw, raw.chain([block(raw, k, bits), pulse(raw, row, 15*n+14, LEFT),
                           pulse(raw, row, 15*m+14, EVENT),
                           pulse(raw, row, 15*h+20, RIGHT), raw.literal('0000')])


class Report(NamedTuple):
    initial_bits: int
    commands: int
    sweeps: int
    history: str
    peak_nodes: int
    outcome: str


def replay(k, n, m, h, bits='', limit=None):
    """No comparison is used for the branch. Only the binary queue selects it."""
    raw, node = install(k, n, m, h, bits)
    initial = raw.length[node]
    elapsed = 0
    history = ''
    peak = len(raw.nodes)
    if limit is None:
        limit = 15*(k+n+m+h)+32
    for t in range(limit+1):
        p = (elapsed+raw.length[node]) % 5
        history += str(p)
        if not raw.length[node]:
            outcome = 'exhausted'
        else:
            _, alphabet = positions(raw, node, elapsed % 5, 0)
            if alphabet and ((p == 4 and 3 not in alphabet) or
                             (p == 0 and max(alphabet) <= 2) or
                             (p == 1 and alphabet == {2})):
                outcome = 'live'
            elif t == limit:
                outcome = 'unknown'
            else:
                size = raw.length[node]
                raw, node = raw.sweep(node, elapsed % 5)
                elapsed += size
                peak = max(peak, len(raw.nodes))
                continue
        return Report(initial, elapsed, t, history, peak, outcome)
    raise ValueError('negative replay limit')


def snapshot(k, n, m, h, bits):
    """Inspect the continuation at the nominal launch time. Restrict to small outputs."""
    raw, node = install(k, n, m, h, bits)
    elapsed = 0
    for _ in range(15*n+15*k+29):
        size = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size
    if raw.length[node] > 1000000:
        raise ValueError('the snapshot is too large to materialize')
    return scan(elapsed, raw.bits(node))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('k', type=int)
    parser.add_argument('h', type=int)
    parser.add_argument('--m', type=int)
    parser.add_argument('--continuation', default='')
    args = parser.parse_args()
    m = args.n if args.m is None else args.m
    print(replay(args.k, args.n, m, args.h, args.continuation))


if __name__ == '__main__':
    main()
