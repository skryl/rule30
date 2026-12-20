"""Append a binary continuation to the untouched two-stack comparator."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror import EAST, install
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import TABLE, scan


def packet(p, d):
    k = (int(d)-1-p) % 5
    return '3'*k+'2'+'3'*(5-k)


def guard(program):
    q, digits = scan(0, program)
    ready = ''.join(packet(4, d) for d in digits)+'3'*((q+1) % 5)
    return ''.join(packet(2, d) for d in ready)


def extra(raw, length, program):
    """Append after the original right operand, which ends at phase two."""
    if length < 0:
        raise ValueError('negative operand length')
    row = {d: raw.literal(SLOTS[(int(d)+3) % 5]) for d in EAST}
    for _ in range(2*length+1):
        row = {d: raw.chain(row[k] for k in word) for d, word in EAST.items()}
    return raw.chain(row[d] for d in guard(program))


def decision(x, y):
    """Only used to locate the verification checkpoint."""
    for i, (a, b) in enumerate(zip(x, y)):
        if a != b:
            return 4*i+4
    return 4*min(len(x), len(y))+(4 if x == y else 2)


def letters(raw, node, phase):
    """High-bit residues present on a compressed tape."""
    @cache
    def visit(k, p):
        if k < 3:
            return frozenset([p]) if k == 2 else frozenset()
        u, v = raw.nodes[k]
        return visit(u, p) | visit(v, (p+raw.length[u]) % 5)
    result = visit(node, phase)
    visit.cache_clear()
    del visit
    return result


class Report(NamedTuple):
    outcome: str
    initial_bits: int
    extra_bits: int
    sweeps: int
    commands: int
    phase: int
    program_line: str | None


def replay(x, y, program):
    raw, prefix = install(x, y)
    suffix = extra(raw, len(y), program)
    node = raw.join(prefix, suffix)
    bits, added = raw.length[node], raw.length[suffix]
    elapsed = 0
    sweeps = decision(x, y)
    for _ in range(sweeps):
        size = raw.length[node]
        raw, node = raw.sweep(node, elapsed % 5)
        elapsed += size
    if x != y:
        positions = letters(raw, node, elapsed % 5)
        cursor = (elapsed+raw.length[node]) % 5
        if 2 not in positions or 3 in positions:
            raise AssertionError('missing marker or active phase shift')
        if cursor == 0 and 4 not in positions:
            outcome = 'cycle'
        elif cursor == 4:
            outcome = 'grow'
        else:
            raise AssertionError('unexpected mismatch state')
        if (outcome == 'cycle') != (x < y):
            raise AssertionError('wrong mismatch branch')
        return Report(outcome, bits, added, sweeps, elapsed, elapsed % 5, None)
    size = raw.length[node]
    raw, node = raw.sweep(node, elapsed % 5)
    elapsed += size
    phase = elapsed % 5
    q, digits = scan(0, program)
    expected = ''.join(TABLE[d] for d in digits)
    if phase != q or raw.length[node] != len(expected) or raw.bits(node) != expected:
        raise AssertionError('binary runs did not meet exactly')
    return Report('launch', bits, added, sweeps+1, elapsed, phase, expected)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('left')
    parser.add_argument('right')
    parser.add_argument('program')
    args = parser.parse_args()
    print(replay(args.left, args.right, args.program))


if __name__ == '__main__':
    main()
