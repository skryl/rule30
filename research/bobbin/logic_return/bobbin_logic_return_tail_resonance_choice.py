"""Dispatch from one live register into another, or merge the two counts."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_index import binary_encoder
from research.bobbin.logic_return.bobbin_logic_return_program import Compiler
from research.bobbin.logic_return.bobbin_logic_return_race import read
from research.bobbin.logic_return.bobbin_logic_return_subst import block
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_latch import write
from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_select import digits
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_launch import (
    START, FINISH, HOOK, TRIGGER, CURSOR, delay, encode, partial,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan

PACKETS = (
    encode('2000112222021121222202222'),
    encode('22141114431112010300022303310001'),
    encode('24000222003233020100310223221'),
    encode('2011222202112122220002222'),
    encode('20002111124400100420002440001'),
)
ADAPTER = write(2, 1, START)


class Report(NamedTuple):
    bits: int
    pin: int
    commands: int
    next_selector: int | None
    state: State


def installation(arms, merge, offset, bit, n, m):
    delay(bit)
    if min(offset, n, m) < 0:
        raise ValueError('expected nonnegative offset and register lengths')
    control = write(4, 2, HOOK+block(arms)+'3'*offset)
    c = Compiler()
    bank = c.text(block((control, merge)))
    return layout(c, bank, bit, n, m)


def layout(c, bank, bit, n, m):
    pivot = c.text(''.join(PACKETS[d] for d in digits(ADAPTER)))
    parts = c.pool.join(c.text(START), c.pool.copies(c.text('2'), n), pivot,
                        c.pool.copies(c.text('2'), m), c.text(FINISH))
    raw, _, fill = binary_encoder(c.pool)
    left = raw.join(fill(bank), raw.literal('000'))
    root = raw.chain((left, raw.literal(str(int(bit))+'0'), fill(parts), raw.literal('0000')))
    return raw, root, raw.length[left]


def replay(arms, merge, offset, bit, n, m):
    raw, root, pin = installation(arms, merge, offset, bit, n, m)
    bits = raw.length[root]
    elapsed = 0

    def advance(k):
        nonlocal raw, root, elapsed
        for _ in range(k):
            size = raw.length[root]
            raw, root = raw.sweep(root, elapsed % 5)
            elapsed += size

    advance(delay(bit))
    live = None
    if not bit:
        advance(1)
        raw, root = partial(raw, root, elapsed % 5, 10*len(HOOK))
        elapsed += 10*len(HOOK)
        advance(1)
        # Observe the new cursor only to locate the output. Every source
        # command still consumes one bit with the ordinary cyclic rule.
        live = (elapsed+raw.length[root]-3) % 5
        if live > 1:
            raise ValueError('second selector has an unsupported residue')
        advance(delay(live)-1)
    return Report(bits, pin, elapsed, live, read(raw, root, elapsed))


PREPARE = write(2, 4, TRIGGER)


def substitute(c, node, table):
    @cache
    def visit(j):
        w = c.pool.nodes[j]
        if isinstance(w, tuple):
            return c.pool.pair(visit(w[0]), visit(w[1]))
        return c.pool.join(*(table[int(i)] for i in w))

    return visit(node)


def table_input(programs, offset, second, n, m):
    """A shared representation of the literal input to Port.call."""
    if len(programs) != 2 or any(len(p) != 2 for p in programs) or len(second) != 2:
        raise ValueError('two rows, two columns and two offsets are required')
    if min(offset, *second, n, m) < 0:
        raise ValueError('nonnegative counts and offsets required')
    c = Compiler()

    def map_digits(node, fn):
        return substitute(c, node, tuple(c.text(fn(str(i))) for i in range(5)))

    def place(p, q, node):
        return c.pool.pair(map_digits(node, lambda a: write(p, p, a)), c.text('3'*((q-p) % 5)))

    def blocks(left, right):
        return c.pool.pair(map_digits(left, lambda a: block((a, ''))),
                           map_digits(right, lambda a: block(('', a))))

    arms = []
    for i, targets in enumerate(programs):
        panel = blocks(*(c.text(write(0, *scan(0, tape))) for tape in targets))
        suffix = c.pool.join(c.text(PREPARE), panel, c.pool.copies(c.text('3'), second[i]))
        arms.append(place(CURSOR[i], 2, suffix))
    word = c.pool.join(c.text(HOOK), blocks(*arms), c.pool.copies(c.text('3'), offset))
    bank = blocks(place(4, 2, word), 0)
    return layout(c, bank, 0, n, m)


def table(programs, offset, second, n, m):
    """Run both generated branches. No input residue is consulted by the runner."""
    raw, root, _ = table_input(programs, offset, second, n, m)
    bits = raw.length[root]
    elapsed = 0
    positions = []
    sweeps = 8
    for hook in (HOOK, PREPARE):
        for _ in range(sweeps+1):
            size = raw.length[root]
            raw, root = raw.sweep(root, elapsed % 5)
            elapsed += size
        raw, root = partial(raw, root, elapsed % 5, 10*len(hook))
        elapsed += 10*len(hook)
        size = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += size
        pin = (elapsed+raw.length[root]-3) % 5
        if pin > 1:
            raise ValueError('unsupported live selector')
        positions.append(pin)
        sweeps = delay(pin)-1
    for _ in range(sweeps+2):
        size = raw.length[root]
        raw, root = raw.sweep(root, elapsed % 5)
        elapsed += size
    return bits, elapsed, tuple(positions), raw.bits(root)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bit', type=int, choices=(0, 1))
    parser.add_argument('n', type=int)
    parser.add_argument('m', type=int)
    parser.add_argument('--offset', type=int, default=0)
    parser.add_argument('--off', default='0')
    parser.add_argument('--on', default='4')
    parser.add_argument('--merge', default='')
    args = parser.parse_args()
    print(replay((args.off, args.on), args.merge, args.offset, args.bit, args.n, args.m))


if __name__ == '__main__':
    main()
