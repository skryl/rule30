"""Produce a successor stream from a live bank in one binary queue.

The compiler never evaluates the branch. A DAG shares repeated *literal*
binary words, including the original bank and the fields for every bit.
Binary.sweep applies exactly one of the five raw appendants at each high.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import (
    AFTER, BEFORE, ROUTE, SHIFT, Binary, columns,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream import (
    COLLAPSE, FIRST, LAST, PHASES, bank, check, digits, pin, slots, update,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert, deposit
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan

ENTER = (4,)*31+(4, 3, 3, 3)
BRIDGE = tuple(convert((4,)*5, digits(p), ()) for p in PHASES)
CHOICE = ('0', '1', '0', '1', '1')


def answer(w):
    """The high labels of the second stream program, without its bank."""
    word = deposit(5*len(w), ())
    for j, b in reversed(list(enumerate(check(w)))):
        word = deposit(5*j, digits(FIRST[b]))+word+deposit(5*j, digits(LAST[b]))
    return State(0, word)


def build(v, w, choices=CHOICE):
    """Parallel.input (reuse [] choices) v w. No live counts in this code."""
    raw = Binary()
    marks = tuple(raw.literal(slots([i])) for i in range(5))
    seed = raw.literal(slots(bank(v)))
    left = raw.chain(raw.literal(pin(5*j, FIRST, b)) for j, b in enumerate(check(w)))

    def ends(fields):
        return raw.chain(raw.literal(pin(5*j, fields, b))
                         for j, b in reversed(list(enumerate(check(w)))))

    right = ends(BRIDGE)

    @cache
    def block(d):
        return raw.chain(marks[i] for i in d)

    def encode(u):
        data = deposit(5*len(w), u)
        return raw.chain(block(data[k:k+16]) for k in range(0, len(data), 16))

    def buffer(u):
        return raw.chain((left, encode(u), right))

    def wrapped(path):
        return raw.chain((buffer(convert((4,)*63, path, ())), seed,
                          buffer(convert(path, (4,)*63, ()))))

    pulse = wrapped(digits(COLLAPSE))
    live = wrapped((0,)*63)

    @cache
    def literal(u):
        return buffer(deposit(63, u))

    @cache
    def front(path, word):
        return literal(convert((4,)*len(path), path, word))

    @cache
    def rear(path, word):
        return literal(convert(path, (4,)*len(path), word))

    @cache
    def address(i, r):
        return raw.chain((
            front(ROUTE, SHIFT*r), pulse,
            literal((3,)*(4-i)+(0,)*25+(3,)*(i+1)),
            pulse, pulse, pulse, pulse, rear(ROUTE, SHIFT*(5-r)),
        ))

    @cache
    def column(values):
        return raw.chain([front(BEFORE, ())]+[address(i, r) for i, r in enumerate(values)]
                         +[rear(AFTER, ())])

    @cache
    def constant(u):
        return literal(deposit(31, u))

    parts = [
        buffer(convert((0,)+(4,)*62, (4,)*63, ())),
        literal(convert(ENTER, (0,)*35, ())), live,
        literal(convert((0,)*35, ENTER, ())),
        constant((3,)*4),
    ]
    for j, values in enumerate(columns(tuple(map(answer, choices)))):
        if j % 2 == 0:
            parts.append(constant((1, 1, 1)))
        parts.append(column(values))
    parts.extend((literal(()), left, encode(()), ends(LAST)))
    return raw, raw.chain(parts)


class Replay(NamedTuple):
    initial_bits: int
    intermediate: str
    selected: str
    result: str
    sweeps: int
    commands: int
    peak_nodes: int


def replay(v, w, choices=CHOICE):
    machine, node = build(v, w, choices)
    size = machine.length[node]
    peak = len(machine.nodes)
    consumed = 0
    base = 5*len(w)+98
    # Check every candidate duration, without changing the queue.
    branches = {5*len(z) for z in choices}
    observations = {}
    for t in range(1, base+max(branches)+1):
        length = machine.length[node]
        machine, node = machine.sweep(node, consumed % 5)
        consumed += length
        peak = max(peak, len(machine.nodes))
        if t == base or t-base in branches:
            observations[t-base] = (consumed, scan(consumed, machine.bits(node)))

    u = update(v, w)
    z = choices[len(u) % 5]
    if observations[0][1] != State(0, bank(u)+answer(z).ones):
        raise AssertionError('wrong selected stream')
    y = update(u, z)
    commands, observed = observations[5*len(z)]
    if observed != State(0, bank(y)):
        raise AssertionError('wrong second bank')
    return Replay(size, u, z, y, base+5*len(z), commands, peak)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bits')
    parser.add_argument('--bank', default='01')
    args = parser.parse_args()
    print(replay(args.bank, args.bits))
