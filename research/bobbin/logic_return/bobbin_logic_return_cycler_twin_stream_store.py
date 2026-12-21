"""Delayed live tests without an exponential tree of static texts.

The three required inputs are the original seed, an initial bit stream
and a list of residue test addresses. No current or future calculated
bank or branch is supplied to the binary source.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream import (
    COLLAPSE, bank, digits, update,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream_tree import (
    Labels, LEFT, RIGHT,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import control, convert
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan

IDLE = ('004010', '401000')
READ = ('000010', '401010')
PATH = ('044301', '443010')
OPEN = '31033000033'
CLOSE = '31000033000033'
FRONT = '342222122221112100322200121122030033'
BACK = '31012111431003334311000313031110111103111433000012200300033'
END = '3434033134434004000331203311033012200300033'


def pack(dag, node):
    """Encode the next text in the two stationary labels."""
    @cache
    def step(d, p):
        q = (d-1) % 5
        return dag.literal('1'*((q-p) % 5)+'2'), q

    root, stop = dag.transform(node, step)
    return dag.join(root, dag.literal('1'*(-stop % 5)))


def compile_fields(addresses):
    dag = Labels()
    seq = digits(addresses)
    if set(seq)-set(range(5)):
        raise ValueError('invalid test address')

    @cache
    def side(n, out):
        return dag.literal(control((0,)*n, out))

    def cover(n, node):
        return dag.chain((side(n, False), dag.deposit(n, node), side(n, True)))

    enter = cover(68, dag.literal(OPEN))
    leave = cover(68, dag.literal(CLOSE))
    front = cover(68, dag.literal(FRONT))
    back = cover(68, dag.literal(BACK))
    end = cover(67, dag.literal(END))

    @cache
    def timer(n, node):
        if not n:
            return node
        k = (n-1)//2
        return dag.chain((timer(k, enter), pack(dag, timer(n-1-k, node)), timer(k, leave)))

    @cache
    def retained(n):
        if not n:
            return (None,)
        return (timer(n-1, front), *retained(n-1), timer(n-1, back))

    @cache
    def bridge(a, b):
        return dag.literal(convert(a, b, ()))

    quiet = (0,)*64
    drop = (0,)+digits(COLLAPSE)
    train = (bridge(quiet, drop), None, bridge(drop, quiet))
    l = cover(64, dag.lift('0000', '0014', dag.literal(LEFT)))
    r = cover(64, dag.lift('001', '000', dag.literal(RIGHT)))
    items = list(retained(len(seq)))
    # The empty agenda has its own delayed wrapper during the input stream.
    items.append(0)
    for n in reversed(range(len(seq))):
        a = seq[n]
        marker = dag.literal('3'*(4-a)+'00000'+'3'*(a+1))
        fields = (front, l, *train, cover(64, marker), *(train*4), r, end)
        for x in fields:
            if x is None:
                items.extend(retained(n))
            else:
                items.append(timer(n, x))

    timer.cache_clear()
    retained.cache_clear()
    del timer, retained
    return dag, tuple(items)


def build(v, w, addresses):
    dag, fields = compile_fields(addresses)
    if fields.count(None) != 1+5*len(addresses):
        raise AssertionError('wrong stock of initial seeds')
    return dag.encode(v, w, fields)


def decisions(x, y, addresses):
    result = ''
    for a in digits(addresses):
        s = (x+y) % 5
        b = int(s != a)
        x, y = (y, s) if b else (s, x)
        result += str(b)
    return result


def expected(v, w, addresses):
    u = update(v, w)
    trace = decisions(u.count('0') % 5, u.count('1') % 5, addresses)
    runs = []
    for a, b in zip(addresses, trace):
        if int(b) != int(len(u) % 5 != int(a)):
            raise AssertionError('wrong projected residue')
        runs.append((len(u), int(a), int(b)))
        u = update(''.join('1' if i == '0' else '0' for i in u), b)
    return tuple(runs), u


class Replay(NamedTuple):
    initial_bits: int
    tests: tuple
    result: str
    sweeps: int
    commands: int
    peak_nodes: int


def replay(v, w, addresses):
    raw, node = build(v, w, addresses)
    size, peak = raw.length[node], len(raw.nodes)
    sweeps = 5*len(w)+74*len(addresses)
    consumed = 0
    for _ in range(sweeps):
        n = raw.length[node]
        raw, node = raw.sweep(node, consumed % 5)
        consumed += n
        peak = max(peak, len(raw.nodes))

    tests, answer = expected(v, w, addresses)
    if scan(consumed, raw.bits(node)) != State(0, bank(answer)):
        raise AssertionError('wrong final bank')
    return Replay(size, tests, answer, sweeps, consumed, peak)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bits')
    parser.add_argument('addresses')
    parser.add_argument('--bank', default='01')
    args = parser.parse_args()
    print(replay(args.bank, args.bits, args.addresses))
