"""One count test per level of a finite binary tree.

Each live label survives in the carried bank, where the computed
decision bit performs one of two different updates. The branch also
selects its own next threshold or terminal text. After installation
the replay uses the five appendants on a shared binary word.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream import (
    COLLAPSE, FIRST, bank, check, digits, install, pin, slots, update,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_stream_repeat import BRIDGE
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import (
    bead, convert, guard, single,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan

CLOCK = ('0000044301', '0000443010')
LEFT = '34111001420000122220222000012111120331431143311141000'
RIGHT = '11133122000022333414311122000011112111443122030033'
PACKET = (
    (
        '3411100110003103311143424311411114203122000030033',
        '31012111400111142102200022200041010403122000030033',
        '31031100333411143112222010221101112111443122030033',
        '34310333441111243121202200022111443122030033',
        '341110011003133341141143111000014000142203122000030033',
    ),
    (
        '3411100142000022212222111000121110443122030033',
        '31012111400310233111013311100004001200043000030033',
        '341110014200002221222211100012111411211143122030033',
        '34100200011142102002211141111402001000312000030033',
        '31012111400310233431222111224310110401144322000030033',
    ),
)


class Labels:
    """A concatenation DAG over the five high residues."""

    def __init__(self):
        self.nodes = [None]*6
        self.length = [0]+[1]*5
        self.ids = {}

    join = Binary.join
    chain = Binary.chain

    def literal(self, w):
        return self.chain(1+int(d) for d in w)

    def transform(self, root, step, initial=0):
        @cache
        def walk(i, p):
            if i == 0:
                return 0, p
            if i <= 5:
                return step(i-1, p)
            a, b = self.nodes[i]
            x, p = walk(a, p)
            y, p = walk(b, p)
            return self.join(x, y), p

        result = walk(root, initial)
        walk.cache_clear()
        del walk
        return result

    def lift(self, a, b, root):
        @cache
        def step(d, p):
            q = (d-1) % 5
            return self.literal('3'*((q-p) % 5)+'2'), q

        for p, q in reversed(list(zip(a, b))):
            root, end = self.transform(root, step, int(p))
            root = self.join(root, self.literal('3'*((int(q)-end) % 5)))
        return root

    def deposit(self, k, root):
        if k % 2:
            @cache
            def first(d, p):
                return self.literal(single((d,))), p

            root, _ = self.transform(root, first)

        if k < 2:
            return root
        j = k//2-1
        marker, drift = bead(2*j)

        @cache
        def step(d, p):
            q = (d-2) % 5
            return self.literal((1,)*((q-p-drift) % 5)+(marker,)), q

        data, end = self.transform(root, step, 4)
        return self.chain((self.literal(guard(j, 2)), data,
                           self.literal((1,)*((4-end) % 5)), self.literal(guard(j, 3))))

    def panel(self, left, right):
        def arm(b, root):
            @cache
            def step(d, p):
                return self.literal(PACKET[b][d]), p

            return self.transform(root, step)[0]

        both = self.join(arm(0, left), arm(1, right))
        return self.lift('0000', '0000', both)

    def encode(self, v, w, terms):
        raw = Binary()
        marks = [0]+[raw.literal(slots([i])) for i in range(5)]

        @cache
        def expand(i):
            if i <= 5:
                return marks[i]
            a, b = self.nodes[i]
            return raw.join(expand(a), expand(b))

        seed = raw.literal(slots(bank(v)))
        left = raw.chain(raw.literal(pin(5*j, FIRST, b)) for j, b in enumerate(check(w)))
        right = raw.chain(raw.literal(pin(5*j, BRIDGE, b))
                          for j, b in reversed(list(enumerate(check(w)))))

        @cache
        def buffer(i):
            return raw.chain((left, expand(self.deposit(5*len(w), i)), right))

        body = raw.chain(seed if i is None else buffer(i) for i in terms)
        result = raw.join(body, raw.literal(install('', w)))
        expand.cache_clear()
        del expand
        return raw, result


class Ask(NamedTuple):
    address: int
    match: 'Ask | str'
    miss: 'Ask | str'


EXAMPLE = Ask(0, Ask(2, '0', '1'), Ask(1, '2', '3'))


def build(v, w, program):
    dag = Labels()
    flat = (4,)*63

    def bridge(p, q):
        return dag.literal(convert(p, q, ()))

    start = bridge((0,)+flat[1:], flat)
    finish = bridge(flat, flat[1:]+(0,))
    copy = (bridge(flat, (0,)*63), None, bridge((0,)*63, flat))
    pulse = (bridge(flat, digits(COLLAPSE)), None, bridge(digits(COLLAPSE), flat))
    left = dag.deposit(63, dag.lift('0000', '0014', dag.literal(LEFT)))
    right = dag.deposit(63, dag.lift('001', '000', dag.literal(RIGHT)))

    @cache
    def mix(a, b):
        return dag.deposit(63, dag.panel(a, b))

    @cache
    def prepare(t):
        if isinstance(t, str):
            if set(t)-set('01234'):
                raise ValueError('bad terminal text')
            return None, dag.literal(t)
        address, yes, no = t
        if address not in range(5):
            raise ValueError('bad threshold')
        l, r = prepare(yes), prepare(no)
        if len(l) != len(r):
            raise ValueError('all paths must have the same depth')
        fields = [start]
        for x, y in zip(l, r):
            if x is None:
                fields.extend(copy)
            else:
                fields.append(mix(x, y))
        marker = '3'*(4-address)+'00000'+'3'*(address+1)
        fields.extend((left, *pulse, dag.deposit(63, dag.literal(marker)),
                       *(pulse*4), right, finish))
        return tuple(fields)

    terms = prepare(program)
    prepare.cache_clear()
    del prepare
    return dag.encode(v, w, terms)


def depth(t):
    return 0 if isinstance(t, str) else 1+depth(t.match)


def expected(v, w, t):
    """Independent specification, used only after the binary replay."""
    u = update(v, w)
    steps = []
    while not isinstance(t, str):
        b = int(len(u) % 5 != t.address)
        steps.append((len(u), t.address, b))
        u = update(u, str(b))
        t = t.miss if b else t.match
    return tuple(steps), u, t


class Replay(NamedTuple):
    initial_bits: int
    tests: tuple
    result: str
    leaf: str
    sweeps: int
    commands: int
    peak_nodes: int


def replay(v, w, program=EXAMPLE):
    raw, node = build(v, w, program)
    size, peak = raw.length[node], len(raw.nodes)
    sweeps = 5*len(w)+73*depth(program)
    consumed = 0
    for _ in range(sweeps):
        n = raw.length[node]
        raw, node = raw.sweep(node, consumed % 5)
        consumed += n
        peak = max(peak, len(raw.nodes))

    steps, u, terminal = expected(v, w, program)
    if scan(consumed, raw.bits(node)) != State(0, bank(u)+digits(terminal)):
        raise AssertionError('wrong final bank or branch')
    return Replay(size, steps, u, terminal, sweeps, consumed, peak)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bits')
    parser.add_argument('--bank', default='01')
    args = parser.parse_args()
    print(replay(args.bank, args.bits))
