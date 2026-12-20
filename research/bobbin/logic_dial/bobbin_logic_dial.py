"""A five-way branch with complete successor states.

The simulator works on a shared binary word, so even a billion-cell
installation does not require materializing a billion individual bits.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_reel.bobbin_logic_reel import (
    JOIN, JOIN_EXIT, PATH, digits, pair,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert, deposit
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, X, Y
from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import ROUTES
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import card

ISOLATE = digits("112324433023131114010")
MARKED = digits("121233013434341134030401034121123200222222")
EARLY = digits("13140011")
LATE = digits("03312303")
SHIFT = digits("0044040212111022111411000111211004021")
ROUTE = (0,) + ISOLATE
BEFORE = (4,)*22 + EARLY + (0,)
AFTER = (4,)*22 + LATE + (0,)

# The five successors differ in cursor, tape length, or both.
EXAMPLE = (State(3, ()), State(4, (4,)), State(0, (4,)),
           State(1, (4,)), State(2, (4, 0)))


class Binary:
    """A DAG of binary concatenations. Indices 0, 1, 2 are empty, low, high."""

    def __init__(self):
        self.nodes = [None, None, None]
        self.length = [0, 1, 1]
        self.ids = {}

    def join(self, left, right):
        if not left or not right:
            return left or right
        key = left, right
        found = self.ids.get(key)
        if found is None:
            found = self.ids[key] = len(self.nodes)
            self.nodes.append(key)
            self.length.append(self.length[left] + self.length[right])
        return found

    def chain(self, terms):
        layer = list(terms)
        while len(layer) > 1:
            layer = [self.join(x, y) for x, y in zip(layer[::2], layer[1::2])] + (
                layer[-1:] if len(layer) % 2 else [])
        return layer[0] if layer else 0

    def literal(self, bits):
        return self.chain(1 + int(b) for b in bits)

    def bits(self, root):
        if root < 3:
            return ("", "0", "1")[root]
        a, b = self.nodes[root]
        return self.bits(a) + self.bits(b)

    def sweep(self, root, phase):
        """Every old bit is popped once. Every old high emits its raw appendant."""
        out = Binary()
        rules = tuple(out.literal(rule) for rule in TABLE)

        @cache
        def emit(u, p):
            if u < 3:
                return rules[p] if u == 2 else 0
            a, b = self.nodes[u]
            return out.join(emit(a, p), emit(b, (p + self.length[a]) % 5))

        result = emit(root, phase)
        emit.cache_clear()
        # The recursive closure otherwise retains both generations
        # through its own cell until a cyclic garbage collection.
        del emit
        return out, result


def key(state):
    """Boolean program of an Exact.key entered at phase three."""
    q, data = state
    if not 0 <= q < 5 or any(d not in range(5) for d in data):
        raise ValueError("bad successor state")
    p, bits = 3, []
    for d in data:
        bits.extend([False] * ((d-1-p) % 5) + [True])
        p = (d-1) % 5
    return tuple(bits + [False] * ((q-p) % 5))


def columns(menu):
    if len(menu) != 5:
        raise ValueError("a menu needs five states")
    rows = tuple(map(key, menu))
    for k in range(sum(map(len, rows))):
        yield tuple(4 if k < len(row) and row[k] else 1 for row in rows)
        yield tuple(4 if k < len(row) and not row[k] else 1 for row in rows)


def build(rounds, left, right, menu=EXAMPLE, keep=None):
    """Compile the binary input. No sum, residue, or chosen state is computed."""
    if min(rounds, left, right) < 0:
        raise ValueError("expected nonnegative operands and round count")
    raw = Binary()
    cards = [raw.literal("".join(Y if b == "1" else X for b in card(i))) for i in range(5)]

    def encode(w):
        return raw.chain(cards[d] for d in w)

    sweeps = 6*rounds + 49
    steady = (4,) * sweeps
    pulse = raw.chain((
        encode(convert(steady, PATH*rounds + JOIN + (2,), ())),
        encode(pair(left, right)),
        encode(convert(PATH*rounds + JOIN_EXIT + (2,), steady, ())),
    ))

    @cache
    def literal(w):
        return encode(deposit(sweeps, w))

    @cache
    def front(path, word):
        return literal(convert((4,)*len(path), path, word))

    @cache
    def rear(path, word):
        return literal(convert(path, (4,)*len(path), word))

    @cache
    def pin(address, r):
        return raw.chain((
            front(ROUTE, SHIFT*r),
            pulse,
            literal((3,)*(4-address) + (0,)*25 + (3,)*(address+1)),
            pulse, pulse, pulse, pulse,
            rear(ROUTE, SHIFT*(5-r)),
        ))

    @cache
    def column(values):
        return raw.chain([front(BEFORE, ())] + [pin(i, r) for i, r in enumerate(values)]
                         + [rear(AFTER, ())])

    @cache
    def constant(w):
        return literal(deposit(31, w))

    items = [constant((3,)*4)]
    for j, values in enumerate(columns(menu)):
        if j % 2 == 0:
            items.append(constant((1, 1, 1)))
        items.append(column(values))
    items.append(literal(()))
    if keep is not None:
        if keep not in range(5) or any(s.write != 4 for s in menu):
            raise ValueError("retaining a live register requires phase-four prefixes")
        curve = (0,)*34 + (keep,)
        outgoing = (4,)*31 + (3, 3, 3, 4)
        items.extend((
            literal(convert(outgoing, curve, ())),
            encode(convert(steady, PATH*rounds + JOIN + (4,), ())),
            encode(pair(left, right)),
            encode(convert(PATH*rounds + JOIN_EXIT + (4,), steady, ())),
            literal(convert(curve, outgoing, ())),
        ))
    items.append(raw.literal(X*3 + "0"))
    return raw, raw.chain(items)


class Replay(NamedTuple):
    input_bits: int
    commands: int
    state: State
    largest_dag: int


def checkpoints(rounds, left, right, menu, keep, dates):
    raw, node = build(rounds, left, right, menu, keep)
    top = len(raw.nodes)
    size = raw.length[node]
    time = 0
    base = 2 + 6*rounds + 84
    for k in range(1, base + max(dates) + 1):
        width = raw.length[node]
        raw, node = raw.sweep(node, time % 5)
        time += width
        top = max(top, len(raw.nodes))
        if k-base in dates:
            if raw.length[node] > 1_000_000:
                raise AssertionError("unexpectedly large terminal tape")
            yield Replay(size, time, scan(time, raw.bits(node)), top)


def run(rounds, left, right, menu=EXAMPLE):
    return next(checkpoints(rounds, left, right, menu, None, (0,)))


def arithmetic(rounds, left, right):
    """Record both possible end dates without consulting an operand."""
    def arm(name, add):
        path = digits(ROUTES[name][0])
        return State(4, convert((4,) + path[:-1], path, add))

    menu = (arm("pop", ()),) + (arm("thrice", (4,)),)*4
    return tuple(checkpoints(rounds, left, right, menu, 4, (35, 38)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--left", type=int, default=0)
    parser.add_argument("--right", type=int, default=0)
    args = parser.parse_args()
    result = run(args.rounds, args.left, args.right)
    expected = EXAMPLE[(args.left + args.right + 6*args.rounds + 2) % 5]
    if result.state != expected:
        raise AssertionError((result.state, expected))
    print(result)


if __name__ == "__main__":
    main()
