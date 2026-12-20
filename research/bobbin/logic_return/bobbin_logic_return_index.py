"""Select any source FIFO by a single pulse on a recurring five-rule page."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return import CELL, SLOTS, SWAP
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan

# Deliberately more than five choices. A different order, size and
# cursor are possible for every successor, including the empty one.
EXAMPLE = (State(1, ()), State(0, (1, 2)), State(4, (0,)),
           State(3, (1, 2, 3, 4)), State(0, (4, 3)), State(2, (1, 0, 4)))


class Report(NamedTuple):
    width: int
    offset: int
    commands: int
    sweeps: int
    state: State


def decoder(pool, rows, n):
    @cache
    def control(size, shift):
        if size == 0:
            return pool.branch(1, 3, rows[shift], rows[shift+1])
        return pool.branch(1, 3, (0, control(size-1, shift)),
                           (0, control(size-1, shift+1)))

    return control(n, 0)


def steerer(pool):
    @cache
    def encode(node, phase, kind):
        """Kind 0 emits a key, 1 and 2 use long banks, 3 and 4 use single letters."""
        data = pool.nodes[node]
        if isinstance(data, tuple):
            p, left = encode(data[0], phase, kind)
            q, right = encode(data[1], p, kind)
            return q, pool.pair(left, right)
        terms = []
        for d in data:
            q = (int(d)-1) % 5
            terms.extend([cards[kind][0]]*((q-phase) % 5))
            terms.append(cards[kind][1])
            phase = q
        return phase, pool.join(*terms)

    def key(node, kind, start=1, finish=1):
        p, a = encode(node, start, kind)
        return pool.pair(a, pool.copies(cards[kind][0], (finish-p) % 5))

    cards = tuple(tuple(pool.leaf(s) for s in row) for row in (
        ('3', '2'), CELL, tuple(w.translate(SWAP) for w in CELL),
        ('1', '2'), ('2', '1')))

    return key


def packets(pool):
    key = steerer(pool)

    def packet(left, right):
        return pool.pair(key(key(right, 0), 1), key(left, 2))

    return packet


def compile_page(menu):
    """Each node labels a word of high residues. No address is used here."""
    if not menu:
        raise ValueError('at least one destination is needed')
    pool = Pool()
    rows = []
    for p, w in menu:
        if p not in range(5) or any(i not in range(5) for i in w):
            raise ValueError('a destination needs residues in the range 0 to 4')
        rows.append((p, pool.leaf(''.join(map(str, w)))))
    n = len(rows)-1

    packet = packets(pool)

    # There are n data segments, in reverse field order. The initial
    # decoder consumes n zero/one choices after an implicit leading zero.
    pieces = [packet(decoder(pool, rows+[rows[-1]], n), 0)]
    for i in reversed(range(n)):
        pieces.append(packet(pool.node(i, (1,)*(2 << i)), pool.node(i, (0,)*(2 << i))))
    return pool, pieces


def binary_encoder(pool):
    raw = Binary()
    slots = [raw.literal(w) for w in SLOTS]

    @cache
    def fill(node):
        x = pool.nodes[node]
        if isinstance(x, tuple):
            return raw.join(fill(x[0]), fill(x[1]))
        return raw.chain(slots[int(i)] for i in x)

    return raw, slots, fill


def assemble(pool, pieces, index=None, turns=None):
    """Pass no index for the waiting page. A delay inserts a signal word."""
    if index is not None and not 0 <= index < len(pieces):
        raise ValueError('invalid port')
    if turns is not None and (turns < 0 or index is None):
        raise ValueError('a generated pulse needs a port and a nonnegative delay')
    raw, slots, fill = binary_encoder(pool)
    no_pulse = raw.literal(SLOTS[0]*5)
    pulse = raw.literal(SLOTS[0]*4+'10010')
    if turns is not None:
        signal = slots[3]
        for _ in range(2*turns):
            signal = raw.chain((signal, signal, signal, slots[0], signal, signal))
        pulse = raw.join(no_pulse, signal)
    out = []
    for i, piece in enumerate(pieces):
        out.extend((fill(piece), pulse if i == index else no_pulse))
    return raw, raw.chain(out)


def location(pool, pieces, index):
    """One-based distance from the rear, independent of the program table."""
    if not 0 <= index < len(pieces):
        raise ValueError('invalid port')
    return 2 + sum(5*(pool.length[j]+5) for j in pieces[index+1:])


def replay(pool, pieces, index, turns=None):
    raw, node = assemble(pool, pieces, index, turns)
    size = raw.length[node]
    count = 7 + 5*len(pieces) + 2*(turns or 0)
    t = 0
    for _ in range(count):
        width = raw.length[node]
        raw, node = raw.sweep(node, t % 5)
        t += width
    return Report(size, location(pool, pieces, index), t, count, scan(t, raw.bits(node)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--returns', type=int)
    args = parser.parse_args()
    pool, pieces = compile_page(EXAMPLE)
    for i, target in enumerate(EXAMPLE):
        report = replay(pool, pieces, i, args.returns)
        if report.state != target:
            raise AssertionError('incorrect decoded queue')
        print(i, report)


if __name__ == '__main__':
    main()
