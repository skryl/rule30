"""A one-way two-bit sweep and its simultaneous Rule 30 representation."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def sweep(word, c=1):
    """Read each old cell, send (a,h) and store the newly transmitted data."""
    a, h = c, 0
    out = []
    for x, y in word:
        a, h = y ^ (a & (1-x)), x ^ (a | h)
        out.append((h, a ^ h))
    return out


def undo(word, c=1):
    """The inverse requires only one preceding encoded cell."""
    a, h = c, 0
    out = []
    for x, y in word:
        out.append((x ^ (a | h), y ^ ((1-a) & x)))
        a, h = y ^ x, x
    return out


def simultaneous(word):
    """Cell i undergoes i inverse sweeps. The dummy inlet is irrelevant."""
    out = []
    for i in range(len(word)):
        out.append(word[i])
        word = undo(word, 0)
    return out


def install(word, c=1, west='0'):
    """One fixed inlet and two sites per logical cell, west from site -1."""
    bits = [c]
    for x, y in simultaneous(word):
        bits.extend((x, x ^ y))
    data = ''.join(map(str, reversed(bits)))
    return Row(data, -len(bits), left=west)


def read(bits):
    """Recover simultaneous (selector, decoded operand) pairs."""
    b = list(map(int, bits[::-1]))
    return b[0], [(b[i], b[i] ^ b[i+1]) for i in range(1, len(b), 2)]


def replay(row, c, initial, steps, backend='auto'):
    """Compare complete simultaneous prefixes and diagonal readings."""
    size = len(initial)
    if size < 1 or steps < 0:
        raise ValueError('a nonempty word and nonnegative duration are required')
    width = 2*size + 1
    windows = [(t, t-width, width) for t in range(steps+size)]
    engine, samples = sample(row, windows, backend)
    raw = []
    for t, bits in enumerate(samples):
        u, cells = read(bits)
        if u != c:
            raise AssertionError(('inlet', t, u, c))
        raw.append(cells)
    w = list(initial)
    for t in range(steps+1):
        if w != [raw[t+i][i] for i in range(size)]:
            raise AssertionError(('diagonal', t))
        if raw[t] != simultaneous(w):
            raise AssertionError(('simultaneous', t))
        w = sweep(w, c)
    return engine, raw[:steps+1]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--width', type=int, default=32)
    parser.add_argument('--steps', type=int, default=128)
    args = parser.parse_args()
    engine, rows = replay(Row('1', -1), 1, [(0, 0)]*args.width, args.steps)
    print(engine, len(rows), 'sweeps checked on', args.width, 'pairs')
    for k in range(1, args.steps+1):
        if k & (k-1) == 0:
            first = next((i for i, pair in enumerate(rows[k]) if pair != rows[0][i]), None)
            print('after', k, 'ticks, first changed pair', first)
