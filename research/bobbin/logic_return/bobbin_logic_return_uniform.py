"""Two online stages on a single repeated five-rule input block.

Synthesis works with finite phase actions. Replay only reads the resulting
literal binary word and uses the five original appendants, via a shared DAG.
The results are the third bits of the queues after sweeps five and eight.
"""
from argparse import ArgumentParser
from functools import cache, lru_cache
import sys
from typing import NamedTuple

import numpy as np

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send

PILOT = '012'*4
TILE = '0341'
FIRST = '0200002222'
SECOND = '4'*25+'3'+'4'*25+'3333'+'4'*100+'3'+'4'*100+'3333'
CYCLES = (TILE, '033144', '00434', '002344', '03', '13')


def profile(word, h):
    """All h entering phases, little-endian. Last output is a translation."""
    if h == 0:
        return (np.array([0], dtype=np.int32),
                np.array([word.count(3) % 5], dtype=np.int32))
    perm = np.empty(5**h, dtype=np.int32)
    delta = np.empty_like(perm)
    for i in range(5):
        p, child = send(i, word)
        q, d = profile(child, h-1)
        perm[i::5] = 5*q+p
        delta[i::5] = d
    return perm, delta


def then(a, b):
    return b[0][a[0]], (a[1]+b[1][a[0]]) % 5


@lru_cache(maxsize=1024)
def action(word, h):
    if len(word) == 1:
        return profile((int(word),), h)
    if not word:
        return profile((), h)
    k = len(word)//2
    return then(action(word[:k], h), action(word[k:], h))


def solve(matrix, rhs):
    """A rectangular linear solve over the field of five residues."""
    n, k = matrix.shape
    rows = np.column_stack((matrix, rhs)).astype(np.int16)
    pivots = []
    for i in range(k):
        j = len(pivots)
        nonzero = np.flatnonzero(rows[j:, i])
        if len(nonzero) == 0:
            continue
        r = nonzero[0]+j
        if r != j:
            rows[[r, j]] = rows[[j, r]]
        rows[j, i:] = rows[j, i:]*pow(int(rows[j, i]), -1, 5) % 5
        other = np.flatnonzero(rows[j+1:, i])+j+1
        rows[other, i:] = (rows[other, i:]-rows[other, i, None]*rows[j, i:]) % 5
        pivots.append(i)
        if len(pivots) == n:
            break
    if np.any(rows[len(pivots):, -1]):
        return None
    out = np.zeros(k, dtype=np.int32)
    for j in reversed(range(len(pivots))):
        out[pivots[j]] = (rows[j, -1]-rows[j, :k]@out) % 5
    if not np.array_equal(matrix@out % 5, rhs):
        raise AssertionError('incorrect mod-five solution')
    return out


@cache
def orbit(h, base, step):
    """A closed walk inserting one independently repeated correction at each stop."""
    order = 25 if h == 2 else 625
    seed, inc = action(base, h)
    unit = action('', h)
    if not np.array_equal(seed, unit[0]):
        raise AssertionError('correction modifies earlier coordinates')
    walk = unit
    op = action(step, h)
    rows = []
    for _ in range(order):
        rows.append(inc[walk[0]])
        walk = then(walk, op)
    if not all(np.array_equal(a, b) for a, b in zip(walk, unit)):
        raise AssertionError('walk does not return')
    return np.stack(rows, axis=1).astype(np.int16)


class Cycle(NamedTuple):
    base: str
    step: str
    counts: tuple[int, ...]

    def text(self):
        return ''.join(self.base*n+self.step for n in self.counts)


@cache
def pilot_offset(h, digits):
    w = tuple(map(int, PILOT))
    for _ in range(h):
        _, w = send(digits % 5, w)
        digits //= 5
    _, w = send(0, w)
    if not w:
        raise AssertionError('pilot disappeared')
    return w[0]


def run_phase(op, h):
    """Follow the autonomous phase path starting at write position zero."""
    z = 0
    for j in range(h):
        q = int(op[0][z])//(5**j) % 5
        z += q*5**(j+1)
    pre = z % (5**h)
    q = (q + int(op[1][pre])) % 5
    return z//5, (q+pilot_offset(h+1, z)) % 5


def signals(h, first=''):
    before, unit, after = (action(s, h) for s in (PILOT, TILE, first))
    x, y = [], []
    for _ in range(25 if h == 2 else 625):
        key, digit = run_phase(then(before, after), h)
        x.append(key)
        y.append(digit)
        before = then(before, unit)
    return np.array(x), np.array(y)


def balanced(h, keys, current, flags):
    """Output 1 or 4 for high, 2 or 0 for low. Both pairs differ by three."""
    ids = np.argsort(keys % (5**(h-1))*5 + keys//5**(h-1)).reshape(-1, 5)
    siblings = keys[ids]
    if not np.array_equal(siblings, siblings[:, :1]+5**(h-1)*np.arange(5)):
        raise AssertionError('incomplete sibling family')
    goals = 2-np.fromiter(map(int, flags), dtype=np.int32)
    delta = (goals-current)[ids]
    limit = (-2*delta.sum(axis=1)) % 5
    delta = (delta + 3*(np.arange(5) < limit[:, None])) % 5
    if np.any(delta.sum(axis=1) % 5):
        raise AssertionError('unbalanced increments')
    return siblings, delta


def controller(h, first, flags):
    n = 25 if h == 2 else 625
    if len(flags) != n or set(flags)-set('01'):
        raise ValueError(f'expected exactly {n} binary flags')
    keys, current = signals(h, first)
    if len(set(keys)) != n:
        raise AssertionError('population lost address information')
    index, delta = balanced(h, keys, current, flags)
    seed = FIRST if h == 2 else SECOND
    basis = []
    for step in CYCLES:
        basis.append(orbit(h, seed, step))
        mat = np.hstack([x[index[:, :4].ravel(), :] for x in basis])
        out = solve(mat, delta[:, :4].ravel())
        if out is None:
            continue
        result = []
        total = np.zeros(n, dtype=np.int32)
        for i, b in enumerate(basis):
            c = out[i*n:(i+1)*n]
            total += b[index.ravel(), :]@c
            result.append(Cycle(seed, CYCLES[i], tuple(map(int, c))))
        if not np.array_equal(total % 5, delta.ravel()):
            raise AssertionError('dependent coordinate was wrong')
        return tuple(result)
    raise AssertionError('the certified basis did not span this target')


def compile_program(first, second):
    """Two fixed tables. No input count is used in compilation."""
    early = controller(2, '', first)
    late = controller(5, ''.join(c.text() for c in early), second)
    return early+late


def load(code, count):
    if count < 0:
        raise ValueError('expected a nonnegative count')
    raw = Binary()

    def text(word):
        return raw.literal(''.join(SLOTS[int(c)] for c in word))

    unit = text(TILE)
    repeated = 0
    while count:
        if count % 2:
            repeated = raw.join(repeated, unit)
        unit = raw.join(unit, unit)
        count //= 2
    nodes = [text(PILOT), repeated]
    for cycle in code:
        seed, step = text(cycle.base), text(cycle.step)
        emit = [raw.chain([seed]*n+[step]) for n in range(5)]
        nodes.append(raw.chain(emit[n] for n in cycle.counts))
    return raw, raw.chain(nodes)


def third(raw, root):
    i = 2
    if raw.length[root] <= i:
        raise AssertionError('missing third cell')
    while root >= 3:
        a, b = raw.nodes[root]
        if i < raw.length[a]:
            root = a
        else:
            i -= raw.length[a]
            root = b
    return str(root-1)


class Report(NamedTuple):
    input_bits: int
    commands: int
    output: str


def replay(code, count):
    raw, root = load(code, count)
    size, t, result = raw.length[root], 0, ''
    for k in range(1, 9):
        length = raw.length[root]
        raw, root = raw.sweep(root, t % 5)
        t += length
        if k in (5, 8):
            result += third(raw, root)
    return Report(size, t, result)


def example():
    return (''.join(str(int(i % 2 == 0)) for i in range(25)),
            ''.join(str(int(i % 25 == i//25)) for i in range(625)))


def columns():
    """Stream the 3,000 candidate columns on all 2,500 free coordinates."""
    for step in CYCLES:
        v = orbit(5, SECOND, step)
        if np.any(v.reshape(5, 625, 625).sum(axis=0) % 5):
            raise AssertionError('nonzero sum in sibling family')
        yield v[:2500, :500].T.astype(np.uint8).tobytes()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('count', nargs='*', type=int, default=[0, 1, 26, 27, 625, 651])
    parser.add_argument('--columns', action='store_true',
                        help='emit the binary matrix for uniform_rank.cpp')
    parser.add_argument('--first', default=example()[0])
    parser.add_argument('--second', default=example()[1])
    args = parser.parse_args()
    if args.columns:
        for block in columns():
            sys.stdout.buffer.write(block)
        return
    code = compile_program(args.first, args.second)
    for n in args.count:
        report = replay(code, n)
        if report.output != args.first[n % 25]+args.second[n % 625]:
            raise AssertionError('unexpected binary outputs')
        print(n, report)


if __name__ == '__main__':
    main()
