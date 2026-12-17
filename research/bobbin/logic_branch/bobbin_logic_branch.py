"""Construct small-depth feedback tables for the literal five-rule FIFO."""
from functools import cache
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import (
    PUT,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def signature(word):
    """First cursor increment and mass, both modulo five."""
    return word.count(3) % 5, sum(len(PUT[d]) for d in word) % 5


def compatible(children):
    rows = tuple(map(signature, children))
    total = sum(d for d, _ in rows)
    return len(rows) == 5 and all(
        (total+rows[j-1][0]-d) % 5 == m for j, (d, m) in enumerate(rows))


def number(path):
    return sum(d*5**j for j, d in enumerate(path))


def action(n, word):
    """Permutation on all n-cursor histories in little-endian order."""
    return tuple(number(drive(path[::-1], word)[0]) for path in product(range(5), repeat=n))


def prescribed(n, root, mass, feedback):
    """Build a permutation directly from the free labels in Branch.table."""
    if n < 1:
        raise ValueError("depth must be positive")
    result = [0]*5**n

    def visit(p, out, d, m):
        if len(p) == n:
            result[number(p)] = number(out)
            return
        a = [feedback(p, j) % 5 for j in range(4)] if len(p)+1 < n else [0]*4
        a.append((m-sum(a)) % 5)
        for i in range(5):
            visit(p+(i,), out+((i+d) % 5,), a[i], (m+a[i-1]-a[i]) % 5)

    visit((), (), root, mass)
    return tuple(result)


def follow(p, q):
    return tuple(q[i] for i in p)


def inverse(p):
    z = [0]*len(p)
    for i, j in enumerate(p):
        z[j] = i
    return tuple(z)


def backwards(w):
    return w[::-1].swapcase()


def seed(level):
    """Signed words for the first four layers. Their ranks are checked below."""
    if level == 1:
        return 't'
    w = 'x'
    for _ in range(level-2):
        z = 'T' + w + 't'
        w = w + z + backwards(w) + backwards(z)
    return w


@cache
def generators(n):
    t, x = action(n, (3,)), action(n, (0,))
    return {'t': t, 'x': x, 'T': inverse(t), 'X': inverse(x)}


def evaluate(n, word):
    g = generators(n)
    p = tuple(range(5**n))
    for x in word:
        p = follow(p, g[x])
    return p


def layer(level, p):
    """Check earlier levels and read the independent shifts of this layer."""
    stride = 5**(level-1)
    if any(p[i] % stride != i for i in range(stride)):
        raise AssertionError("earlier phase coordinates were not fixed")
    size = stride if level <= 2 else 4*stride//5
    return tuple((p[i]//stride) % 5 for i in range(size))


def add(a, b, k):
    return tuple((x+k*y) % 5 for x, y in zip(a, b))


def scale(a, k):
    return tuple(k*x % 5 for x in a)


class Row(NamedTuple):
    shifts: tuple[int, ...]
    combination: tuple[int, ...]


class Basis(NamedTuple):
    rows: dict[int, Row]
    generators: tuple[tuple[str, tuple[int, ...]], ...]


def eliminate(rows, vector, coeff):
    for j in sorted(rows):
        if vector[j]:
            row = rows[j]
            coeff = add(coeff, row.combination, -vector[j])
            vector = add(vector, row.shifts, -vector[j])
    return vector, coeff


@cache
def basis(n, level):
    """Use conjugation by 3 and 0 to generate the layer over F5."""
    if not 1 <= level <= n <= 4:
        raise ValueError("this finite replay covers depths one through four")
    w = seed(level)
    g = generators(n)
    queue = [(w, evaluate(n, w))]
    size = len(layer(level, queue[0][1]))
    rows = {}
    words = []
    for w, p in queue:
        coeff = [0]*size
        coeff[len(rows)] = 1
        v, c = eliminate(rows, layer(level, p), tuple(coeff))
        j = next((i for i, d in enumerate(v) if d), None)
        if j is None:
            continue
        k = pow(v[j], -1, 5)
        rows[j] = Row(scale(v, k), scale(c, k))
        words.append((w, p))
        if len(rows) == size:
            return Basis(rows, tuple(words))
        for x in ('t', 'x'):
            q = follow(follow(g[x.upper()], p), g[x])
            queue.append((x.upper()+w+x, q))
    raise AssertionError("the conjugates did not span this layer")


def reduce_word(s):
    stack = []
    for x in s:
        if stack and stack[-1] == x.swapcase():
            stack.pop()
        else:
            stack.append(x)
    return ''.join(stack)


def realize(n, target):
    """Return a positive FIFO word implementing the entire target action."""
    if not 1 <= n <= 4 or len(target) != 5**n:
        raise ValueError("expected a permutation at depth one through four")
    residual = tuple(target)
    signed = []
    for level in range(1, n+1):
        rows, words = basis(n, level)
        v, c = eliminate(rows, layer(level, residual), (0,)*len(rows))
        if any(v):
            raise AssertionError("nonzero remainder after elimination")
        block = tuple(range(5**n))
        for (word, p), coeff in zip(words, c):
            for _ in range(-coeff % 5):
                signed.append(word)
                block = follow(block, p)
        residual = follow(inverse(block), residual)
    if residual != tuple(range(5**n)):
        raise ValueError("requested permutation is not a FIFO phase action")
    # Digit 0 fixes the first phase. Inverses on its five child branches
    # therefore need only the universal exponent at depth n-1.
    order = 5**(n-1-(n-1)//3)
    spelling = {'x': '0', 't': '3', 'X': '0'*(order-1), 'T': '3333'}
    text = ''.join(spelling[x] for x in reduce_word(''.join(signed)))
    return tuple(map(int, text))


def cycle():
    w = (0, 3, 1, 4)
    s = (0, 0, 2)
    visited = []
    for _ in range(25):
        visited.append(s)
        s = drive(s, w)[0]
    end, child = drive(visited[0], w*25)
    if (len(set(visited)), s, end, signature(child)) != (25, visited[0], s, signature(w)):
        raise AssertionError("wrong return signature")
    return visited, child


def demo_feedback(p, j):
    return (2*sum(p)+j*j+1) % 5


if __name__ == "__main__":
    path, returned = cycle()
    print(f"{len(path)} distinct prefixes, returned signature {signature(returned)}")
    for depth in range(1, 5):
        goal = prescribed(depth, 1, 4, demo_feedback)
        word = realize(depth, goal)
        ranks = [len(basis(depth, k).rows) for k in range(1, depth+1)]
        print(f"depth {depth}, ranks {ranks}, {len(word)} positive highs")
