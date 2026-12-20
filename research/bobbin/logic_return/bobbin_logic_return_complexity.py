"""Compile quantified Boolean formulas to raw binary five-rule Bobbin queues.

Quantifiers are innermost first. Variables are zero-based in the same order.
Use 'T' for true, (x,) for negation, and (x,y) for conjunction.
"""
from argparse import ArgumentParser
from ast import literal_eval
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return import SLOTS
from research.bobbin.logic_return.bobbin_logic_return_calls import ARRAY
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE

MIRROR = tuple(a+b for a, b in zip(*ARRAY))
LEVER = tuple('3'*i+'0'+'3'*(5-i) for i in range(5))
ENTER = '31011103120003343'
SWITCH = '31'


class Instance(NamedTuple):
    raw: Binary
    root: int
    sweeps: int


def height(e):
    if e == 'T' or type(e) is int and e >= 0:
        return 0
    if isinstance(e, tuple):
        if len(e) == 1:
            return height(e[0])
        if len(e) == 2:
            return 1+max(map(height, e))
    raise ValueError("use 'T', a variable index, (x,), or (x,y)")


class Compiler:
    """Build one concatenation DAG. No truth value or assignment is evaluated."""

    def __init__(self, n):
        self.n = n
        self.raw = Binary()
        self.common = [tuple(self.raw.literal(s) for s in SLOTS)]
        for _ in range(n):
            self.common.append(self.extend(self.common[-1], MIRROR))
        self.cache = {}

    def expand(self, images, word):
        return self.raw.chain(images[int(x)] for x in word)

    def extend(self, images, substitution):
        return tuple(self.expand(images, w) for w in substitution)

    def inject(self, i, word='3', j=None):
        key = i, word, j
        if key not in self.cache:
            if j is None:
                images = self.common[-1]
            elif j >= self.n:
                return 0
            else:
                images = self.extend(self.common[j], ARRAY[1])
                for _ in range(self.n-1-j):
                    images = self.extend(images, MIRROR)
            for _ in range(i):
                images = self.extend(images, LEVER)
            self.cache[key] = self.expand(images, word)
        return self.cache[key]

    def inverse(self, w, h):
        """The exponent 5**h-1 has h radix-five digits, all fours."""
        x = 0
        for _ in range(h):
            x = self.raw.chain([x]*5+[w]*4)
        return x

    def comm(self, a, b, h):
        return self.raw.chain((a, b, self.inverse(a, h), self.inverse(b, h)))

    def both(self, i, a, b):
        h = 6*self.n+i+2
        light = self.inject(i, LEVER[1])
        return self.comm(a, self.comm(b, light, h), h)

    def complement(self, i, a):
        return self.raw.join(self.inverse(a, 6*self.n+i+1), self.inject(i))

    def matrix(self, e, i):
        if e == 'T':
            return self.inject(i)
        if type(e) is int:
            return self.inject(i, j=e)
        if len(e) == 1:
            return self.complement(i, self.matrix(e[0], i))
        return self.both(i-1, *(self.matrix(x, i-1) for x in e))

    def bind(self, q, k, i, a):
        switch = self.expand(self.common[k], SWITCH)
        b = self.raw.chain((switch, a, self.inverse(switch, 6*self.n+i+1)))
        if q == 'A':
            return self.both(i, a, b)
        return self.complement(i+1, self.both(i, self.complement(i, a),
                                              self.complement(i, b)))

    def start(self, w, d):
        starter = self.raw.chain(self.expand(image, ENTER) for image in self.common[:-1])
        h = 7*self.n+d
        body = self.raw.chain((starter, w, self.inverse(starter, h+1)))
        root = self.raw.join(body, self.common[0][0])
        return Instance(self.raw, root, h+2)


def compile_qbf(qs, e, d=None):
    if set(qs)-set('AE'):
        raise ValueError('use A and E for universal and existential quantifiers')
    levels = height(e)
    if d is None:
        d = levels
    if type(d) is not int or d < levels:
        raise ValueError('insufficient conjunction depth')
    c = Compiler(len(qs))
    w = c.matrix(e, d)
    for k, q in enumerate(qs):
        w = c.bind(q, k, d+k, w)
    return c.start(w, d)


def rear(raw, root, k=3):
    """Read one literal bit counting from the rear, with one-based k."""
    if not 1 <= k <= raw.length[root]:
        return None
    while root > 2:
        a, b = raw.nodes[root]
        if k <= raw.length[b]:
            root = b
        else:
            k -= raw.length[b]
            root = a
    return root == 2


def run(instance):
    """Fast exact DAG sweeps. This replay can take exponential memory."""
    raw, root, steps = instance
    offset = 0
    for _ in range(steps):
        width = raw.length[root]
        raw, root = raw.sweep(root, offset % 5)
        offset += width
    return rear(raw, root)


def stream(instance):
    """Polynomial-space prediction by recomputing the starting phases.

    Uses a DAG traversal stack and a stack of pending appendant suffixes.
    This method may take exponential time, even on small quantified examples.
    """
    raw, root, steps = instance
    starts = []
    for k in range(steps+1):
        phase = starts.copy()
        tail = ''
        stack = [root]
        while stack:
            v = stack.pop()
            if v > 2:
                a, b = raw.nodes[v]
                stack.extend((b, a))
                continue
            if v == 0:
                continue
            todo = [(0, v-1)]
            while todo:
                r, digit = todo.pop()
                if r == k:
                    tail = tail[-2:]+str(digit)
                    continue
                p = phase[r]
                phase[r] = (p+1) % 5
                if digit:
                    todo.extend((r+1, int(x)) for x in reversed(TABLE[p]))
        starts.append(phase[-1] if k else 0)
    return tail[0] == '1' if len(tail) == 3 else None


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('quantifiers', help='A or E, innermost first')
    parser.add_argument('matrix', type=literal_eval)
    parser.add_argument('--run', action='store_true', help='explicit DAG sweeps, small examples only')
    args = parser.parse_args()
    instance = compile_qbf(args.quantifiers, args.matrix)
    print(f'nodes={len(instance.raw.nodes)} input_bits={instance.raw.length[instance.root]} '
          f'sweeps={instance.sweeps}')
    if args.run:
        print('third from rear', run(instance))


if __name__ == '__main__':
    main()
