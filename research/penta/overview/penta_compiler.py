"""Compile and execute Penta on a shared graph of residue strings.

Each node is either empty, one digit 0..4, or a pair of earlier nodes.
Appending the huge fifth rule reuses an earlier node. The FIFO machine
itself sees only digits and phases, never a label or a counter.
"""
from argparse import ArgumentParser
from functools import cache

from research.penta.counter.penta_counter import TRANSFER, alphabet, controller, cycle, encode


SIGNAL = ("0000", "2030")
SLOT = (
    (
        "333001130011310130001130001",
        "333001001300101301130100131130001",
        "33300100301000101301300101130001",
        "33300100130130101030010001130001",
        "33300100301001031000103011130001",
    ),
    (
        "33300100130011301003113133031001301001131130001",
        "33300100313300301130100100311301100301000101301",
        "3330010031330301000100003001103011301000101301",
        "333001001300010031103011301001311301100301000101301",
        "33300100301100031001300110301100301000101301",
    ),
)


class Graph:
    """The empty node is 0, digit r has node r+1."""

    def __init__(self):
        self.left = [0] * 6
        self.right = [0] * 6
        self.length = [0] + [1] * 5
        self.pairs = {}

    def pair(self, a, b):
        if not a or not b:
            return a or b
        index = (a << 32) + b
        node = self.pairs.get(index)
        if node is None:
            node = len(self.length)
            if node >= 2**32:
                raise OverflowError("graph exceeds node limit")
            self.pairs[index] = node
            self.left.append(a)
            self.right.append(b)
            self.length.append(self.length[a] + self.length[b])
        return node

    def join(self, parts):
        parts = list(parts)
        while len(parts) > 1:
            n = len(parts)
            parts = [self.pair(parts[i], parts[i + 1]) for i in range(0, n - 1, 2)] + (
                parts[-1:] if n % 2 else [])
        return parts[0] if parts else 0

    def leaf(self, digits):
        return self.join(int(r) + 1 for r in digits)

    def digit(self, n, ix):
        if not 0 <= ix < self.length[n]:
            raise IndexError(ix)
        while n > 5:
            a, b = self.left[n], self.right[n]
            if ix < self.length[a]:
                n = a
            else:
                ix -= self.length[a]
                n = b
        return n - 1

    def split(self, n, k):
        if not 0 <= k <= self.length[n]:
            raise IndexError(k)
        if not k:
            return 0, n
        if k == self.length[n]:
            return n, 0
        a, b = self.left[n], self.right[n]
        if k < self.length[a]:
            x, y = self.split(a, k)
            return x, self.pair(y, b)
        x, y = self.split(b, k - self.length[a])
        return self.pair(a, x), y

    def equal(self, x, y):
        """Exact equality by common subwords. No fingerprint."""
        if self.length[x] != self.length[y]:
            return False
        a, b = [x], [y]
        while a and b:
            u, v = a[-1], b[-1]
            if u == v:
                a.pop()
                b.pop()
            elif u <= 5 and v <= 5:
                return False
            elif self.length[u] >= self.length[v]:
                a.pop()
                a.extend((self.right[u], self.left[u]))
            else:
                b.pop()
                b.extend((self.right[v], self.left[v]))
        return not a and not b


class Compiler(Graph):
    """Computable graph for the complete binary tape and its five rules."""

    def __init__(self, letters, table):
        super().__init__()
        self.letters = tuple(letters)
        self.table = table
        self.depth = max(1, len(letters).bit_length())
        self.period = 5 + 4 * self.depth
        self.idle = "0" * (4 * self.depth)
        self.slot = tuple(tuple(self.leaf(w) for w in row) for row in SLOT)
        self.extend = cache(self._extend)
        self.mask = cache(self._mask)
        self.frames = {a: self.frame(i, a) for i, a in enumerate(self.letters)}
        self.program = self.choose(*(self.directory(q, 0, 0) for q in (False, True)))
        self.mask.cache_clear()
        self.extend.cache_clear()

    def _extend(self, p, n):
        if not n:
            return p, 0
        if n <= 5:
            d = n - 1
            return d, self.leaf("3" * ((d - p) % 5) + "0")
        q, a = self.extend(p, self.left[n])
        r, b = self.extend(q, self.right[n])
        return r, self.pair(a, b)

    def key(self, p, q, n):
        r, w = self.extend(p, n)
        return self.pair(w, self.leaf("3" * ((q - r) % 5)))

    def adapt(self, incoming, outgoing):
        n = 0
        for p, q in zip(reversed(incoming), reversed(outgoing), strict=True):
            n = self.key(int(p), int(q), n)
        return n

    def _mask(self, bit, n):
        if not n:
            return 0
        if n <= 5:
            return self.slot[bit][n - 1]
        return self.pair(self.mask(bit, self.left[n]), self.mask(bit, self.right[n]))

    def choose(self, u, v):
        return self.pair(self.mask(False, u), self.mask(True, v))

    def switch(self, incoming, outgoing):
        n = self.adapt(incoming, outgoing)
        return self.key(0, 0, self.choose(n, n))

    def frame(self, i, a):
        path = "".join(SIGNAL[(i >> j) & 1] for j in range(self.depth))
        front = self.switch(self.idle, path)
        low, high = (self.table(q, a) for q in (False, True))
        if low.ok and high.ok:
            if low.move or not high.move or low.last or high.last:
                raise ValueError("illegal two-carry control")
            back = self.switch(path, self.idle)
        else:
            q = high.ok
            entry = self.table(q, a)
            target = (SIGNAL[q] + self.idle + "0" if entry.last else
                      "0" + SIGNAL[entry.move] + self.idle)
            back = self.adapt("0" + SIGNAL[q] + path, target)
        return self.pair(self.pair(front, 5), back)

    def tape(self, word):
        return self.join(self.frames[a] for a in word)

    def emit(self, q, a):
        e = self.table(q, a)
        n = self.tape(e.output)
        return self.key(0, 0, n) if e.wrap and not e.last else n

    def directory(self, q, bit, i):
        if i >= len(self.letters):
            return 0
        if bit == self.depth:
            return self.emit(q, self.letters[i])
        return self.choose(self.directory(q, bit + 1, i),
                           self.directory(q, bit + 1, i + (1 << bit)))

    def binary(self, n, index):
        """Random access to a binary input or fifth appendant as a 0/1."""
        return int(self.digit(n, index // 5) == index % 5)


class Machine:
    """Penta.send and raw binary birth lengths, with graph sharing."""

    def __init__(self, graph, program):
        self.g = graph
        self.program = program
        self._costs = [0, 5, 2, 5, 1, 5 * graph.length[program]]
        self._outputs = {}
        self._images = {0: program}

    def cost(self, n):
        """Length of the sequence of binary appendants in this sweep."""
        sizes = self._costs
        left, right = self.g.left, self.g.right
        for i in range(len(sizes), n + 1):
            sizes.append(sizes[left[i]] + sizes[right[i]])
        return sizes[n]

    def image(self, p):
        if p not in self._images:
            @cache
            def shift(n):
                if n <= 5:
                    return 1 + (n - 1 + p) % 5 if n else 0
                return self.g.pair(shift(self.g.left[n]), shift(self.g.right[n]))
            self._images[p] = shift(self.program)
            shift.cache_clear()
        return self._images[p]

    def apply(self, p, n):
        if n <= 5:
            if not n or n == 4:
                return 0
            return self.image(p) if n == 5 else p + 1
        k = 5 * n + p
        if k in self._outputs:
            return self._outputs[k]
        a, b = self.g.left[n], self.g.right[n]
        x = self.apply(p, a)
        y = self.apply((p + self.cost(a)) % 5, b)
        z = self.g.pair(x, y)
        self._outputs[k] = z
        return z

    def sweep(self, p, n):
        w = self.apply(p, n)
        return (p + self.cost(n)) % 5, w


def uncut(graph, tape, sweeps):
    """All full sweeps, with no controller and no comparison cuts.

    Return (tail date, remaining high count). The first entry is the
    binary empty date if the second entry vanishes.
    """
    m = Machine(graph, graph.program)
    p, t = 0, 5 * graph.length[tape]
    for _ in range(sweeps):
        if not tape:
            break
        t += m.cost(tape)
        p, tape = m.sweep(p, tape)
    return t, graph.length[tape]


def compile_two(program):
    return Compiler(alphabet(len(program)), lambda q, a: controller(program, q, a))


def replay(template, p, pc, x, y, rounds):
    """Check every controller boundary against the actual tag FIFO.

    The reference controller supplies cuts at which to compare tapes.
    A cut divides one sweep into two adjacent parts in FIFO order.
    It does not change the binary table, tail phase, or emitted data.
    The yielded number is the absolute tail date after these writes.
    For an empty high queue it is the exact binary exhaustion date.
    """
    g = template
    machine = Machine(g, g.program)
    w = encode(pc, x, y)
    n = g.tape(w)
    tail = 5 * g.length[n]
    phase = 0
    yield 0, tail, g.length[n]
    for turn in range(1, rounds + 1):
        for _ in range(g.period):
            tail += machine.cost(n)
            phase, n = machine.sweep(phase, n)
        if phase:
            raise AssertionError("Tail phase at cycle cut")
        q = False
        if g.table(False, w[-1]).last:
            q = g.table(True, w[-1]).ok
        k = 0
        for a in w:
            e = g.table(q, a)
            if not e.wrap or e.last:
                break
            k += g.length[g.emit(q, a)]
            q = e.move
        u, v = g.split(n, k)
        tail += machine.cost(u)
        phase, out = machine.sweep(phase, u)
        n = g.pair(v, out)
        w = cycle(p, w)
        if phase or not g.equal(n, g.tape(w)):
            raise AssertionError(f"Tag mismatch after round {turn}")
        yield turn, tail, g.length[n]
        if not n:
            return


if __name__ == "__main__":
    parser = ArgumentParser(description="Exact compressed Penta execution")
    parser.add_argument("x", nargs="?", type=int, default=4)
    parser.add_argument("y", nargs="?", type=int, default=1)
    parser.add_argument("--uncut", type=int, metavar="SWEEPS",
                        help="run full tag sweeps without a reference controller")
    args = parser.parse_args()
    compiler = compile_two(TRANSFER)
    print("Fifth appendant length", 5 * compiler.length[compiler.program])
    if args.uncut is not None:
        n = compiler.tape(encode(0, args.x, args.y))
        t, remaining = uncut(compiler, n, args.uncut)
        print("Tail date", t, "Highs", remaining)
        raise SystemExit
    print("Round       Binary tail date                   Highs")
    for t, date, highs in replay(compiler, TRANSFER, 0, args.x, args.y, 3 * args.x + 3):
        print(f"{t:5} {date:38} {highs:14}", flush=True)
