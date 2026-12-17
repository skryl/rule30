"""An input-independent calendar on the five-phase binary tag rule.

The growing FIFO consists of shared concatenations and finite letter
substitutions. A substitution is evaluated by one ordinary high sweep
only when all five images return the same incoming tail phase. There
is no test of the simulated machine state during a tag sweep.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.penta.overview.penta_compiler import Compiler, Graph, Machine, SIGNAL
from research.penta.twin.penta_twin import ALARM, TRANSFER, alphabet, controller, cycle, encode


SLOT = (
    (
        (
            "3331321113010030011131130001333001003133030110030100131130110030113010132333300130"
            "1301011300013330010013000103113011000000000000000000000000000000000000000000000000"
            "000000000301113113000133333"
        ),
        (
            "3330010030133031101310321330013113000133300100313303011003010013113011003011301013"
            "2333300130130101130001333001001300010311301100000000000000000000000000000000000000"
            "000000000000003011131130001"
        ),
        (
            "3330010030133003110131032133013113000133300100313303011003010013113011003011301013"
            "2333300130130101130001333001001300010311301100000000000000000000000000000000000000"
            "000000000000003011131130001"
        ),
        (
            "3330010013000100131001300113100013000113000133300100130001031130110000000000000000"
            "0000000000000000000000000000000000000000000000000000000030111311300013333333333333"
            "333333333333333333333333333"
        ),
        (
            "3330010013000100013100130011310013000113000133300100130001031130110000000000000000"
            "0000000000000000000000000000000000000000000000000000000030111311300013333333333333"
            "333333333333333333333333333"
        ),
    ),
    (
        (
            "3330010030010001000030011030110030110001300101301333001003133030111311313331003013"
            "3000131013013330010013000103113011000000000000000000000000000000000000000000000000"
            "000030111311300013333333333"
        ),
        (
            "3330010030133031000100003001103011003011001300101301333001003133030111311301003013"
            "3000131013013330010013000103113011000000000000000000000000000000000000000000000000"
            "000030111311300013333333333"
        ),
        (
            "3330010031330301000100003001130110030100103112301130111311300013330010031330301100"
            "3011133313113000133300100130001031130110000000000000000000000000000000000000000000"
            "000000000301113113000133333"
        ),
        (
            "3330010030133000310001000030011030110030111300101301333001003133030111311301003013"
            "3000131013013330010013000103113011000000000000000000000000000000000000000000000000"
            "000030111311300013333333333"
        ),
        (
            "3330010030110003100130011030110030100010130133300100313303011131131333100301330001"
            "3101301333001001300010311301100000000000000000000000000000000000000000000000000000"
            "000030111311300013333333333"
        ),
    ),
)

MOVE = (
    (
        "3330003300303333003033033000303333033303330033033030033330000000000000000000000000"
        "0000000000000000000000000000000000000000003330330300033033300330330003033000330030"
        "3333003330330030333303003303303033330030330330303333000303303330330330303333003033"
        "3303033033003033033030333300303333033303300303333030330330303333003033330333033003"
        "0333303003303300030333333333333333333333333333333333333333333333333333333333333333"
        "3333333333333333333333333333333333333333333333333333333333333333333333333333333333"
        "33333333333333333333333333333"
    ),
    (
        "3330003300303333003330330030033330003033330003330333033033303333030330003300303333"
        "0033303300300333300030333300033303330330333033330303300033003033330033303300300333"
        "3000303333000333033303303330333303033000330030333300333033003003333000303333000333"
        "0333033033303333030330003300303333003330330030033330003033330003330333033033303333"
        "0303300033003033330033303300300333300030333300033303330330333033330303300033003033"
        "3300333033003003333030033033303333000333033303303330333303033000330030333300333033"
        "00300333300333033030003333000"
    ),
    (
        "0000333033030333303330333000333300000000000000000000000000000000000000000000000000"
        "0000000000000000000000000000000000000000000000000000000003033033303333000333033303"
        "3033303333030333333333333333333333333333333333333333333333333333333333333333333333"
        "3333333333333333333333333333333333333333333333333333333333333333333333333333333333"
        "3333333333333333333333333333333333333333333333333333333333333333333333333333333333"
        "3333333333333333333333333333333333333333333333333333333333333333333333333333333333"
        "33333333333333333333333333333"
    ),
    (
        "0333000333033330000000000000000000000000000000000000000000000000000000000000000000"
        "0000000000000000000000000000000000000000000000303303330033033033303330033330033333"
        "3333333333333333333333333333333333333333333333333333333333333333333333333333333333"
        "3333333333333333333333333333333333333333333333333333333333333333333333333333333333"
        "3333333333333333333333333333333333333333333333333333333333333333333333333333333333"
        "3333333333333333333333333333333333333333333333333333333333333333333333333333333333"
        "33333333333333333333333333333"
    ),
)


class Sizes(NamedTuple):
    width: int
    period: int
    volume: int
    pair_cost: int


def sizes(n):
    """Compute F, the sweep count, directory length and A from the alphabet."""
    depth = max(1, n.bit_length())
    pair = bill = 0
    for _ in range(4 * (depth + 1)):
        pair, bill = 6 * pair + 20, 10 * pair + 20 + bill
    width = 2292 * pair + 547
    belt = 7200 * pair + 20 + bill
    combined, charges = 0, 0
    for w in (2 * width, 12 * width + 15):
        for _ in range(depth):
            charges += 3380 * w
            w *= 382
        combined += w
    volume = 382 * 191 * combined
    rent = 5 * volume + 3380 * 191 * combined + 1690 * combined
    amount = 2 * (belt + rent + 2975) + charges + 20 * width + 15
    return Sizes(width, 9 + 4 * depth, volume, amount)


def date(n, h, k):
    """Absolute bit index of the kth report with initial half-width h."""
    s = sizes(n)
    return 10 * s.width * h + s.pair_cost * h * (2 * 4**k - 1) - 7


def _image(p, digits):
    """Sweep an ordinary literal selector. Require a closed phase trace."""
    v = []
    q = p
    for x in map(int, digits):
        if x == 4:
            raise ValueError("Unplanned call to the program")
        if x != 3:
            v.append(str(q))
        q = (q + 2 * (x == 1) + (x == 3)) % 5
    if p != q:
        raise ValueError("A substitution image changed the incoming phase")
    return "".join(v)


class Tempo(Compiler):
    """Full frame compiler. Directory masks stay as shared substitutions."""

    def __init__(self, letters, table, mark):
        Graph.__init__(self)
        self.letters = tuple(letters)
        self.table = table
        self.mark = mark
        self.depth = max(1, len(letters).bit_length())
        self.sizes = sizes(len(letters))
        self.idle = "0" * (4 * (self.depth + 1))
        self.move = tuple(self.leaf(w) for w in MOVE)
        self.slot = tuple(tuple(self.leaf(w) for w in row) for row in SLOT)
        self.extend = cache(self._extend)
        self.mask = cache(self._mask)
        self.hist = cache(self._hist)
        self.threes = cache(self._threes)
        self.subst = cache(self._subst)
        self.lazy = {}
        self.frames = {a: self.frame(i, a) for i, a in enumerate(self.letters)}
        self.program = self.fork(*(self.book(q) for q in (False, True)))
        if self.length[self.program] != self.sizes.volume:
            raise AssertionError("Directory width mismatch")
        self.mask.cache_clear()
        self.extend.cache_clear()
        self.hist.cache_clear()

    def _threes(self, k):
        if k < 0:
            raise ValueError("Negative padding")
        if k < 2:
            return 4 if k else 0
        top = 1 << (k.bit_length() - 1)
        if top < k:
            return self.pair(self.threes(top), self.threes(k - top))
        v = self.threes(k // 2)
        return self.pair(v, v)

    def _hist(self, node):
        if node in self.lazy:
            return self.lazy[node][2]
        if node <= 5:
            return tuple(int(node == d + 1) for d in range(5))
        x, y = self.hist(self.left[node]), self.hist(self.right[node])
        return tuple(a + b for a, b in zip(x, y))

    def _subst(self, node, row):
        if row == ("0", "1", "2", "3", "4"):
            return node
        if not any(row):
            return 0
        h = self.hist(node)
        counts = tuple(sum(w.count(str(d)) * n for n, w in zip(h, row)) for d in range(5))
        if not sum(counts):
            return 0
        i = len(self.left)
        self.left.append(0)
        self.right.append(0)
        self.length.append(sum(counts))
        self.lazy[i] = (node, row, counts)
        return i

    def fork(self, u, v):
        return self.pair(self.subst(u, SLOT[0]), self.subst(v, SLOT[1]))

    def key(self, p, q, n):
        t = super().key(p, q, n)
        k = 6 * self.length[n] + 10 + q - p - self.length[t]
        if k % 5:
            raise AssertionError("The padded key would move the phase")
        return self.pair(self.threes(k), t)

    def frame(self, i, a):
        low, high = self.table(False, a), self.table(True, a)
        if high.wrap != low.wrap or high.last != low.last:
            raise ValueError("Layout must be independent of the carry")
        path = SIGNAL[low.wrap and not low.last]
        path += "".join(SIGNAL[(i >> j) & 1] for j in range(self.depth))
        front, back = self.switch(self.idle, path), self.switch(path, self.idle)
        if low.ok and high.ok:
            if low.move or not high.move or low.last:
                raise ValueError("Illegal two-carry control")
            action = 0
        else:
            q = high.ok
            if high.last:
                action = 3 if q else 0
            else:
                action = 0 if self.table(q, a).move == q else (2 if q else 1)
        n = self.join([front, 5, back, self.move[action], self.threes(5)])
        if self.length[n] != self.sizes.width:
            raise AssertionError("Frame width mismatch")
        return n

    def page(self, q, b, bit, i):
        if bit < self.depth:
            return self.fork(self.page(q, b, bit + 1, i),
                             self.page(q, b, bit + 1, i + (1 << bit)))
        if i >= len(self.letters):
            return self.threes(12 * self.sizes.width + 15 if b else 2 * self.sizes.width)
        letters = self.table(q, self.letters[i]).output
        if len(letters) != 2:
            raise ValueError("Expected exactly two output letters")
        n = self.tape(letters)
        if not b:
            return n
        w = self.key(0, 0, n)
        if self.mark(letters[-1]):
            return self.pair(self.threes(5), w)
        return self.pair(w, self.threes(5))

    def book(self, q):
        return self.fork(self.page(q, False, 0, 0), self.page(q, True, 0, 0))

    def digit(self, n, ix):
        """Random access to the compiled directory and concrete frames."""
        if not 0 <= ix < self.length[n]:
            raise IndexError(ix)
        while n > 5:
            if n in self.lazy:
                u, row, _ = self.lazy[n]
                k = len(row[0])
                if any(len(w) != k for w in row):
                    raise ValueError("Random access inside a partially read directory")
                return int(row[self.digit(u, ix // k)][ix % k])
            a, b = self.left[n], self.right[n]
            if ix < self.length[a]:
                n = a
            else:
                ix -= self.length[a]
                n = b
        return n - 1


class Sweep(Machine):
    """Exact binary birth cost of a compressed sweep, including masked nodes."""

    def __init__(self, g):
        super().__init__(g, g.program)
        self.effects = cache(self._effects)

    def _effects(self, p, row):
        return tuple(_image(p, v) for v in row)

    def cost(self, n):
        sizes = self._costs
        if n >= len(sizes):
            left, right, tables = self.g.left, self.g.right, self.g.lazy
            for i in range(len(sizes), n + 1):
                if i in tables:
                    counts = tables[i][2]
                    sizes.append(sum(v * sizes[d + 1] for d, v in enumerate(counts)))
                else:
                    sizes.append(sizes[left[i]] + sizes[right[i]])
        return sizes[n]

    def image(self, p):
        if p:
            raise ValueError("Unaligned call to the directory")
        return self.program

    def apply(self, p, n):
        if n in self.g.lazy:
            child, row, _ = self.g.lazy[n]
            return self.g.subst(child, self.effects(p, row))
        return super().apply(p, n)

    def last_report(self, n):
        """Read the seventh binary position from the end of the new births."""
        price = self._costs
        i = 7
        for j in range(self.g.length[n] - 1, -1, -1):
            r = self.g.digit(n, j)
            if i <= price[r + 1]:
                if r == 4:
                    return self.g.binary(self.program, price[5] - i)
                return int(r != 3 and i == price[r + 1])
            i -= price[r + 1]
        raise ValueError("The birth string is too short")


def compile_two(p):
    """Compile a complete Twin program, independent of its input."""
    return Tempo(alphabet(len(p)), lambda q, a: controller(p, q, a), lambda a: a == ALARM)


def reports(graph, start, half_width, count):
    """Run the tag stream. Use only widths and phases to place the cuts.

    Each result gives the absolute binary date and high bit there. The
    third field names the post-rotation tape for optional separate checks.
    """
    state = start
    if graph.length[state] != 2 * half_width * graph.sizes.width:
        raise ValueError("Inconsistent input width")
    phase, tail = 0, 5 * graph.length[state]
    m = Sweep(graph)
    h = half_width
    for i in range(2 * count - 1):
        for _ in range(graph.sizes.period):
            tail += m.cost(state)
            phase, state = m.sweep(phase, state)
        u, v = graph.split(state, h * (12 * graph.sizes.width + 15))
        tail += m.cost(u)
        phase, x = m.sweep(phase, u)
        state = graph.pair(v, x)
        if phase or graph.length[state] != 4 * h * graph.sizes.width:
            raise AssertionError("Misaligned rotation")
        if i % 2 == 0:
            index = tail - 7
            if date(len(graph.letters), half_width, i // 2) != index:
                raise AssertionError("Computed raw date off the calendar")
            yield index, m.last_report(u), state
        h *= 2


def checked(graph, p, pc, x, y, h, count):
    """Compare raw results with an independent controller scan after delivery."""
    ref = encode(p, pc, x, y, h)
    for i, (index, bit, result) in enumerate(reports(graph, graph.tape(ref), h, count)):
        if i:
            ref = cycle(p, ref)
        ref = cycle(p, ref)
        if not graph.equal(graph.tape(ref), result) or bit != (ref[-1] == ALARM):
            raise AssertionError("Controller disagreement")
        yield index, bit


if __name__ == "__main__":
    parser = ArgumentParser(description="Exact fixed-date tag pulses")
    parser.add_argument("--count", type=int, default=5)
    args = parser.parse_args()
    example = compile_two(TRANSFER)
    print("Frame digits", example.sizes.width)
    print("Fifth rule bits", 5 * example.sizes.volume)
    print("Cost per pair", example.sizes.pair_cost)
    print("X=0 X=1 Binary date")
    rows = (checked(example, TRANSFER, 0, x, 0, 6, args.count) for x in range(2))
    for (t, a), (u, b) in zip(*rows, strict=True):
        if t != u:
            raise AssertionError("Data-dependent report date")
        print(f" {a}   {b}  {t}")
