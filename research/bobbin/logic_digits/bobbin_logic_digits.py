"""A bounded, whole-queue simulation on the original five cyclic tag rules.

Compilation and replay both share equal subwords. All simulated changes
after installation are binary sweeps. Reading the two unary registers at
a checkpoint is diagnostic only.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_dial.bobbin_logic_dial import (
    AFTER, BEFORE, ROUTE, SHIFT, Binary, key,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import (
    convert, deposit, guard, single,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, scan
from research.forward_loom_bobbin.overview.forward_loom_bobbin import X, Y
from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import ROUTES
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import card

DISCARD = (4,) + tuple(map(int, ROUTES["clear"][0]))
DIVIDE = (4,) + tuple(map(int, ROUTES["pop"][0][:-1])) + (0,)
INTERVAL = DISCARD + (0,)*72
HEAD, SIZE = 1, 2


def flat(n):
    return (4,)*n


def unary(word):
    """The first coordinate has a terminal two and a bias of one."""
    if set(word) - set("01"):
        raise ValueError("expected a binary word")
    x, y = 2, 1
    for b in reversed(word):
        x, y = 5*x + int(b), 5*y
    return x+1, y


def decode(x, y):
    if x <= 0 or y <= 0:
        raise ValueError("nonpositive register")
    x -= 1
    bits = []
    while y > 1:
        if y % 5 or x % 5 not in (0, 1):
            raise ValueError("invalid register digit")
        bits.append(str(x % 5))
        x, y = x//5, y//5
    if x != 2:
        raise ValueError("missing end marker")
    return "".join(bits)


class Pool:
    """Concatenations indexed by pairs, with 0 as the identity."""

    def __init__(self, leaves):
        self.nodes = [None] * (leaves + 1)
        self.ids = {}

    def join(self, a, b):
        if not a or not b:
            return a or b
        pair = (a, b)
        idx = self.ids.get(pair)
        if idx is None:
            idx = self.ids[pair] = len(self.nodes)
            self.nodes.append(pair)
        return idx

    def chain(self, parts):
        stack = []
        for chunk in parts:
            i = 0
            while i < len(stack) and stack[i]:
                chunk = self.join(stack[i], chunk)
                stack[i] = 0
                i += 1
            if i == len(stack):
                stack.append(chunk)
            else:
                stack[i] = chunk
        result = 0
        for item in stack:
            result = self.join(item, result)
        return result

    def repeat(self, chunk, n):
        out = 0
        while n:
            if n & 1:
                out = self.join(out, chunk)
            n //= 2
            chunk = self.join(chunk, chunk)
        return out


class Words(Pool):
    """Compressed high-residue words with a 110-sweep delay operation."""

    def __init__(self):
        super().__init__(5)
        self.control = None
        self.images = {}

    def text(self, data):
        return self.chain(d+1 for d in data)

    def encode108(self, i, p):
        """Drift.encode(108, word) before its final phase correction."""
        if i == 0:
            return 0, p
        k = (i, p)
        if k not in self.images:
            if i <= 5:
                q = (i-3) % 5
                result = self.text((1,)*((q-p-36) % 5) + (0,)), q
            else:
                a, b = self.nodes[i]
                x, q = self.encode108(a, p)
                y, r = self.encode108(b, q)
                result = self.join(x, y), r
            self.images[k] = result
        return self.images[k]

    def delay(self, i):
        if self.control is None:
            self.control = tuple(self.text(guard(54, k)) for k in (2, 3))
        x, q = self.encode108(i, 4)
        return self.chain((self.control[0], x, self.text((1,)*((4-q) % 5)), self.control[1]))


class Template(Pool):
    """HEAD and SIZE stand for the two unbounded operands.

    A negative index is a literal from the residue-word pool. Keep literal
    boundaries, since each one gets a separate delay at the next lift.
    """

    def __init__(self):
        super().__init__(2)
        self.words = Words()
        self.literal_ids = {}
        self.selected = {}
        self.ports = {}

    def literal(self, data):
        if data not in self.literal_ids:
            self.literal_ids[data] = -1 - self.words.text(data)
        return self.literal_ids[data]

    def frame(self, path, term):
        steady = flat(len(path))
        return self.chain((self.literal(convert(steady, path, ())), term,
                           self.literal(convert(path, steady, ()))))

    def header(self):
        marker = self.literal((3,)*5)
        return self.frame(INTERVAL, self.chain((HEAD, marker, SIZE, marker)))

    def selector(self, menu):
        """Build one 36-sweep selector using literal HEAD copies."""
        if menu in self.selected:
            return self.selected[menu]

        def lit(data):
            return self.literal(single(data))

        def front(path, data=()):
            return lit(convert(flat(len(path)), path, data))

        def rear(path, data=()):
            return lit(convert(path, flat(len(path)), data))

        def initialize():
            pulse = self.frame((3,), HEAD)
            for i in range(5):
                for d in (1, 4):
                    self.ports[i, d] = self.chain((
                        front(ROUTE, SHIFT*d),
                        pulse, lit((3,)*(4-i) + (0,)*25 + (3,)*(i+1)),
                        pulse, pulse, pulse, pulse,
                        rear(ROUTE, SHIFT*(5-d)),
                    ))
            self.ports["left"] = front(BEFORE)
            self.ports["right"] = rear(AFTER)
            self.ports["stem"] = lit(deposit(31, (1,)*3))
            self.ports["begin"] = self.chain((
                front(flat(31) + (4, 3, 3, 3)), lit(deposit(31, (3,)*4))))
            self.ports["end"] = self.chain((lit(()), rear(flat(31) + (3, 3, 3, 4))))

        if not self.ports:
            initialize()

        @cache
        def column(bits):
            return self.chain([self.ports["left"]] + [
                self.ports[i, 4 if b else 1] for i, b in enumerate(bits)
            ] + [self.ports["right"]])

        @cache
        def unit(symbols):
            return self.chain((
                self.ports["stem"],
                column(tuple(s is True for s in symbols)),
                column(tuple(s is False for s in symbols)),
            ))

        rows = [key(State(4, data)) for data in menu]
        active = max(map(len, rows))
        pads = sum(map(len, rows)) - active
        packets = self.chain(unit(tuple(w[j] if j < len(w) else None for w in rows))
                             for j in range(active))
        result = self.chain((
            self.ports["begin"], packets, self.repeat(unit((None,)*5), pads), self.ports["end"]))
        self.selected[menu] = result
        return result

    def gate(self, enabled):
        routes = tuple((0,)*38 if b else DISCARD for b in enabled)
        return self.chain((
            self.selector(tuple(convert(flat(38), path, ()) for path in routes)),
            self.frame((0,)*36, SIZE),
            self.selector(tuple(convert(path, flat(38), ()) for path in routes)),
        ))

    def affine(self, factors, biases):
        """Compress adjacent gates controlled by the same predicate."""
        levels = sorted(set((0, sum(factors), *factors)))
        terms = [self.repeat(self.gate(tuple(i < c for c in factors)), j-i)
                 for i, j in zip(levels, levels[1:])]
        terms.append(self.selector(tuple(deposit(38, (0,)*b) for b in biases)))
        return self.chain(terms)

    def quotient(self, expr):
        return self.chain((
            self.literal(deposit(74, convert(flat(36), DIVIDE, ()))),
            expr,
            self.literal(deposit(74, convert(DIVIDE, flat(36), ()))),
        ))

    def step(self, appendant, future):
        value, scale = unary(appendant)
        x = self.quotient(self.join(
            self.frame((0,)*74, HEAD),
            self.affine((0, 0, value-3, 0, 0), (4, 4, 3, 12, 4))))
        y = self.quotient(self.affine((1, 1, scale, 1, 1), (0, 0, 0, 4, 0)))

        @cache
        def lift(i):
            if i < 0:
                return -1 - self.words.delay(-1-i)
            if i == HEAD:
                return x
            if i == SIZE:
                return y
            a, b = self.nodes[i]
            return self.join(lift(a), lift(b))

        result = self.join(self.header(), lift(future))
        lift.cache_clear()
        return result

    def program(self, source, budget):
        if not source or budget < 0:
            raise ValueError("expected a nonempty table and nonnegative command budget")
        verdict = self.selector(tuple(deposit(74, () if p == 3 else (0,)) for p in range(5)))
        job = self.join(self.header(), verdict)
        for i in range(budget-1, -1, -1):
            job = self.step(source[i % len(source)], job)
        return job

    def install(self, job, word):
        x, y = unary(word)
        binary = Binary()
        cards = [binary.literal("".join(Y if b == "1" else X for b in card(i))) for i in range(5)]

        @cache
        def encode(i):
            if i <= 5:
                return cards[i-1] if i else 0
            a, b = self.words.nodes[i]
            return binary.join(encode(a), encode(b))

        @cache
        def expand(i):
            if i < 0:
                return encode(-1-i)
            if i == HEAD or i == SIZE:
                return encode(self.words.repeat(1, x if i == HEAD else y))
            a, b = self.nodes[i]
            return binary.join(expand(a), expand(b))

        root = binary.join(expand(job), binary.literal(X*3 + "0"))
        expand.cache_clear()
        encode.cache_clear()
        return binary, root


class Replay(NamedTuple):
    input_bits: int
    headers: tuple
    dates: tuple
    outcome: str
    largest_dag: int


@cache
def prefix_size():
    return len(convert(flat(110), INTERVAL, ()))


def registers(binary, root, time):
    """Read a fixed prefix length, then the zero-residue runs and separators."""
    highs = [0, 0, 1]
    for a, b in binary.nodes[3:]:
        highs.append(highs[a] + highs[b])

    def digit(k):
        u = root
        address = time
        if k >= highs[u]:
            raise AssertionError("missing header")
        while u >= 3:
            a, b = binary.nodes[u]
            if k < highs[a]:
                u = a
            else:
                k -= highs[a]
                address += binary.length[a]
                u = b
        return address % 5

    data = []
    index = prefix_size()
    for _ in range(2):
        start = index
        while digit(index) == 0:
            index += 1
        data.append(index-start)
        for _ in range(5):
            if digit(index) != 3:
                raise AssertionError("missing delimiter")
            index += 1
    return tuple(data)


def replay(source, budget, word):
    compiler = Template()
    job = compiler.program(source, budget)
    raw, node = compiler.install(job, word)
    del compiler
    time = 0
    size = raw.length[node]
    high_water = len(raw.nodes)
    headers, dates = [], []
    for sweep in range(2+110*(budget+1)):
        if sweep >= 2 and (sweep-2) % 110 == 0:
            headers.append(registers(raw, node, time))
            dates.append(time)
        width = raw.length[node]
        raw, node = raw.sweep(node, time % 5)
        time += width
        high_water = max(high_water, len(raw.nodes))
    if raw.length[node] > 1_000_000:
        raise AssertionError("unexpectedly large final tape")
    final = scan(time, raw.bits(node))
    if final not in (State(4, ()), State(4, (0,))):
        raise AssertionError("unexpected final state")
    if not final.ones:
        raw, node = raw.sweep(node, time % 5)
        if raw.length[node]:
            raise AssertionError("the final zero tail did not drain")
    return Replay(size, tuple(headers), tuple(dates),
                  "growing" if final.ones else "empty", high_water)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", nargs="+", default=["10", ""])
    parser.add_argument("--budget", type=int, default=1)
    parser.add_argument("--word", default="1")
    args = parser.parse_args()
    result = replay(args.table, args.budget, args.word)
    print(result)
    print("Source tapes", [decode(*registers) for registers in result.headers])


if __name__ == "__main__":
    main()
