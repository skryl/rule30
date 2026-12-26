"""Two independent repetition trees print a timed five-state Rule 30 patch."""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row

from . import addressed, balanced
from .succinct import Copies, Join, Lit, Word, bit

SPELL = {"I": "01001011", "A": "01100001", "B": "01000111", "C": "00100110"}
RECORD = 10 * finger.WIDTH


def fields(data: int, enable: int) -> str:
    if data not in (0, 1) or enable not in (0, 1):
        raise ValueError("record pins must be binary")
    return "0000" + str(int(data)) + str(int(enable))*4 + str(int(data))


def zeros(n: int) -> Copies:
    return Copies(n, Lit("0"))


def fill(size: int, word: Word) -> Join:
    return Join(word, zeros(size-word.width))


def train(n: int, stride: int, start: int) -> Join:
    """One pulse per period followed by one silent period."""
    if not 0 <= start < stride:
        raise ValueError("pulse offset outside its period")
    pulse = Join(zeros(start), Join(Lit("1"), zeros(stride-start-1)))
    return Join(Copies(n, pulse), zeros(stride))


def coded_size(w: Word) -> int:
    """Length of the self-delimiting code, without building that string."""
    todo = [w]
    total = 0
    while todo:
        x = todo.pop()
        total += 2
        if isinstance(x, Lit):
            total += x.width + 2*max(x.width.bit_length(), 1) + 1
        elif isinstance(x, Copies):
            total += 2*max(x.count.bit_length(), 1) + 1
            todo.append(x.block)
        else:
            todo.extend((x.left, x.right))
    return total


@dataclass(frozen=True, slots=True)
class Circuit:
    inputs: int
    gates: tuple[tuple[int, int], ...]
    output: int

    def __post_init__(self):
        if self.inputs < 0 or self.output < 0 or any(min(a, b) < 0 for a, b in self.gates):
            raise ValueError("negative index")

    @property
    def stride(self):
        return 1 << (2*self.inputs + 4*len(self.gates) + 1)

    @property
    def start(self):
        high = 1 << (4*len(self.gates))
        return (self.stride-2*high)//3 + 8*((high-1)//15) + 1

    def weights(self):
        """Gate fan-out only. Absent and forward references default to zero."""
        weights = [0] * (self.inputs+len(self.gates))
        if self.output < len(weights):
            weights[self.output] = 1
        for j, pair in enumerate(self.gates):
            unit = 4 << (4*(len(self.gates)-1-j))
            for source in pair:
                if source < self.inputs+j:
                    weights[source] += unit
        return weights

    def words(self) -> tuple[Word, Word]:
        """Exact nested NOR table and enable pulse word, with no evaluation."""
        m, period = self.inputs, self.stride
        w = self.weights()
        table = Lit("10")
        for gain in reversed(w[m:]):
            block = Join(Copies(4, table), zeros(gain))
            table = fill(16*table.width, Copies(2, block))
        cap = table.width
        table = fill(period+cap, Copies(1 << (2*m), table))
        for r, gain in enumerate(reversed(w[:m])):
            pivot = (period << r) + (cap << (2*r)) + gain
            span = (period << (r+1)) + (cap << (2*r+2))
            table = fill(span, Copies(2, fill(pivot, table)))
        return table, train(1 << m, period, self.start)

    def reference(self, i: int) -> int:
        """Circuit oracle for tests. The word compiler does not call this."""
        if not 0 <= i < 1 << self.inputs:
            raise IndexError(i)
        v = [(i >> j) & 1 for j in reversed(range(self.inputs))]
        for a, b in self.gates:
            x = a < len(v) and v[a]
            y = b < len(v) and v[b]
            v.append(int(not (x or y)))
        return v[self.output] if self.output < len(v) else 0


def _rank(tree):
    if tree[0] == "both":
        return 1+max(_rank(tree[1]), _rank(tree[2]))
    if tree[0] == "neg":
        return _rank(tree[1])
    return 0


def quantified(matrix: str, moves: list[tuple[str, str]]) -> Circuit:
    """NOR printer of SuccinctComplexCompiled. Only local tables are visited."""
    tree = balanced.parse(matrix)
    k = 5+2*_rank(tree)
    d = 4*len(moves)+k
    m = d+3
    slots = list(balanced.commands(tree, invert=False))
    names = sorted({x for x, _, _ in slots if x is not None} | {x for _, x in moves})
    states = [None]+[(x, inv, op) for x, inv in
                     [(None, False), *product(names, (False, True))]
                     for op in addressed.OPS]
    slots += [(None, False, "I")] * (5*len(slots)+1)
    slots += [None] * ((1 << k)-len(slots))
    # The first reference is absent when read, so this pair writes 1 and 0.
    gates = [(m, m), (m, m)]

    def mux(i, choices):
        if len(choices) == 1:
            n = m+len(gates)
            gates.extend(((choices[0], choices[0]), (n, n)))
            return n+1
        middle = len(choices)//2
        a = mux(i+1, choices[:middle])
        b = mux(i+1, choices[middle:])
        n = m+len(gates)
        gates.extend(((i, i), (i, a), (n, b), (n+1, n+2)))
        return n+3

    def letter(s):
        if s is None:
            return "I"
        x, inv, op = s
        return op if x is None or inv else "I"

    pins = {s: mux(d, [m+int(b == "0") for b in SPELL[letter(s)]]) for s in states}

    def advance(s, name, action):
        if s is None or action == "-":
            return None
        if action in addressed.OPS:
            return None, False, action
        x, inv, op = s
        if x == name:
            return None, False, op if (action == "R") ^ inv else "I"
        return s

    for j, (kind, name) in enumerate(moves):
        cmd = addressed.CODE[{"all": "AND", "exists": "OR"}[kind]]+"---"
        pins = {s: mux(4*j, [pins[advance(s, name, t)] for t in cmd]) for s in states}
    out = mux(4*len(moves), [pins[s] for s in slots])
    return Circuit(m, tuple(gates), out)


@lru_cache(maxsize=4)
def _tile(data_sheet: bool, b: int):
    if data_sheet:
        return "".join(finger.BLOCKS[int(x)] for x in fields(b, 0))
    mask = ["0"]*RECORD
    for j in range(5, 9):
        mask[finger.WIDTH*j+finger.PIN] = str(b)
    return "".join(mask)


@lru_cache(maxsize=8)
def _literal(data_sheet: bool, bits: str):
    return Lit("".join(_tile(data_sheet, int(b)) for b in bits)[::-1])


def sheet(data_sheet: bool, word: Word) -> Word:
    """Substitute physical fields and reverse into increasing site order."""
    todo = [(word, False)]
    done = []
    while todo:
        x, finish = todo.pop()
        if isinstance(x, Lit):
            done.append(_literal(data_sheet, x.bits))
        elif not finish:
            todo.append((x, True))
            if isinstance(x, Copies):
                todo.append((x.block, False))
            else:
                todo.extend(((x.right, False), (x.left, False)))
        elif isinstance(x, Copies):
            done.append(Copies(x.count, done.pop()))
        else:
            done.append(Join(done.pop(), done.pop()))
    head = finger.START if data_sheet else "0"*len(finger.START)
    tail = finger.BLOCKS[0] if data_sheet else "0"*finger.WIDTH
    return Join(Lit(tail[::-1]), Join(done.pop(), Lit(head[::-1])))


def expand(word: Word) -> str:
    """For small physical replays only. Skip all zero-count subtrees."""
    todo, result = [word], []
    while todo:
        x = todo.pop()
        if not x.width:
            continue
        if isinstance(x, Lit):
            result.append(x.bits)
        elif isinstance(x, Copies):
            todo.extend([x.block]*x.count)
        else:
            todo.extend((x.right, x.left))
    return "".join(result)


def _chunks(word: Word):
    """Yield literal chunks east to west, with only a stack of repeat counts."""
    todo = [(word, 1)]
    while todo:
        w, count = todo.pop()
        if count == 0 or w.width == 0:
            continue
        if count > 1:
            todo.append((w, count-1))
        if isinstance(w, Lit):
            yield w.bits[::-1]
        elif isinstance(w, Copies):
            todo.append((w.block, w.count))
        else:
            todo.extend(((w.left, 1), (w.right, 1)))


class _Reader:
    def __init__(self, word):
        self.parts = _chunks(word)
        self.pending = ""

    def take(self, width):
        while len(self.pending) < width:
            chunk = next(self.parts, None)
            if chunk is None:
                raise ValueError("short sheet")
            self.pending += chunk
        value, self.pending = self.pending[:width], self.pending[width:]
        return value


@dataclass(frozen=True, slots=True)
class Patch:
    data: Word
    mask: Word

    @classmethod
    def print(cls, u: Word, v: Word):
        if u.width != v.width:
            raise ValueError("unequal record counts")
        return cls(sheet(True, u), sheet(False, v))

    def __post_init__(self):
        body = self.data.width - len(finger.START) - finger.WIDTH
        if self.mask.width != self.data.width or body < 0 or body % RECORD:
            raise ValueError("bad sheet width")

    @property
    def records(self):
        return (self.data.width - len(finger.START) - finger.WIDTH)//RECORD

    @property
    def tick(self):
        return 12+finger.TICKS*(10*self.records+1)

    @property
    def site(self):
        return -23-2806*(10*self.records+1)

    def at(self, site):
        j = self.data.width+site-1
        return bit(self.data, j) | bit(self.mask, j) if j >= 0 else 0

    def row(self):
        # Materialize the two raw physical sheets, independently of the logic.
        data, mask = expand(self.data), expand(self.mask)
        return Row("".join(max(a, b) for a, b in zip(data, mask, strict=True)), 1-len(data))

    def validate(self):
        """Polynomial-space template check and answer, without simulating Rule 30.

        This is a predictor for the two raw sheets. It is never used to
        initialize the orbit. The runtime is linear in expanded records
        times the traversal cost per record.
        """
        data, mask = _Reader(self.data), _Reader(self.mask)
        if data.take(36) != finger.START or mask.take(36) != "0"*36:
            raise ValueError("bad header")
        state = 2
        for _ in range(self.records):
            d, m = data.take(RECORD), mask.take(RECORD)
            a = int(d[4*finger.WIDTH+finger.PIN])
            b = int(m[5*finger.WIDTH+finger.PIN])
            if d != _tile(True, a) or m != _tile(False, b):
                raise ValueError("bad record")
            for c in fields(a, b):
                state = finger.UPDATE[int(c)][state]
        if (data.take(finger.WIDTH) != finger.BLOCKS[0]
                or mask.take(finger.WIDTH) != "0"*finger.WIDTH):
            raise ValueError("bad final field")
        return int(finger.UPDATE[0][state] == 2)

    def replay(self, backend="auto"):
        if not EXE.is_file() or backend not in ("auto", "avx512", "avx2"):
            raise RuntimeError("build orbit_fast and choose an AVX backend")
        used, out = sample(self.row(), [(self.tick, self.site, 1)], backend)
        if used not in ("avx512", "avx2"):
            raise RuntimeError("AVX backend required")
        return used, int(out[0])


def main():
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("matrix", nargs="?", default="x")
    parser.add_argument("moves", nargs="*", help="e.g. all:x exists:y")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2"), default="auto")
    parser.add_argument("--replay", action="store_true", help="small independent physical examples")
    args = parser.parse_args()
    circuit = quantified(args.matrix, [tuple(x.split(":", 1)) for x in args.moves])
    u, v = circuit.words()
    panel = Patch.print(u, v)
    print(circuit.inputs, "address bits,", len(circuit.gates), "NOR gates")
    print("Sheet code bits", coded_size(panel.data), coded_size(panel.mask))
    print("Bit lengths of patch width, tick, absolute site",
          panel.data.width.bit_length(), panel.tick.bit_length(), abs(panel.site).bit_length())
    for j in sorted({0, 1, (1 << circuit.inputs)-1}):
        i = circuit.start+j*circuit.stride
        p = -36-i*RECORD-4*finger.WIDTH-finger.PIN
        print("Active data pin", j, panel.at(p))
    if args.replay:
        for x, y in (("0101", "1011"), ("0001", "1011"), ("0101", "1111")):
            small = Patch.print(Lit(x), Lit(y))
            print(x, y, small.replay(args.backend), "at", small.tick, small.site)


if __name__ == "__main__":
    main()
