"""All five stationary labels during unmodified fixed-cost Rule 30 programs."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import INITIAL, _mode, _read, literal, tape
from research.double_tape_pent.arithmetic.double_tape_pent_arithmetic import bank
from research.double_tape.three_report.double_tape_three_report import WEST
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.watch_head.fork.watch_head_fork import undo

EXPANDED = (6762830237992197440, 7593492896783680, 17454550738738496,
            1115178816838976, 1843201846877504)
LENGTH = (64, 53, 58, 54, 53)


def cut(t):
    return 10*t - 101*((t+6)//5) - 44


@lru_cache(maxsize=5)
def detector(q):
    if q not in range(5):
        raise ValueError("expected a label 0 through 4")
    prefix = "".join(str(stock(j)) for j in range(-4440, -61))
    return prefix + "0111011" + f"{EXPANDED[q]:0{LENGTH[q]}b}"[::-1]


@lru_cache(maxsize=6)
def lower(program, backend):
    """Pure terminal stock. Only the supplied commands enter the tape."""
    inner = tape(program, backend)
    t = len(inner)
    size = -cut(t)-2-t
    stripe = "".join(str(stock(-size-2+i)) for i in range(101))
    tail = (stripe*((size+100)//101))[:size]
    if not t:
        return tail
    x = packed(inner) | (INITIAL[0] << t)
    edge = bytearray(t)
    for i in range(t):
        edge[i] = 48 + (x & 3)
        x ^= (x >> 1) | (x >> 2)
    return undo(t, tail, edge.decode(), backend) + inner


@dataclass(frozen=True)
class Installation:
    row: Row
    cost: int
    count: int

    @property
    def site(self):
        return -4844 - 6*self.cost

    @property
    def period(self):
        return 5836 + 73*self.cost

    @property
    def elapsed(self):
        return 988 + 13*self.cost

    @property
    def end(self):
        return self.period*self.count

    def labels(self, *, flips=(), backend="auto"):
        """Read every actual return from the multitime station signature."""
        windows = [w for i in range(self.count+1) for w in _mode(self.period*i)]
        it = iter(sample(self.row, windows, backend, flips=flips)[1])
        return [_read(it)[0] for _ in range(self.count+1)]

    def events(self, through=None, *, flips=()):
        """Compare each complete contiguous pattern at every tick."""
        if through is None:
            through = self.end + 404
        _natural(through)
        width = 4386 + max(LENGTH)
        edits = {}
        for t, j in flips:
            _natural(t)
            if t <= through and self.site-through+t <= j < self.site+width+through-t:
                edits[t] = edits.get(t, 0) ^ (1 << (j-self.site+through-t))
        words = tuple(((1 << len(detector(q))) - 1, packed(detector(q))) for q in range(5))
        x = packed(cone(self.row, self.site-through, self.site+width+through))
        hits = []
        for t in range(through+1):
            if t in edits:
                x ^= edits[t]
            word = x >> (through-t)
            for q, (mask, code) in enumerate(words):
                if word & mask == code:
                    hits.append((t, q))
            x ^= (x >> 1) | (x >> 2)
        return hits


def patch(program, state, *, backend="auto"):
    """Supply certified five-state devices of one common cost through 40."""
    program = tuple(program)
    if type(state) is not int or state not in range(5):
        raise ValueError("expected a station state")
    k = len(program[0].commands) if program else 0
    if k > 40 or any(len(p.commands) != k for p in program):
        raise ValueError("expected one common cost of at most forty")
    prefix = lower(program, backend)
    row = Row(prefix+f"{INITIAL[state]:046b}"[::-1], -2-len(prefix), WEST, "0")
    part = Installation(row, k, len(program))
    if row.start != cut(part.end):
        raise AssertionError("incorrect stock cut")
    return part


def drive(original, actual):
    """Point edits implementing a substituted literal word."""
    if any(b not in (0, 1) for seq in (original, actual) for b in seq):
        raise ValueError("expected two bit sequences")
    return tuple((6201*i+533, -249) for i, (a, b) in enumerate(zip(original, actual, strict=True))
                 if a != b)


def literals(bits, state=0, *, backend="auto"):
    bits = tuple(bits)
    part = patch((literal(b) for b in bits), state, backend=backend)
    return part if bits else Installation(part.row, 5, 0)


def arithmetic(registers, state=4, *, backend="auto"):
    return patch((op for x in registers for op in bank(x)), state, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="1001")
    parser.add_argument("--drive")
    parser.add_argument("--state", type=int, choices=range(5), default=0)
    args = parser.parse_args()
    bits = tuple(map(int, args.bits))
    part = literals(bits, args.state)
    edits = () if args.drive is None else drive(bits, tuple(map(int, args.drive)))
    print("Patch length", len(part.row.data))
    print("Pin edits", edits)
    print("Station labels", part.labels(flips=edits))
    print("Detector events", part.events(flips=edits))
