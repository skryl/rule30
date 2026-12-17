"""Two independent unary fields on a fixed 144-phase cyclic tag table.

Check ordinary tag dynamics for supplied masks. A separate tiny example
validates the physical cut, offset search and stationary read mechanism.
The proved full-size search and raw arrays are far too large to replay.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.abacus.compass_abacus import compile_table, datum
from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.station.compass_queue_station import PANEL, Request, bare, evolve, replay
from research.general.rule30.rule30 import binary

SOURCE = (("dec", "a", 2, 1), ("dec", "b", 3, 0),
          ("dec", "b", 4, 3), ("inc", "a", 3))
TABLE = compile_table(SOURCE)
PERIOD = len(TABLE.rules)
D = datum(SOURCE)
BLOCK = D*6
WORK = "1"+"0"*(PERIOD-1)


def factors(x):
    """Return the count of simultaneous factors of two and three."""
    if x <= 0:
        raise ValueError("positive amount required")
    m = 0
    while x % 6 == 0:
        m += 1
        x //= 6
    return m, x


def packet(k, z):
    if not 0 <= z <= k:
        raise ValueError("packet overflow")
    return BLOCK*z+"0"*(PERIOD*(k-z))


@dataclass(frozen=True)
class Shape:
    n: int
    mask: str

    def __post_init__(self):
        if self.n < 0 or "1" not in binary(self.mask):
            raise ValueError("nonnegative bound and positive mask required")

    @property
    def count(self):
        return self.mask.count("1")

    @property
    def scale(self):
        return (3 if factors(self.count)[1] % 2 else 2)**(self.n+1)

    @property
    def target(self):
        return 6**(len(self.mask)+2*(self.n+1))

    @property
    def capacity(self):
        return 3**(self.n+1)*(self.n+1)

    def amount(self, a, b):
        if not 0 <= b <= a <= self.n:
            raise ValueError("expected 0 <= b <= a <= n")
        return self.target+self.count*self.scale*(a-b)

    def left(self, a):
        chunk = packet(self.capacity, self.scale*a)
        return "".join(chunk if bit == "1" else "0"*len(chunk) for bit in self.mask)

    def right(self, b):
        return packet(self.target, self.target-self.count*self.scale*b)+"10"

    def compare(self, a, b):
        """Verify the shift by looking just at the varying left field."""
        self.amount(a, b)
        base = 8**(PERIOD*self.capacity)
        step = sum(base**i for i, x in enumerate(self.mask) if x == "1")

        def digit(v):
            return launch(0, packet(self.capacity, v*self.scale))

        d = digit(a)-digit(b)
        diff = launch(0, self.left(a))-launch(0, self.left(b))
        if not 0 <= d < 2*base or diff != d*step or (d > 0) != (a > b):
            raise AssertionError("initial clock shift")
        return diff.bit_length()


@dataclass(frozen=True)
class History:
    original: int
    work: int
    amounts: tuple
    pops: int
    empty: bool


def visit(shape, a, b):
    """Read all ordinary appendant positions. Build each pass in bulk."""
    amount = shape.amount(a, b)
    word = shape.left(a)+shape.right(b)
    original = len(word)
    phase = pops = 0

    def consume():
        nonlocal word, phase, pops
        # Every pass removes precisely its initial word. Its successor
        # is the ordered concatenation of all triggered appendants.
        if not word:
            raise AssertionError("early empty")
        emitted = []
        i = word.find("1")
        while i >= 0:
            slot = (phase+i) % PERIOD
            if slot == PERIOD-1:
                raise AssertionError("early terminal mark")
            emitted.append(TABLE.rules[slot])
            i = word.find("1", i+1)
        pops += len(word)
        phase = (phase+len(word)) % PERIOD
        word = "".join(emitted)

    consume()
    if phase != 2 or word != WORK*(3*amount)+TABLE.rules[0]:
        raise AssertionError("first pass")
    consume()
    pc, z = 1, 3*amount
    path = []
    while True:
        if (phase, word) != (4*pc, D*z+"10"):
            raise AssertionError(("node", pc, z))
        path.append((pc, z))
        if pc == 4:
            consume()
            if word != "0"*(PERIOD-phase-1)+"1" or TABLE.rules[-1]:
                raise AssertionError("stop routine")
            pops += len(word)
            if pops % PERIOD or a != b:
                raise AssertionError("wrong stop")
            return History(original, amount, tuple(path), pops, True)
        if pc == 3 and path[-3:] == [(3, z//4), (3, z//2), (3, z)]:
            if a <= b:
                raise AssertionError("wrong doubling branch")
            return History(original, amount, tuple(path), pops, False)
        consume()
        consume()
        if pc == 3:
            z *= 2
        elif pc == 0:
            pc, z = (2, z) if z % 2 else (1, z//2)
        elif pc == 1:
            pc, z = (3, z) if z % 3 else (0, z//3)
        elif pc == 2:
            pc, z = (4, z) if z % 3 else (3, z//3)


def offset(k, differences):
    """Search one period of a small blank panel for a separating offset."""
    x = evolve(bare(k), PANEL.P << (k+2))
    period = 2 << k
    seq = []
    for _ in range(period):
        seq.append(x & 1)
        x = evolve(x, PANEL.P)
    return next(i for i in range(period)
                if seq[i] and not any(seq[(i+d) % period] for d in differences))


class Small(Request):
    """Reduced confirmation with copy-one, an emptying 0 and a live 1."""

    @property
    def capture(self):
        d = launch(0, "1")-launch(0, "0")
        age = (1 << (self.k+2))+offset(self.k, [d])
        return PANEL.P*(age-launch(0, "0"))

    def pulse(self, v):
        """The terminal rank itself lights on both at their own panel ages."""
        t = (1 << self.k)-launch(0, self.tape(v))
        x = evolve(bare(self.k), PANEL.P*launch(0, self.tape(v)))
        return PANEL.P*t, evolve(x, PANEL.P*t) & 1, evolve(x, self.capture) & 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    s = Shape(1, "1")
    for a, b in ((0, 0), (1, 1), (1, 0)):
        print("tag", a, b, visit(s, a, b))
    small = Small()
    for bit in (0, 1):
        print("small copy-one", bit, small.pulse(bit))
    if args.replay:
        print(replay(small, args.backend, diagnostic=True))
