"""Check Swift's periodic base-nine addresses with an external queue of dates.

Only the 5- and 8-tick header contacts use raw Rule 30 here. The enormous
dates are integers. For an actual two-turn orbit see penta_toll_swift.py.
"""
from argparse import ArgumentParser
from collections import deque
from functools import cache
from typing import NamedTuple

from research.penta.counter.penta_counter import TRANSFER, alphabet, encode
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD
from research.penta_toll_swift.overview.penta_toll_swift import KEYS, PACKETS, PAIR, STATES, halfway
from research.penta.triad.penta_triad import Token, alert, base, emit, toggle
from research.general.recurrent.recurrent import _evolve


def panel(program, token):
    """Select a header and three static labels independently of the live phase."""
    low, high = (emit(program, q, token) for q in (False, True))
    if alert(program, token):
        return "stop", (token, token, token)
    if len(low) == 3 and low == high:
        return "triple", low
    arms = {(0, 0): "skip", (1, 0): "oneLow", (0, 1): "oneHigh", (1, 1): "choose"}
    mode = arms[len(low), len(high)]
    return mode, (token, high[0] if high else token, low[0] if low else token)


@cache
def contacts(mode, q, b):
    """Read the same sites as Key.raw, including the second turn's own packet."""
    i = 2*int(q)+int(b)
    first, second = PAIR[mode]
    x = (PACKETS[STATES[i]] << 19) | KEYS[first][0]
    y = (PACKETS[halfway(mode)[i]] << 19) | KEYS[second][0]
    return (_evolve(x, 5) >> 13 & 1, _evolve(x, 8) >> 10 & 1, _evolve(y, 8) >> 10 & 1)


class Nine:
    def __init__(self, program, dummy=None):
        if not program:
            raise ValueError("expected a finite controller with at least one label")
        self.program = program
        self.tokens = tuple(Token(layer, a) for a in alphabet(len(program))
                            for layer in ("base", "relay", "clear"))
        self.index = {a: i for i, a in enumerate(self.tokens)}
        self.dummy = self.tokens[0] if dummy is None else dummy
        self.depth = len(self.tokens).bit_length()
        self.period = 9**(2*self.depth+2)

    def root(self, token):
        """A binary index, least significant bit first, then two frame ends."""
        n = self.index[token]
        j = 0
        for _ in range(self.depth):
            j = 9*j + (n & 1)
            n >>= 1
        return 81*j+20

    def seed_bit(self, word, j):
        """Exactly one high per period in the finite preload for the fixed line."""
        if j < 0:
            raise ValueError("negative slot")
        block, offset = divmod(j, self.period)
        i = block - len(word)
        return 0 <= i < len(word) and offset == self.root(word[i])

    def line(self, k):
        """Destination of tap k. The delay is independent of the initial word."""
        if k < 0:
            raise ValueError("negative tap")
        return self.period + 3*k + self.read(k // 3)[1]

    def _decode(self, j):
        n = 0
        for _ in range(self.depth):
            n = 2*n + (j % 3 == 1)
            j //= 9
        return self.tokens[n] if n < len(self.tokens) else self.dummy

    def _walk(self, a, j, n):
        taps = []
        for _ in range(n):
            taps.append(j % 9 // 3)
            j //= 9
        for tap in reversed(taps):
            a = panel(self.program, a)[1][tap]
        return a

    def permit(self, j):
        """A double marker or one of the three eligible children of a framed slot."""
        if j < 0:
            raise ValueError("negative slot")
        if j % 81 == 20:
            return True
        z = j // 9
        for _ in range(self.depth+1):
            if z % 3 == 2:
                return j % 3 == self.read(j // 9)[1]
            z //= 9
        return False

    def installation(self, n):
        """A finite prefix of the periodic western program for raw replay."""
        if n < 0:
            raise ValueError("negative slot count")
        program, opened = [], []
        for j in range(n):
            a, _ = self.read(j)
            program.append((panel(self.program, a)[0], toggle(self.program, a)))
            opened.append(self.permit(j+1))
        return tuple(program), tuple(opened)

    def read(self, j):
        """Decode from the slot number alone. The caller need not reduce modulo R."""
        if j < 0:
            raise ValueError("negative slot")
        z = j
        for age in range(self.depth+1):
            if z % 3 == 2:
                break
            z //= 9
        else:
            return self.tokens[0], 2
        if z // 9 % 3 == 2:
            seed = self._decode(z // 81)
        else:
            seed = self._walk(self._decode(z // 9), z, self.depth+1)
        trit = 2 if age == self.depth else self.index[seed] >> age & 1
        return self._walk(seed, j, age), trit


class Frame(NamedTuple):
    """Relative high dates in one width-D pass, with no absolute time or labels."""
    width: int
    phase: bool
    dates: tuple[int, ...]

    @classmethod
    def start(cls, code, pc, x, y):
        initials = base(encode(pc, x, y))
        return cls(code.period*(1+8*len(initials)), False,
                   tuple(i*code.period+code.root(a) for i, a in enumerate(initials)))

    def turn(self, code):
        """Consume D slots. Subtract D from all new dates, preserving their labels."""
        if self.width <= 0 or self.width % code.period:
            raise ValueError("a frame must span a positive number of whole periods")
        q, last = self.phase, 0
        reports, dates = [], []
        for j in self.dates:
            if not last < j < self.width or not code.permit(j):
                raise ValueError("expected ordered, enabled interior dates")
            a, trit = code.read(j)
            mode, _ = panel(code.program, a)
            if halfway(mode)[2*int(q)+1] == 2:
                reports.append(2*PERIOD*j + ANCHOR)
            dates.extend(9*j+3*i+trit for i, high in enumerate(contacts(mode, q, True)) if high)
            q ^= toggle(code.program, a)
            last = j
        return Frame(9*self.width, q, tuple(dates)), tuple(reports)


class Event(NamedTuple):
    slot: int
    token: Token
    phase: bool
    sent: tuple
    alarm: int | None
    pending: int


def service(code, pc, x, y, visits, *, fixed=False):
    """The queue carries slot numbers only. Gaps are silent and preserve the phase."""
    initial = base(encode(pc, x, y))
    start = len(initial) if fixed else 0
    offset = code.period if fixed else code.period * len(initial)
    pending = deque(code.period*(start+i) + code.root(a) for i, a in enumerate(initial))
    q = False
    for _ in range(visits):
        j = pending.popleft()
        a, trit = code.read(j)
        mode, _ = panel(code.program, a)
        lamps = contacts(mode, q, True)
        dates = tuple(offset+9*j+3*i+trit for i, high in enumerate(lamps) if high)
        alarm = 2*PERIOD*j+ANCHOR if halfway(mode)[2*int(q)+1] == 2 else None
        pending.extend(dates)
        q ^= toggle(code.program, a)
        yield Event(j, a, q, dates, alarm, len(pending))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--visits", type=int, default=125)
    parser.add_argument("--x", type=int, default=1)
    parser.add_argument("--fixed", action="store_true", help="delay the preload, fix the line")
    args = parser.parse_args()
    machine = Nine(TRANSFER)
    events = list(service(machine, 0, args.x, 0, args.visits, fixed=args.fixed))
    hits = [(i, e.alarm) for i, e in enumerate(events) if e.alarm is not None]
    print("period", machine.period, "visits", len(events), "reports", len(hits),
          "first (visit, tick)", hits[0] if hits else None)
