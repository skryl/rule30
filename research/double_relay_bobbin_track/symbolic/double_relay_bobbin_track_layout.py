"""Random access to the finite common Track substitution word.

An alphabet letter is an integer in range(len(rows)). A symbol is its
place in the enlarged alphabet. A payload is a tuple of signed runs,
positive for ones and negative for zeros. All sizes count individual bits.
"""
from typing import NamedTuple

from research.double_relay.bobbin_weave_counter import double_relay_bobbin_weave_counter as counter


class Row(NamedTuple):
    kind: str
    flag: bool
    low: tuple[int, ...]
    high: tuple[int, ...]


PAIRS = ((False, False), (True, False), (False, True))
AUX = (tuple((p, True, False, PAIRS[1]) for p in ("start", "check"))
       + tuple(("split", a, False, t) for t in PAIRS for a in (False, True))
       + tuple((p, a, d, t) for p in ("feed", "finish") for t in PAIRS for a, d in PAIRS))
RANK = {v: i for i, v in enumerate(AUX)}


def index(c):
    """Small.index after Small.shrink. Reject a cell outside the invariant."""
    place = PAIRS.index((c.first, c.middle))
    state = c.phase, c.active, c.digit, c.test
    if state not in RANK or c.pc < 0:
        raise ValueError("unencodable cell")
    return 312*c.pc + 104*place + 52*c.x + 26*c.y + RANK[state]


def letter(i):
    """Small.expand after Small.letter."""
    if i < 0:
        raise ValueError("negative letter")
    phase, a, d, t = AUX[i % 26]
    return counter.Cell(i//312, phase, bool(i//52 % 2), bool(i//26 % 2),
                        *PAIRS[i//104 % 3], a, d, t)


def rows(table, full=False):
    """The entire finite Controller table including inaccessible cell states."""
    counter.validate(table, counter.State(0, 0, 0))

    code, decode, size = (counter.code, counter.decode, 1280) if full else (index, letter, 312)

    def row(c):
        def out(b):
            return tuple(code(d) for d in counter.output(table, b, c))
        return Row(counter.kind(table, c), counter.flag(table, c), out(False), out(True))

    return tuple(row(decode(i)) for i in range(size*len(table)))


def mark(word):
    return tuple(4+3*x+(i == 0) for i, x in enumerate(word)) + (2,)


class Layout:
    """Track.Alphabet over the given controller. No initial tape is needed."""

    def __init__(self, table):
        self.table = tuple(table)
        if not self.table:
            raise ValueError("empty alphabet")
        for row in self.table:
            if row.kind not in ("halt", "localStep", "prefix", "broadcast"):
                raise ValueError("unknown kind")
            if any(not 0 <= i < len(self.table) for i in (*row.low, *row.high)):
                raise ValueError("letter outside alphabet")
        self.symbols = range(3*len(self.table)+3)
        b = self.B = 2 << (len(self.symbols)-1).bit_length()
        self.lanes = {"even": (8*b, 4*b), "odd": (8*b, 0),
                      "before": (16*b, 8*b), "after": (16*b, 6*b),
                      "stop": (2*b, b), "rest": (2*b, b//2)}
        self.width = tuple(self._width(s) for s in self.symbols)
        self.N = 16*b*max(sum(self.width[t]+1 for t in self._parts(l, s))
                          for l in self.lanes for s in self.symbols if self.ok(l, s))
        self._payload = {}

    def _width(self, s):
        if s == 0:
            return 0
        if s == 2:
            return 18*self.B
        extra = 0
        if s >= 3 and s % 3:
            row = self.table[s//3-1]
            if row.kind == "halt" and s % 3 == 2:
                extra = self.B//2
            elif row.kind == "prefix" and row.flag:
                extra = 4*self.B
            elif row.kind == "broadcast" and row.flag:
                extra = 2*self.B
        return 16*self.B+extra

    def ok(self, lane, s):
        if not s:
            return True
        if s < 3:
            return lane not in ("odd", "before")
        return lane != ("before" if self.table[s//3-1].kind == "prefix" else "odd")

    def _parts(self, lane, s):
        if s < 3:
            return 1, max(1, s)
        x = s//3-1
        row = self.table[x]
        bit = ((lane == "odd") ^ row.flag if row.kind == "prefix" else
               row.kind == "broadcast" and lane in ("before", "after"))
        out = row.high if bit else row.low
        left = 3+3*(out[0] if out else x)
        if s % 3 == 0:
            return left, left
        if not out:
            return 1, 1
        return (left, *(4+3*y+(i == 0 and s % 3 == 2) for i, y in enumerate(out)))

    def payload(self, lane, s):
        """Exact requested bits after removing the frame's pure-zero slots."""
        if s not in self.symbols or not self.ok(lane, s):
            raise ValueError("unused lane")
        key = lane, s
        if key in self._payload:
            return self._payload[key]
        m, offset = self.lanes[lane]
        n = self.N//m
        if lane in ("stop", "rest"):
            runs = (-n,)
        elif s == 0:
            runs = (n,)
        else:
            i = (s+m-1-offset)//m
            j = (self.width[s]-s+m-1-(offset-s) % m)//m
            left, *right = self._parts(lane, s)
            extra = n+i+j-sum(self.width[t]+1 for t in (left, *right))
            if i > left or j > self.width[right[-1]]-right[-1] or extra < 0:
                raise AssertionError("insufficient space for payload")
            data = [i-left, 1, left-self.width[left], extra]
            for t in right:
                data.extend((-t, 1, t-self.width[t]))
            data[-1] += j
            runs = tuple(v for v in data if v)
        if sum(map(abs, runs)) != n:
            raise AssertionError("payload length")
        self._payload[key] = runs
        return runs

    def _candidates(self, m, z):
        for lane, (stride, offset) in self.lanes.items():
            if stride % m == 0:
                s = (offset-z) % m
                if s in self.symbols and self.ok(lane, s):
                    yield lane, s

    def pick(self, m, z):
        """Return a complete requested lane at residue z in the common word."""
        for lane, s in self._candidates(m, z):
            if self.lanes[lane][0] == m:
                return self.payload(lane, s)
        raise ValueError("selection is outside the packed layout")

    def bit(self, i):
        """Random access, also defined on unused sites and shared all-high sites."""
        if not 0 <= i < self.N:
            raise IndexError(i)
        for lane, (m, off) in self.lanes.items():
            s = (off-i) % m
            if s in self.symbols and self.ok(lane, s):
                k = i//m
                for r in self.payload(lane, s):
                    if k < abs(r):
                        return int(r > 0)
                    k -= abs(r)
                raise AssertionError("missing bit")
        return 0

    @property
    def lengths(self):
        """Lengths of the eight literal cyclic-tag appendants."""
        return (12, 12, 8, 8, 12, 8*self.N+4, 0, 0)

    def rule_bit(self, phase, i):
        if not 0 <= phase < 8 or not 0 <= i < self.lengths[phase]:
            raise IndexError((phase, i))
        if phase == 5:
            return int(i < 8*self.N and i % 8 == 2+self.bit(i//8))
        return int(i == (2, 3, 0, 1, 2)[phase])

    def prior_ones(self, m, z):
        """Population at residue z just before the odd-index substitution."""
        if m not in (self.B, 4*self.B, 8*self.B):
            raise ValueError("invalid prior stride")
        # Every nonzero lane stride is divisible by m. At junk the whole
        # before request lies in odd, so including it twice would overcount.
        return sum(r for lane, s in self._candidates(m, z)
                   if not (lane == "before" and s == 0)
                   for r in self.payload(lane, s) if r > 0)

    def literal(self, limit=10_000_000):
        """Materialize all bits for a small alphabet via interleaved slices."""
        if self.N > limit:
            raise ValueError("program too large to materialize")
        p = bytearray(b"0")*self.N
        for lane, (m, off) in self.lanes.items():
            for s in self.symbols:
                if self.ok(lane, s):
                    p[(off-s) % m::m] = b"".join((b"1" if r > 0 else b"0")*abs(r)
                                                  for r in self.payload(lane, s))
        return p.decode()
