"""A fixed 16-site first report from a table for the entire initial row.

The only variable cells are positive command pins. The same bit order
is used throughout each diagram. Running the orbit calls the native
Rule 30 engine without passing the expected answer or an input clock.
"""
from dataclasses import dataclass
from functools import cached_property

from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from .binary import Bits, alarm, finger
from .patch import H, PIN, W, Patch, tests

MODULUS = 67102  # lcm(9586, 14)
EXTRA = 18


@dataclass(frozen=True)
class Layout:
    m: int

    def __post_init__(self):
        if self.m < 0:
            raise ValueError("expected a nonnegative command address width")

    @cached_property
    def n(self):
        return 1 << self.m

    @cached_property
    def pad(self):
        return 13*(1+565*self.n) % 20

    @cached_property
    def epochs(self):
        return (1+565*self.n+3*self.pad)//20

    @cached_property
    def wall(self):
        return H+W*self.n+756+56*self.pad

    @cached_property
    def anchor(self):
        return self.wall+25282  # native position of the 15-site bell is -10984

    @cached_property
    def edge(self):
        return self.wall+100345+168*(4*self.epochs+9)

    @cached_property
    def limits(self):
        return H, W*self.n, H+W*self.n, self.wall+18844+4, self.edge

    @cached_property
    def short(self):
        supply = alarm.chain(5)+"0000"*self.pad+alarm.rotor.scan.MEDIUM.front+"1"
        s = "".join(finger.PHASE[int(t)] for t in supply)+finger.PHASE[0][:4]
        if len(s) != self.limits[3]-self.limits[2] or len(s) > 20668:
            raise AssertionError("unexpected bounded transition")
        return s

    def required(self, cmp, r):
        """The fixed cell value or None at a command pin."""
        if cmp[0] < 0:
            return int(finger.START[r])
        if cmp[2] < 0:
            if r % W == PIN and cmp[1] < 0:
                return None
            return int(finger.BLOCKS[0][(r-H) % W])
        if cmp[3] < 0:
            return int(self.short[(r-self.limits[2]) % MODULUS])
        if cmp[4] < 0:
            return int(finger.PHASE[0][(r-self.wall-18844) % 14])
        return int(cmp[4] == 0)


class Race(Patch):
    """Lift an m-bit command table to the m+18 bit raw table."""
    @cached_property
    def layout(self):
        return Layout(self.m)

    @property
    def length(self):
        return self.m+EXTRA

    start = (0, 0, 0, (0,)*5)

    def step(self, i, state, b):
        s, carry, r, cmp = state
        low = self.commands.low_first
        k = i if low else self.length-1-i
        cmp = tests(self.layout.limits, low, k, cmp, b)
        if not low:
            digit = (2*(r % W)+b)//W
            r = (2*r+b) % MODULUS
            if i >= EXTRA:
                s = self.commands.layers[i-EXTRA][s][digit]
        else:
            r = (r+(b << i)) % MODULUS
            if i == 0:
                carry = PIN//2
            elif i <= self.m:
                digit = (b-carry) % 2
                carry = (carry+(W//2)*digit-b)//2
                s = self.commands.layers[i-1][s][digit]
            else:
                carry = 0
        return s, carry, r, cmp

    def finish(self, state):
        s, _, r, cmp = state
        fixed = self.layout.required(cmp, r)
        return self.commands.output[s] if fixed is None else fixed


def evaluate(raw: Bits):
    """Reject malformed templates and decide the first report from raw tables."""
    if len(raw.layers) < EXTRA:
        return 0
    layout = Layout(len(raw.layers)-EXTRA)
    limits = layout.limits
    if raw.low_first:
        state = 2
        for j, b in enumerate(raw.stream()):
            fixed = layout.required(tuple(j-k for k in limits), j % MODULUS)
            if fixed is None:
                state = finger.UPDATE[b][state]
            elif fixed != b:
                return 0
        return int(state != 2)
    # Restrict to reachable states of the product with the template checker.
    states = [(0, 0, (0,)*5)]
    graph = []
    for i, layer in enumerate(raw.layers):
        new, rows = {}, []
        for s, r, cmp in states:
            pair = []
            for bit in (0, 1):
                signs = tests(limits, False, len(raw.layers)-1-i, cmp, bit)
                x = (layer[s][bit], (2*r+bit) % MODULUS, signs)
                pair.append(new.setdefault(x, len(new)))
            rows.append(pair)
        graph.append(rows)
        states = list(new)
    effects = []
    for s, r, cmp in states:
        fixed = layout.required(cmp, r)
        if fixed is None:
            effects.append(finger.UPDATE[raw.output[s]])
        elif raw.output[s] != fixed:
            return 0
        else:
            effects.append((0, 1, 2, 3, 4))
    for rows in reversed(graph):
        effects = [tuple(effects[b][s] for s in effects[a]) for a, b in rows]
    return int(effects[0][2] != 2)


def install(raw: Bits):
    layout = Layout(len(raw.layers)-EXTRA)
    return Row("".join(map(str, raw.stream()))[::-1], layout.anchor+1-raw.size)


def scan(row, backend="auto"):
    """Read one orbit with a fixed local first-report rule.

    The finite scan bound follows from the encoded length and is only
    needed to allocate a native cone. Unrelated rows may have no report.
    """
    anchor = row.start+len(row.data)-1
    stop = Layout((len(row.data)-1).bit_length()-EXTRA).edge-anchor-10985
    engine, t = first(row, alarm.BELL, stop, backend, site=alarm.LEFT)
    if t is None:
        return engine, None, None, None
    _, (word, output) = sample(row, [(t, alarm.LEFT-1, 16), (t+1, alarm.LEFT, 1)], engine)
    return engine, t, word, int(output)
