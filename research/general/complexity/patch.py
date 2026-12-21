"""A binary decision diagram for every raw cell of a Rule 30 patch.

The output table has 15 extra address bits in the original bit order.
Cells are numbered westwards from zero. A table on either side of this
translation has precisely two outgoing arcs at each test.
"""
from dataclasses import dataclass

from research.general.rule30.rule30 import Row
from research.general.orbits.orbits import sample
from .binary import Bits, finger

H, W = len(finger.START), finger.WIDTH
PIN = H+finger.PIN


def bounds(m):
    n = 1 << m
    return H, W*n, H+W*(n+1)


def tests(limits, low_first, k, previous, bit):
    """Update three prefix/suffix comparisons. Values are -1, 0, 1."""
    result = []
    for b, c in zip(limits, previous):
        diff = bit-((b >> k) & 1)
        result.append((diff or c) if low_first else (c or diff))
    return tuple(result)


def required(cmp, r):
    """Return the required constant or None at an actual input pin."""
    if cmp[0] < 0:
        return int(finger.START[r])
    if cmp[2] >= 0:
        return 0
    if r == PIN and cmp[1] < 0:
        return None
    return int(finger.BLOCKS[0][(r-H) % W])


@dataclass(frozen=True)
class Patch:
    commands: Bits

    @property
    def m(self):
        return len(self.commands.layers)

    @property
    def length(self):
        return self.m+15

    start = (0, 0, 0, (0, 0, 0))

    def step(self, i, state, b):
        """Emit the next quotient bit without buffering the address."""
        s, c, odd, cmp = state
        low = self.commands.low_first
        k = i if low else self.length-1-i
        cmp = tests(bounds(self.m), low, k, cmp, b)
        if not low:
            digit, c = divmod(2*c+b, W)
            if i >= 15:
                s = self.commands.layers[i-15][s][digit]
        elif i == 0:
            c, odd = PIN//2, b
        elif i <= self.m:
            # c + 4793*digit = b + 2*next_c
            digit = (b-c) % 2
            c = (c+(W//2)*digit-b)//2
            s = self.commands.layers[i-1][s][digit]
        else:
            if i == self.m+1:
                c = -c
            c += b << (i-self.m-1)
        return s, c, odd, cmp

    def finish(self, state):
        s, c, odd, cmp = state
        r = (PIN+odd-1+(c << (self.m+1))) % W if self.commands.low_first else c
        fixed = required(cmp, r)
        return self.commands.output[s] if fixed is None else fixed

    def at(self, j):
        if not 0 <= j < 1 << self.length:
            raise IndexError(j)
        state = self.start
        for i in range(self.length):
            pos = i if self.commands.low_first else self.length-1-i
            state = self.step(i, state, (j >> pos) & 1)
        return self.finish(state)

    def tables(self):
        """Materialize the reachable table entries, never the actual row."""
        layers, states = [], [self.start]
        for i in range(self.length):
            new, rows = {}, []
            for x in states:
                rows.append(tuple(new.setdefault(self.step(i, x, b), len(new)) for b in (0, 1)))
            layers.append(tuple(rows))
            states = list(new)
        return Bits(self.commands.low_first, tuple(layers), tuple(map(self.finish, states)))


def evaluate(raw):
    """Test for the template and compute its answer. Reject malformed rows.

    The argument contains only binary address tables for the entire patch.
    For high-first addresses, compute all reachable prefix summaries once.
    Low-first addresses use polynomial workspace by streaming.
    """
    m = len(raw.layers)-15
    if m < 0:
        return 0
    limits = bounds(m)
    if raw.low_first:
        s = 2
        for j, b in enumerate(raw.stream()):
            fixed = required(tuple(j-v for v in limits), j % W)
            if fixed is None:
                s = finger.UPDATE[b][s]
            elif fixed != b:
                return 0
        return int(finger.UPDATE[0][s] == 2)

    states = [(0, 0, (0, 0, 0))]
    transitions = []
    for i, layer in enumerate(raw.layers):
        new, rows = {}, []
        for s, r, cmp in states:
            pair = []
            for b in (0, 1):
                x = (layer[s][b], (2*r+b) % W, tests(limits, False, m+14-i, cmp, b))
                pair.append(new.setdefault(x, len(new)))
            rows.append(pair)
        states = list(new)
        transitions.append(rows)
    effects = []
    for s, r, cmp in states:
        fixed = required(cmp, r)
        if fixed is None:
            effects.append(finger.UPDATE[raw.output[s]])
        elif fixed != raw.output[s]:
            return 0
        else:
            effects.append((0, 1, 2, 3, 4))
    for rows in reversed(transitions):
        effects = [tuple(effects[b][s] for s in effects[a]) for a, b in rows]
    return int(finger.UPDATE[0][effects[0][2]] == 2)


def run(raw, backend="auto"):
    """Run the actual patch. No validity check or virtual five-state machine."""
    if len(raw.layers) < 15:
        raise ValueError("expected at least 15 address layers")
    n = 1 << (len(raw.layers)-15)
    row = Row("".join(map(str, raw.stream()))[::-1], 1-raw.size)
    t, x = 12+finger.TICKS*(n+1), -23-2806*(n+1)
    engine, [value] = sample(row, [(t, x, 1)], backend)
    return engine, t, x, int(value)
