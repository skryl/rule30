#!/usr/bin/env python3
"""Independent binary loads, geometric countdowns and moving CNOT pulses."""
from argparse import ArgumentParser
from dataclasses import dataclass, replace
from functools import cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.geometric.double_tape_geometric import ENDPOINT, PERIOD, RIGHT_UNIT, initial17, stock58
from research.double_tape.rhythm.double_tape_rhythm import mount, observe
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

TOP = 201
DRIVER = packed(stock58(TOP, 202))


def _reference(operand, up):
    data = f"{initial17(operand, up):017b}"[::-1]
    return mount(Row(data, 184, right=stock58(TOP, 101)))


def _step(prefix, width, ticks):
    """Exact prefix when the right stock restarts every 101 moving ticks."""
    driver = DRIVER << width
    mask = (1 << width)-1
    n, tail = divmod(ticks, 101)
    for _ in range(n):
        prefix = evolve(prefix | driver, 101) & mask
    return evolve(prefix | driver, tail) & mask


@cache
def _states(operand, up, lo):
    return [packed(cone(_reference(operand, up), lo, TOP))]


def _phase(operand, up, lo, b):
    states = _states(operand, up, lo)
    while len(states) <= b:
        states.append(_step(states[-1], TOP-lo, PERIOD))
    return states[b]


@cache
def _ray(operand, up, d):
    # Nothing at or above 184 changes on the basic clock. If this strip
    # shows any difference, its highest one is the global rightmost one.
    width = 64
    while True:
        lo = TOP-width
        changed = _phase(operand, up, lo, 0) ^ _phase(operand, up, lo, 1 << d)
        if changed:
            j = lo+changed.bit_length()-1
            assert j < 184
            return j
        width *= 2


def taps(k, operand=0, up=0):
    """Carry rays of the unmarked reference, low digit first."""
    _natural(k, operand, up)
    rays = tuple(_ray(operand, up, d) for d in range(k+1))
    assert all(x > y for x, y in zip(rays, rays[1:]))
    return rays


def load(bits, operand=0, up=0):
    """Return the unique phase of a specified nonempty raw tap assignment."""
    if not bits or any(c not in "01" for c in bits):
        raise ValueError("expected a nonempty raw binary word")
    rays = taps(len(bits)-1, operand, up)
    lo = min(TOP-64, rays[-1])
    b = 0
    for d, (bit, j) in enumerate(zip(bits, rays)):
        if (_phase(operand, up, lo, b) >> (j-lo)) & 1 != int(bit):
            b += 1 << d
    return b


def _offset(prefix, width, period):
    """Locate the first simultaneous pair of zeros above the selector."""
    mask = (1 << width)-1
    for start in range(0, period, 101):
        w = prefix | (DRIVER << width)
        for i in range(101):
            # The low bit is A. Bits 1, 2 and 3 are B, C and D.
            if w & 12 == 0:
                return start+i
            w ^= (w >> 1) | (w >> 2)
        prefix = w & mask
    raise AssertionError("missing forced CNOT pulse")


@dataclass(frozen=True)
class Board:
    row: Row
    rays: tuple[int, ...]
    n: int
    phase: int
    operand: int
    up: int
    offset: int

    @property
    def j(self):
        return self.rays[-1]

    @property
    def anchor(self):
        return self.j-10

    @property
    def block(self):
        return PERIOD << (len(self.rays)-1)

    @property
    def span(self):
        """The epoch is 1111 times two to this power."""
        return ENDPOINT+RIGHT_UNIT*self.n+2-self.anchor

    def pulse(self, m):
        """CNOT state on the two adjacent rays in target, control order."""
        _natural(m)
        tick = self.block*m+self.offset
        if tick >= PERIOD*self.n+5910:
            raise ValueError("pulse exceeds the certified geometric interval")
        lo = self.j-1
        word = _step(packed(cone(self.row, lo, TOP)), TOP-lo, tick)
        a, b = word & 1, (word >> 1) & 1
        assert word & 12 == 0
        after = evolve(word, 1)
        assert after & 3 == (a ^ b)+2*b
        return tick, a, b, a ^ b

    def program(self, m, a, b):
        """Set both inputs at a particular pulse by at most two initial edits."""
        _natural(m, a, b)
        if max(a, b) > 1:
            raise ValueError("expected two bits")

        def flip(s, site, phase):
            i = site-s.row.start
            data = s.row.data
            new = data[:i]+str(1-int(data[i]))+data[i+1:]
            return replace(s, row=Row(new, s.row.start, s.row.left, s.row.right), phase=phase)

        s = self
        if s.pulse(m)[2] != b:
            s = flip(s, self.j, s.phase+(1 << (len(self.rays)-1)))
        if s.pulse(m)[1] != a:
            s = flip(s, self.j-1, s.phase)
        assert s.pulse(m)[1:] == (a, b, a ^ b)
        return s


def board(n, phase, k, operand=0, up=0):
    """Install the chosen phase independently of the geometric length."""
    _natural(n, phase, k, operand, up)
    rays = taps(k, operand, up)
    j = rays[-1]
    lo = min(TOP-64, j)
    x = _phase(operand, up, lo, phase % (2 << k)) >> (j-lo)
    a = 1-((x >> 1) & 1)
    width = TOP-j+1
    prefix = (x << 1) | a
    end = ENDPOINT+RIGHT_UNIT*n
    assert stock58(end, 1) == "1"
    data = f"{prefix:0{width}b}"[::-1]+stock58(TOP, end-TOP)+"0"
    row = mount(Row(data, j-1, right=stock58(end+1, 101)), j-10)
    offset = _offset(prefix, width, PERIOD << k)
    return Board(row, rays, n, phase, operand, up, offset)


def replay(s, through=None, backend="auto"):
    """Full light-cone check, independent of the accelerated strip calculation."""
    limit = s.n if through is None else through
    _natural(limit)
    if limit > s.n:
        raise ValueError("requested a step past geometric zero")
    windows = []
    for i in range(limit+1):
        t = PERIOD*i
        windows.extend([(t, t+j, 1) for j in s.rays])
        windows.extend([(t+24, t+208, 2), (t+5911, t+6111, 1), (t+5922, t+6106, 2)])
    _, words = sample(s.row, windows, backend)
    output = []
    for i in range(limit+1):
        start = (len(s.rays)+3)*i
        end = start+len(s.rays)
        raw = "".join(words[start:end])
        old, hit, new = words[end:end+3]
        phase = load(raw, s.operand, s.up)
        assert phase == (s.phase+i) % (1 << len(s.rays))
        assert (int(old, 2), int(hit)) == (s.operand, i == s.n)
        assert int(new, 2) == (s.operand+int(hit)*(1 if s.up else -1)) % 4
        output.append((i, raw, phase, int(hit), int(new, 2)))
    return output


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="geometric countdown")
    parser.add_argument("phase", type=int, help="binary phase")
    parser.add_argument("k", type=int, help="zero-based selector digit")
    parser.add_argument("--operand", type=int, default=0, choices=range(4))
    parser.add_argument("--up", action="store_true")
    parser.add_argument("--pulses", type=int, default=2)
    parser.add_argument("--through", type=int, help="sample the full light cone through step i")
    args = parser.parse_args()
    s = board(args.n, args.phase, args.k, args.operand, int(args.up))
    print("rays", s.rays, "epoch", f"1111 * 2^{s.span}")
    print("first selector", observe(s.row, 1, a=s.anchor)[0])
    for m in range(args.pulses):
        if s.block*m+s.offset < PERIOD*s.n+5910:
            print("CNOT tick, target, control, write", s.pulse(m))
    if args.through is not None:
        for result in replay(s, args.through):
            print("step, raw, phase, hit, write", result)
