"""Four consecutive Rule 30 writes and an unbounded train of fresh inputs."""

from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import DECODE, ENCODE, LABEL, Loop, _mode, _read, table
from research.double_tape_pent.report.double_tape_pent_report import patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map

# Low bit, second bit, and all subsequent positions, respectively.
PRE = (456135, 160917, 136047)
KEY = (442164, 425755, 485865)
LITERAL = (143365, 52369, 81290)
DELAY = (3, 2, 3)
POLARITY = (3, 5, 2)
INPUT = ((0, 2, 1, 3, 4), (1, 3, 0, 2, 4), (1, 2, 0, 4, 3))
OUTPUT = ((3, 4, 0, 2, 1), (3, 0, 2, 1, 4), (0, 2, 3, 4, 1))
MASK = ((0, 2, 10, 7, 15), (0, 2, 8, 5, 10), (1, 2, 4, 8, 0))
CLOCK = 140453
PERIOD = 8756
ROUTE = (0, 1, 2, 3, 0)


def gate(p, d):
    return (PRE[p], KEY[p], LITERAL[p]+((d ^ (p == 0)) << 18), CLOCK, CLOCK)


def _map(values):
    return tuple(codes(compile_map(tuple(values))))


@lru_cache(maxsize=8)
def limb(low, v):
    """One two-bit station payload, independent of all live state."""
    if v not in range(4):
        raise ValueError("expected a digit in base four")
    p, q = (0, 1) if low else (2, 2)
    first = _map(INPUT[p][s] for s in LABEL)
    cross = _map(INPUT[q][s] for s in OUTPUT[p])
    last = _map(ENCODE[s] for s in OUTPUT[q])
    op = Loop(first+gate(p, v & 1)+cross+gate(q, v >> 1)+last)
    if op.period != PERIOD:
        raise AssertionError("incorrect limb duration")
    return op


def _size(x, n):
    _natural(x)
    if n is None:
        return max(1, (x.bit_length()+1)//2)
    _natural(n)
    if n < 1 or x.bit_length() > 2*n:
        raise ValueError("the input must fit a nonempty base-four bank")
    return n


def bank(x, n=None):
    return tuple(limb(i == 0, (x >> (2*i)) & 3) for i in range(_size(x, n)))


class Reading(NamedTuple):
    start: int
    before: int
    opened: int
    writes: tuple[int, int, int, int]
    returns: tuple[int, ...]

    @property
    def after(self):
        return self.returns[-1]


@dataclass(frozen=True)
class Run:
    registers: tuple[Reading, ...]
    flip: tuple[int, int] | None


def _windows(first, size, edit):
    windows, flip = [], None
    for j in range(size):
        tick = first+PERIOD*j
        windows.extend(_mode(tick))
        windows.append((tick+533, -248, 8))
        for bit in (0, 1):
            p = bit if not j else 2
            t, x = tick+663+195*bit, -308-90*bit
            windows.extend(((t, x, 8), (t+26, x-13, 1)))
            time, site = t+26+DELAY[p], x-13+DELAY[p]
            for r in range(4):
                windows.append((time+r, site+r, 3 if r < 3 else 1))
                if edit == (2*j+bit, r+1):
                    flip = time+r, site+r
            windows.append((t+65, x-30, 8))
        windows.append((tick+1053, -488, 8))
        windows.extend(_mode(tick+PERIOD))
    return windows, flip


def _packet(words):
    return PACKETS.index(packed(next(words)))


def _digit(words, p, q, bit, edit):
    if _packet(words) != INPUT[p][q]:
        raise AssertionError("wrong gate packet")
    d = int(next(words)) ^ (p == 0)
    code = POLARITY[p]
    writes = []
    for i in range(4):
        s = next(words)
        # Type 1 and 3 windows have the written bit on the left.
        b = int(s[0]) ^ ((code >> i) & 1)
        if i and b != writes[-1] ^ carry:
            raise AssertionError("disconnected write")
        if i < 3:
            carry = (int(s[1]) | int(s[2])) ^ ((code >> i) & 1) ^ ((code >> (i+1)) & 1)
        if edit == (bit, i+1):
            b ^= 1
        writes.append(b)
    if edit is None or edit[0] != bit:
        mask = MASK[p][q]
        value = d
        for i, b in enumerate(writes):
            value ^= (mask >> i) & 1
            if value != b:
                raise AssertionError("incorrect borrow")
    return d, writes, OUTPUT[p][_packet(words)]


def _register(words, first, size, state, edit):
    opened = 0
    totals = [0]*4
    returns = []
    q = state
    for j in range(size):
        if _read(words)[0] != q or _packet(words) != LABEL[q]:
            raise AssertionError("wrong station state")
        for bit in (0, 1):
            i = 2*j+bit
            digit, writes, q = _digit(words, min(i, 2), q, i, edit)
            opened |= digit << i
            for k, b in enumerate(writes):
                totals[k] |= b << i
        if DECODE[_packet(words)] != q or _read(words)[0] != q:
            raise AssertionError("incorrect handoff")
        returns.append(q)
    return Reading(first, state, opened, tuple(totals), tuple(returns))


def _execute(registers, sizes, state, test, routed, edit, full, backend):
    if not registers or len(registers) != len(sizes):
        raise ValueError("supply a nonempty list of registers with matching widths")
    test = frozenset(test)
    if not test.issubset(range(5)):
        raise ValueError("expected a subset of labels 0 through 4")
    program, starts = [], []
    t = 0
    for j, (x, size) in enumerate(zip(registers, sizes)):
        if j == 1 and routed:
            program.append(table(ROUTE))
            t += program[-1].period
        starts.append(t)
        program.extend(bank(x, size))
        t += size*PERIOD
    program.append(table(0 if q in test else 1 for q in range(5)))
    p = patch(program, state, full=full, backend=backend)
    if p.date != t+13132:
        raise AssertionError("misplaced report")
    windows, flip = [], None
    for j, (start, size) in enumerate(zip(starts, sizes)):
        w, change = _windows(start, size, edit if not j else None)
        windows.extend(w)
        flip = flip or change
    order = sorted(range(len(windows)), key=lambda k: windows[k][0])
    raw = sample(p.row, (windows[k] for k in order), backend, flip=flip)[1]
    words = iter(value for _, value in sorted(zip(order, raw)))
    result = []
    for j, (start, size) in enumerate(zip(starts, sizes)):
        if j == 1 and routed:
            state = ROUTE[state]
        r = _register(words, start, size, state, edit if not j else None)
        if r.opened != registers[j]:
            raise AssertionError("literal changed")
        result.append(r)
        state = r.after
    return p, Run(tuple(result), flip)


def report(registers, *, sizes=None, state=4, test=(4,), full=True, backend="auto"):
    """Run supplied natural numbers in order, handing off the computed label."""
    registers = tuple(registers)
    if sizes is None:
        sizes = tuple(_size(x, None) for x in registers)
    else:
        sizes = tuple(sizes)
    return _execute(registers, sizes, state, test, False, None, full, backend)


def trial(n=1, *, edit=None, full=True, backend="auto"):
    """Probe any high digit of X=3 with n extra pairs, followed by Y=2.

    An optional edit=(digit,write) uses zero-based digit indices starting
    at 2 and write numbers 1 through 4. Query p.hits(flip=run.flip).
    """
    _natural(n)
    if edit is not None and (edit[0] not in range(2, 2*n+2) or edit[1] not in range(1, 5)):
        raise ValueError("choose a high digit and one of its four writes")
    return _execute((3, 2), (n+1, 1), 4, range(4), True, edit, full, backend)


if __name__ == "__main__":
    for edit in (None, (2, 1), (3, 4)):
        p, run = trial(edit=edit)
        print(edit, run.registers, p.hits(flip=run.flip))
