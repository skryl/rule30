"""Physical guarded-bit feedback into geometric countdowns and base-four subtraction."""

from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.cascade.double_tape_cascade import aim
from research.double_tape.geometric.double_tape_geometric import ENDPOINT, PERIOD, RIGHT_UNIT, initial17
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, LOW, template
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.watch_head.fork.watch_head_fork import undo

PATCH = 360238933963394386779537
HEADER = aim(initial17(1, 0), 17, packed(_stock(201+11*15, 86)), 43)


def _bits(word, width):
    return f"{word:0{width}b}"[::-1]


@dataclass(frozen=True)
class Command:
    count: int
    k: int
    a: int

    def __post_init__(self):
        _natural(self.count, self.k, self.a)
        if self.a >= 4**(self.k+1):
            raise ValueError("operand too large for k+1 digits")

    @property
    def opening(self):
        return 43+PERIOD*self.count

    @property
    def ticks(self):
        return self.opening+HANDOFF+8*self.k

    @property
    def pin(self):
        return ENDPOINT+RIGHT_UNIT*self.count+65

    @property
    def cells(self):
        return self.pin-(LOW-16*self.k)


@lru_cache(maxsize=8)
def _header_trace(count):
    # Through the final opening the necessary trace is exactly that of
    # the unmarked signed header on period-101 stock.
    x = HEADER
    out = []
    for t in range(43+PERIOD*count):
        out.append(str(x & 3))
        x |= (stock(201, t+15) | (stock(202, t+15) << 1)) << 17
        x = (x ^ (x >> 1 | x >> 2)) & 131071
    assert x == initial17(1, 0)
    return "".join(out)


@lru_cache(maxsize=16)
def prefix(d, backend="auto"):
    """One finite instruction, independent of the actual incoming bit."""
    w = 18+16*d.k
    b = 4**(d.k+1)-1-d.a
    body = _bits(template(b, d.k) & ((1 << w)-1), w)
    left = undo(d.opening, body, _header_trace(d.count), backend)
    pad = _stock(201+11*15, d.pin-82-201)
    result = left+_bits(HEADER, 17)+pad+_bits(PATCH, 82)
    assert len(result) == d.cells
    return result


@lru_cache(maxsize=8)
def _border(d, backend):
    # Use a single fixed reference for all subsequent commands.
    # The output edge below the borrow agrees for any actual bit.
    z = packed(prefix(d, backend)+"01")
    out = []
    for _ in range(d.ticks):
        out.append(str(z & 3))
        z ^= (z >> 1) | (z >> 2)
    return "".join(out)


def compile_program(commands, target="", backend="auto"):
    """Low sites first. Only the command list and optional continuation enter."""
    for d in reversed(tuple(commands)):
        if target:
            target = undo(d.ticks, target, _border(d, backend), backend)
        target += prefix(d, backend)
    return target


def launch(tape, bit, right="0"):
    if bit not in (0, 1):
        raise ValueError("expected a single initial bit")
    return Row(tape+str(int(bit))+"1", -len(tape), right=right)


@dataclass(frozen=True)
class Observation:
    tick: int
    site: int
    incoming: int
    pulses: tuple[int, ...]
    signed: tuple[tuple[int, int], ...]
    opened: int
    closed: int
    borrows: tuple[int, ...]
    outgoing: int


def replay(commands, bit, *, right="0", target="", backend="auto", flip=None):
    """One unbroken physical cone. Optional flip is (tick, physical site)."""
    commands = tuple(commands)
    tape = compile_program(commands, target, backend)
    x = launch(tape, bit, right)
    requests = []

    def look(tick, ray, width):
        requests.append((tick, tick+ray, width))
        return len(requests)-1

    slices = []
    t = j = 0
    for d in commands:
        base = j-d.pin
        start = look(t, j, 2)
        late = look(t+22, j-36, 2)
        early = look(t+43, j-65, 2)
        digits = look(t+d.opening, base+182, 2)
        rows = []
        for i in range(d.count+1):
            u = t+43+PERIOD*i
            rows.append((look(u+24, base+184, 2), look(u+5911, base+200, 1),
                         look(u+5922, base+182, 4)))
        body = []
        for i in range(d.k+1):
            u = t+d.opening+HANDOFF+8*i
            a = base+LOW-16*i
            body.append((look(u, a, 7), look(u, a-16, 7) if i < d.k else None))
        slices.append((t, t+j, start, late, early, digits, rows, body))
        t += d.ticks
        j -= d.cells
    last = look(t, j, 2)
    if target:
        low = look(t, j-len(target), len(target))
    order = sorted(range(len(requests)), key=lambda i: requests[i][0])
    _, words = sample(x, (requests[i] for i in order), backend, flip=flip)
    raw = dict(zip(order, words, strict=True))
    if target:
        assert raw[low] == target

    def digit(i):
        return int(raw[i][6])+2*int(raw[i][3])

    result = []
    for t, site, start, late, early, digits, rows, body in slices:
        q = int(raw[start][0])
        pulse = tuple(int(raw[i]) for _, i, _ in rows)
        signed = tuple((int(raw[i], 2), int(raw[j][2:], 2)) for i, _, j in rows)
        opened = 3-int(raw[digits], 2)
        closed = 3-int(raw[rows[-1][-1]][:2], 2)
        borrows = []
        for i, (out, before) in enumerate(body):
            borrows.append(int(raw[out][0]))
            assert raw[out][1] == "1"
            if i:
                closed += digit(out)*4**i
            if before is not None:
                opened += digit(before)*4**(i+1)
        if flip is None:
            assert raw[start][1] == "1" and raw[late if q else early] == "01"
        result.append(Observation(t, site, q, pulse, signed, opened, closed,
                                  tuple(borrows), borrows[-1]))
    if result and flip is None:
        assert raw[last] == str(result[-1].outgoing)+"1"
    return tuple(result)
