"""Three live debits, four stationary returns, two independent byte streams."""

from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_tape.overview.double_tape import _natural
from research.double_tape.quad.double_tape_quad import LABEL, Loop, _mode, _read, install, table, tape
from research.double_tape.quad_report.double_tape_quad_report import patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map

CLOCK = 140453
# Index 0 starts X, 1 handles either second bit, 2 all higher bits.
# Index 3 starts Y, including the zero-request case.
PRE = (434857, 441246, 448439, 456361)
LITERAL = (22123, 142360, 89853, 164456)
CLOCKS = (3, 1, 5, 1)
REMAP = ((4, 1, 2, 1, 0), (4, 1, 1, 0, 2), (), (1, 2, 1, 4, 0))
START = {"initial": (0, 0, 1, 3), "relay": (1, 0, 2, 4), "high": (4, 2, 0, 1)}
PAD = {"initial": 0, "relay": 2, "high": 14}
RETURN = (2, 3, 1, 3, 0)


def _map(f):
    return tuple(codes(compile_map(f)))


@lru_cache(maxsize=8)
def gate(p, d):
    q = LITERAL[p]+((d ^ int(p == 3)) << 18)
    return (PRE[p], q)+(CLOCK,)*CLOCKS[p]+(_map(REMAP[p]) if REMAP[p] else ())


class Byte(NamedTuple):
    kind: str
    value: int

    def digits(self):
        for i in range(8):
            p = 2 if self.kind == "high" or i >= 2 else 3 if self.kind == "relay" and not i else i
            yield p, (self.value >> i) & 1

    def loop(self):
        if self.kind not in START or self.value not in range(256):
            raise ValueError("expected a byte and one of initial, relay, high")
        pad = PAD[self.kind]
        table = tuple(START[self.kind][q] for q in (2, 3, 1, 0, 0))
        commands = _map(table)+tuple(c for p, d in self.digits() for c in gate(p, d))
        commands += (CLOCK,)*pad
        if len(commands) != 80:
            raise AssertionError("byte length")
        return Loop(commands, tuple(RETURN[(s-pad) % 5] for s in range(5)))


def bank(kind, value, size=None):
    """One low byte followed by continuation bytes, each supplied once."""
    _natural(value)
    if size is None:
        size = max(1, (value.bit_length()+7)//8)
    _natural(size)
    if kind not in ("initial", "relay") or not size or value.bit_length() > 8*size:
        raise ValueError("expected a fitting amount and positive byte count")
    return tuple(Byte("high" if i else kind, (value >> (8*i)) & 255) for i in range(size))


class Reading(NamedTuple):
    tick: int
    before: int
    opened: int
    enables: tuple[int, int, int]
    first: int
    second: int
    third: int
    packet: int
    after: int


@dataclass(frozen=True)
class Run:
    row: Row
    x: tuple[Reading, ...]
    y: tuple[Reading, ...]
    flip: tuple[int, int] | None

    @property
    def request(self):
        return sum(self.y[0].enables)

    @staticmethod
    def word(entries, field):
        return sum(getattr(w, field) << (8*i) for i, w in enumerate(entries))


def _windows(program, ticks, edit):
    windows, flip = [], None
    for j, (b, base) in enumerate(zip(program, ticks)):
        windows.extend(_mode(base))
        windows.append((base+195, -92, 8))
        t, x = base+325, -152
        for i, (p, d) in enumerate(b.digits()):
            # The precommand moves the packet six sites left in 13 ticks.
            k = 3 if p == 3 else 2
            t0, s = t+13, x-7
            windows.extend(((t, x, 8), (t0, s, 1), (t0+k, s+k, 3),
                            (t0+k+1, s+k+1, 3), (t0+k+2, s+k+2, 1)))
            if edit is not None and edit[0] == 8*j+i:
                offset = k+edit[1]-1
                flip = t0+offset, s+offset
            cost = len(gate(p, d))
            t += 13*cost
            x -= 6*cost
        windows.extend(((t, x, 8), (base+1235, -572, 8)))
        windows.extend(_mode(base+9170))
    return windows, flip


def _packet(words):
    return PACKETS.index(packed(next(words)))


def _read_byte(words, b, q, tick, index, edit):
    if _read(words)[0] != q or _packet(words) != LABEL[q]:
        raise AssertionError("wrong entry at station")
    h = a = m = z = 0
    for i, (p, _) in enumerate(b.digits()):
        packet = _packet(words)
        d = int(next(words)) ^ int(p == 3)
        if not i and packet != START[b.kind][q]:
            raise AssertionError("wrong incoming packet label")
        # sample() reads a tick before applying a test intervention.
        f, g, r = map(int, next(words))
        u, v, w = map(int, next(words))
        last = 1-int(next(words))
        incoming = (d ^ f, g | r, 1-(v | w))
        if not i:
            enables = incoming
        f ^= int(edit == (index+i, 1))
        if u != f ^ incoming[1]:
            raise AssertionError("second write did not consume the first")
        u ^= int(edit == (index+i, 2))
        if last != u ^ incoming[2]:
            raise AssertionError("third write did not consume the second")
        last ^= int(edit == (index+i, 3))
        h |= d << i
        a |= f << i
        m |= u << i
        z |= last << i
    final, padded = _packet(words), _packet(words)
    after = _read(words)[0]
    if h != b.value or padded != (final+PAD[b.kind]) % 5 or after != RETURN[final]:
        raise AssertionError("wrong byte or station handoff")
    if edit is None or not index <= edit[0] < index+8:
        if any((left-rhs) % 256 != bit for left, rhs, bit in zip((h, a, m), (a, m, z), enables)):
            raise AssertionError("wrong subtraction")
    return Reading(tick+9170, q, h, enables, a, m, z, final, after)


def observe(row, program, ticks, split, state, edit=None, backend="auto"):
    """Replay byte operations at any supplied physical launch times."""
    if len(ticks) != len(program) or not 0 < split < len(program):
        raise ValueError("the two banks must be nonempty")
    if edit is not None and (edit[0] not in range(8*split) or edit[1] not in (1, 2, 3)):
        raise ValueError("select an X digit and one of its three writes")
    windows, flip = _windows(program, ticks, edit)
    order = sorted(range(len(windows)), key=lambda j: windows[j][0])
    raw = sample(row, [windows[j] for j in order], backend, flip=flip)[1]
    words = iter(value for _, value in sorted(zip(order, raw)))
    out = []
    for j, b in enumerate(program):
        r = _read_byte(words, b, state, ticks[j], 8*j, edit)
        out.append(r)
        state = r.after
    return Run(row, tuple(out[:split]), tuple(out[split:]), flip)


@lru_cache(maxsize=12)
def _lower(program, backend):
    return tape(tuple(b.loop() for b in program), backend)


def transfer(x, y, *, size_x=None, size_y=None, state=3, edit=None, backend="auto"):
    """Build one finite command strip, then measure arithmetic on its actual cone."""
    if edit is not None and (x, state) != (2, 3):
        raise ValueError("the intervention theorem uses X = 2 and entry 3")
    left = bank("initial", x, size_x)
    program = left+bank("relay", y, size_y)
    row = install(_lower(program, backend), state)
    ticks = tuple(9170*i for i in range(len(program)))
    return observe(row, program, ticks, len(left), state, edit, backend)


def report(x, y, *, size_x=None, size_y=None, state=3, test=(3,),
           edit=None, backend="auto", full=True):
    """Compile the shared-tail station and observe the selected physical trace.

    The terminal test is a subset of station labels. For an intervention
    pass the returned reading's flip to installation.hits(flip=reading.flip).
    """
    if edit is not None and (x, state) != (2, 3):
        raise ValueError("the intervention theorem uses X = 2 and entry 3")
    test = frozenset(test)
    if not test.issubset(range(4)):
        raise ValueError("invalid terminal test")
    left = bank("initial", x, size_x)
    program = left+bank("relay", y, size_y)
    terminal = table(tuple(0 if q in test else 1 for q in range(4)))
    query = patch([b.loop() for b in program]+[terminal], state, full=full, backend=backend)
    if query.date != 9170*len(program)+6660:
        raise AssertionError("misplaced terminal projection")
    return query, observe(query.row, program, query.ticks[:-2], len(left), state, edit, backend)


if __name__ == "__main__":
    for edit in (None, (1, 1), (9, 2), (9, 3)):
        r = transfer(2, 1, size_x=2, edit=edit)
        print(edit, r.request, r.word(r.y, "third"), r.y[-1].after)
