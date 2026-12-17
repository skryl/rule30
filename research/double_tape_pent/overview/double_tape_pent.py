"""Stationary five-state Rule 30 loops with a common packet interface."""
from dataclasses import dataclass

from research.compass.overview.compass import stock
from research.double_tape.quad.double_tape_quad import Reading, _dense, _stock
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.two.five_maps.two_five_maps import codes, compile_map
from research.watch_head.fork.watch_head_fork import undo

LABEL = (0, 1, 2, 4, 3)
ENCODE = (2, 3, 4, 1, 0)
DECODE = (4, 3, 0, 1, 2)
RAW = (2, 3415, 1394519, 1436895063, 1455820195671)
WIDTH = (2, 12, 22, 31, 41)
HELD = ((), (8,), (18087, 35), (37042393, 72348, 141),
        (75862822678, 148169575, 289393, 565))
INITIAL = (36640192284502, 36640192286039, 36640191235927,
           36631065478999, 36640192284503)
RELEASE = (443945, 461454, 514070, 289586, 91393, 443616, 63071, 271813,
           490297, 493219, 290843, 386406, 484885, 110643, 448427, 381291,
           324838, 84061, 458490, 103612, 453270, 192357, 31789, 273717,
           487746, 132353, 86566, 104634, 455098, 510339, 382364, 141092,
           381666, 469507, 140453, 251819, 26977, 140453, 140453, 140453,
           140453)
EXPAND = (456083, 265539, 362269, 395821, 468716, 109790, 366472, 124150,
           434903, 404142, 281861, 137534, 311164, 370400, 487888, 407945,
           141209, 444304, 278710, 158102, 301644, 377410, 352179, 61893,
           389899, 283646, 479789, 287119, 318343, 404658, 350712, 378631,
           167587, 326708, 64811)
LEGS = sorted((10*i-q, q, i) for q in range(1, 5) for i in range(1, q+1))


@dataclass(frozen=True)
class Loop:
    """Pass a certified device's 19-bit commands through all five states."""

    commands: tuple[int, ...]

    def __post_init__(self):
        object.__setattr__(self, "commands", tuple(self.commands))
        if any(not isinstance(q, int) or q not in range(1 << 19) for q in self.commands):
            raise ValueError("expected 19-bit commands")

    @property
    def period(self):
        return 5836+73*len(self.commands)

    @property
    def drift(self):
        return 404+6*len(self.commands)

    def load(self, target="", backend="auto"):
        edge, data = _stock(self.drift)
        # Ten extra stock sites followed by the seven-bit expansion guard.
        data += "".join(str(stock(i)) for i in range(-71, -61))+"0111011"
        if target:
            data = undo(808+10*self.drift, target, edge, backend)+data
        result = _dense(RELEASE+self.commands+EXPAND, data, backend)
        if len(result) != self.period+len(target):
            raise AssertionError("unbalanced five-state return")
        return result


def table(values):
    """An arbitrary five-element transformation in 6566 ticks."""
    values = tuple(values)
    if len(values) != 5 or any(q not in range(5) for q in values):
        raise ValueError("expected five destinations in 0 through 4")
    return Loop(tuple(codes(compile_map(tuple(ENCODE[values[i]] for i in LABEL)))))


def literal(bit):
    if bit not in (0, 1):
        raise ValueError("expected a bit")
    return Loop(SLOTS[bit]+(140453, 140453))


def tape(program, backend="auto"):
    lower = ""
    for p in reversed(tuple(program)):
        lower = p.load(lower, backend)
    return lower


def install(lower, state, left="0", right="0"):
    if state not in range(5):
        raise ValueError("expected a state in 0 through 4")
    return Row(lower+f"{INITIAL[state]:082b}"[::-1], -2-len(lower), left, right)


def _mode(t):
    return ((t, -21, 60),)+tuple((t+a, -2+a, 11*q-9*i+2) for a, q, i in LEGS)


def _read(words):
    block = next(words)
    now = block[19:]
    q = (0 if now[0] == "0" else 1 if now[9] == "0" else 2 if now[20] == "1"
         else 4 if now[29] == "1" else 3)
    if packed(now[:WIDTH[q]]) != RAW[q]:
        raise AssertionError("incorrect five-state opening")
    for _, r, i in LEGS:
        value = packed(next(words))
        if q == r and value != HELD[q][i-1]:
            raise AssertionError("incorrect intermediate reading")
    return q, packed(block[:19])


def replay(program, state, *, backend="auto", left="0", right="0", flip=None, flips=()):
    """Measure both packets and every stationary return on one physical orbit."""
    program = tuple(program)
    row = install(tape(program, backend), state, left, right)
    windows = list(_mode(0))
    t = 0
    for p in program:
        cost = len(p.commands)
        windows += [(t+533, -248, 8), (t+533+13*cost, -248-6*cost, 8)]
        t += p.period
        windows.extend(_mode(t))
    words = iter(sample(row, windows, backend, flip=flip, flips=flips)[1])
    q = _read(words)[0]
    if q != state:
        raise AssertionError("wrong initial mode")
    result = []
    t = 0
    for p in program:
        entered, answer = (PACKETS.index(packed(next(words))) for _ in range(2))
        after = _read(words)[0]
        t += p.period
        if entered != LABEL[q] or after != DECODE[answer]:
            raise AssertionError("unexpected station handoff")
        result.append(Reading(t, q, entered, answer, after))
        q = after
    return tuple(result)
