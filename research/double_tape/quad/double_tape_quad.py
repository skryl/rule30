"""Four independent stationary states passing through arbitrary five-state devices."""
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.compass.overview.compass import stock
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map
from research.watch_head.fork.watch_head_fork import undo

LABEL = (3, 2, 0, 1)
ENCODE = (0, 4, 2, 1)
RAW = (2, 3415, 1394519, 1436895063)
WIDTH = (2, 12, 22, 31)
LATER = (2, 8, 35, 141)
INITIAL = (33649149782, 33649151319, 33648101207, 33649149783)
RELEASE = (298095, 422547, 165213, 313444, 521145, 458336, 64517, 107069,
           67188, 240207, 266297, 376337, 140453, 140453, 140453)
EXPAND = (437116, 344558, 137518, 503266, 381980, 110652, 335793, 218570,
          152843, 502700, 336472, 9311, 109298, 277572, 203396, 27295,
          454897, 449759, 272325)


def _dense(commands, target, backend):
    # Temporary blank east. The actual packet is supplied separately.
    state = 0
    for q in commands:
        state = evolve((state << 19) | q, 13)
    high = f"{state:0{19*len(commands)}b}"[::-1]
    return undo(13*len(commands), target+high, "0", backend)


@lru_cache(maxsize=32)
def _stock(d):
    # The two border sites advance with the same period as the background.
    first = -(810+9*d)
    edge = "".join(str(stock(first, t)+2*stock(first+1, t)) for t in range(101))
    data = "".join(str(stock(i)) for i in range(first, -71))
    return edge, data


@dataclass(frozen=True)
class Loop:
    """Use a proved device's 19-bit commands and an independent five-entry decoder."""

    commands: tuple[int, ...]
    decoder: tuple[int, ...]

    def __post_init__(self):
        object.__setattr__(self, "commands", tuple(self.commands))
        object.__setattr__(self, "decoder", tuple(self.decoder))
        if any(not isinstance(q, int) or q not in range(1 << 19) for q in self.commands):
            raise ValueError("expected 19-bit commands")
        if len(self.decoder) != 5 or any(s not in range(4) for s in self.decoder):
            raise ValueError("expected five four-state destinations")

    @property
    def period(self):
        return 3330+73*len(self.commands)

    @property
    def drift(self):
        return 195+6*len(self.commands)

    def load(self, target="", backend="auto"):
        edge, data = _stock(self.drift)
        if target:
            data = undo(808+10*self.drift, target, edge, backend)+data
        route = tuple(codes(compile_map(tuple(ENCODE[q] for q in self.decoder))))
        result = _dense(RELEASE+self.commands+route+EXPAND, data, backend)
        if len(result) != self.period+len(target):
            raise AssertionError("unbalanced four-state return")
        return result


def table(values):
    """An arbitrary four-element transformation with an empty payload."""
    values = tuple(values)
    if len(values) != 4:
        raise ValueError("expected four destinations")
    return Loop((), tuple(values[LABEL.index(i)] if i in LABEL else 0 for i in range(5)))


def tape(program, backend="auto"):
    lower = ""
    for p in reversed(tuple(program)):
        lower = p.load(lower, backend)
    return lower


def install(lower, state, left="0", right="0"):
    if state not in range(4):
        raise ValueError("expected a state in 0 through 3")
    return Row(lower+f"{INITIAL[state]:062b}"[::-1], -2-len(lower), left, right)


def _mode(t):
    return ((t, -21, 50), (t+9, 7, 4), (t+18, 16, 6), (t+27, 25, 8))


def _read(words):
    block, one, two, three = next(words), next(words), next(words), next(words)
    now = block[19:]
    q = 0 if now[0] == "0" else 1 if now[9] == "0" else 3-int(now[20])
    if packed(now[:WIDTH[q]]) != RAW[q] or packed((now[:2], one, two, three)[q]) != LATER[q]:
        raise AssertionError("incorrect four-state opening")
    return q, packed(block[:19])


class Reading(NamedTuple):
    tick: int
    before: int
    entered: int
    answer: int
    after: int


def replay(program, state, *, backend="auto", left="0", right="0", flip=None):
    """Measure both packets and every stationary return on one physical orbit."""
    program = tuple(program)
    row = install(tape(program, backend), state, left, right)
    windows = list(_mode(0))
    t = 0
    for p in program:
        cost = len(p.commands)
        windows += [(t+195, -92, 8), (t+195+13*cost, -92-6*cost, 8)]
        t += p.period
        windows.extend(_mode(t))
    words = iter(sample(row, windows, backend, flip=flip)[1])
    q = _read(words)[0]
    if q != state:
        raise AssertionError("wrong initial mode")
    result = []
    t = 0
    for p in program:
        entered, answer = (PACKETS.index(packed(next(words))) for _ in range(2))
        after = _read(words)[0]
        t += p.period
        if entered != LABEL[q] or after != p.decoder[answer]:
            raise AssertionError("unexpected station handoff")
        result.append(Reading(t, q, entered, answer, after))
        q = after
    return tuple(result)
