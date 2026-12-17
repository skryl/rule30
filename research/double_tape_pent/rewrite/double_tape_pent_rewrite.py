"""A returning phase rewrites an arbitrarily distant pending command."""
from dataclasses import dataclass
from typing import NamedTuple

from research.compass.overview.compass import stock
from research.double_tape_pent.overview.double_tape_pent import DECODE, EXPAND, RAW, WIDTH, _dense, _stock
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS
from research.watch_head.fork.watch_head_fork import undo

CODES = (123171, 295808, 140453, 140453, 140453)


@dataclass(frozen=True)
class Pass:
    """Distance in extra outward ticks, preloaded bit and optional device."""

    distance: int
    digit: int
    commands: tuple[int, ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "commands", tuple(self.commands))
        if not isinstance(self.distance, int) or self.distance < 0:
            raise ValueError("expected a natural distance")
        if self.digit not in (0, 1):
            raise ValueError("expected a binary digit")
        if any(not isinstance(q, int) or q not in range(1 << 19) for q in self.commands):
            raise ValueError("expected 19-bit commands")

    @property
    def period(self):
        return 3209+11*self.distance+73*len(self.commands)

    @property
    def drift(self):
        return 188+self.distance+6*len(self.commands)

    @property
    def date(self):
        return self.distance+1

    @property
    def site(self):
        return -3-self.distance

    def load(self, target="", backend="auto"):
        edge, data = _stock(self.drift)
        data += "".join(str(stock(i)) for i in range(-71, -61))+"0111011"
        if target:
            data = undo(808+10*self.drift, target, edge, backend)+data
        controls = _dense(CODES+self.commands+EXPAND, data, backend)
        # Omit the mutable high bit. Its physical inputs are d and the live phase.
        d = str(int(self.digit))
        raw = undo(1, controls[:-1], d, backend)+d+"0"
        lower = undo(self.distance, raw, "0", backend) if self.distance else raw
        result = lower+"0"*(2*self.distance)
        if len(result) != self.period+len(target):
            raise AssertionError("unbalanced return")
        return result


def install(program, initial, *, backend="auto", left="0", right="0"):
    if initial not in (0, 1):
        raise ValueError("expected one initial bit")
    data = ""
    for p in reversed(tuple(program)):
        data = p.load(data, backend)
    return Row(data+str(int(initial))+"1", -2-len(data), left, right)


class Reading(NamedTuple):
    tick: int
    sender: int
    digit: int
    written: int
    issued: int
    answer: int
    returned: int


def replay(program, initial, *, backend="auto", left="0", right="0", edits=()):
    """Optionally flip only the newly written command on selected pass indices."""
    program = tuple(program)
    edits = set(edits)
    if any(i not in range(len(program)) for i in edits):
        raise ValueError("unknown pass index")
    row = install(program, initial, backend=backend, left=left, right=right)
    windows, flips = [], []
    t = 0
    for i, p in enumerate(program):
        k, n = p.distance, len(p.commands)
        if i in edits:
            flips.append((t+p.date, p.site))
        windows.extend([(t, -4-2*k, 4+2*k), (t+k, -4-k, 4),
                        (t+p.date, p.site-18, 19),
                        (t+k+66, -32-k, 8), (t+k+66+13*n, -32-k-6*n, 8)])
        t += p.period
        windows.append((t, -2, 41))
    words = iter(sample(row, windows, backend, flips=flips)[1]) if windows else iter(())
    result = []
    t = 0
    q = int(initial)
    for i, p in enumerate(program):
        first, near, written = next(words), next(words), packed(next(words))
        w = written >> 18
        if (first != f"{int(p.digit)}"+(2*p.distance+1)*"0"+f"{q}1" or
                near != f"{int(p.digit)}0{q}1" or
                written != CODES[0]+((p.digit ^ q) << 18)):
            raise AssertionError("inconsistent travelling inputs or written command")
        issued, answer = (PACKETS.index(packed(next(words))) for _ in range(2))
        after = DECODE[answer]
        if (issued != 2+(w ^ (i in edits)) or
                packed(next(words)[:WIDTH[after]]) != RAW[after]):
            raise AssertionError("inconsistent packet or return")
        t += p.period
        result.append(Reading(t, q, p.digit, w, issued, answer, after))
        q = int(after != 0)
    return tuple(result)
