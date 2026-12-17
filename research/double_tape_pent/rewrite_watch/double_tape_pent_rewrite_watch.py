"""All-tick observation of each bounded stationary rewrite."""
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.rewrite.double_tape_pent_rewrite import Pass
from research.double_tape.three.double_tape_three import PERIOD, install
from research.double_tape.three_borrow.double_tape_three_borrow import _key
from research.double_tape.three_report.double_tape_three_report import WEST, _expand, cut
from research.double_tape.three_signal.double_tape_three_signal import detector, marker
from research.general.orbits.orbits import cone
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


def minimum(program):
    """Smallest positive m for the required uniform spacing inequality."""
    return max(((807+p.period+1211)//1212 for p in program), default=1)


def wait(m):
    return PERIOD*(3*m+2)


@lru_cache(maxsize=8)
def _tape(program, m, full, backend):
    guard = marker(m)+(1,)
    lower = detector(m, backend)[:-2]
    for p in reversed(program):
        lower = p.load(lower, backend)
        for k in reversed(guard):
            lower = _key(lower, k, 0, backend)
    if full:
        return _expand(lower, -cut(len(lower))-2-len(lower), backend)
    return lower


@dataclass(frozen=True)
class Patch:
    row: Row
    ticks: tuple[int, ...]
    m: int
    full: bool

    @property
    def erase(self):
        return self.ticks[-1]+PERIOD*(3*self.m+1)

    def hits(self, through=None, *, flip=None, backend="auto"):
        """Read every detector cell on every tick, including the endpoints."""
        if through is None:
            through = self.erase+PERIOD if self.full else self.ticks[-1]
        _natural(through)
        if through > self.ticks[-1] and not self.full:
            raise ValueError("compact patch ends at the last opening")
        word = detector(self.m, backend)
        if flip is not None:
            t, j = flip
            _natural(t)
            if t > through or not -len(word)-through+t <= j < through-t:
                raise ValueError("edit outside the observation cone")
        target, mask = packed(word), (1 << len(word))-1
        data = packed(cone(self.row, -len(word)-through, through))
        result = []
        for t in range(through+1):
            if flip is not None and flip[0] == t:
                data ^= 1 << (flip[1]+len(word)+through-t)
            if data >> (through-t) & mask == target:
                result.append(t)
            data ^= data >> 1 | data >> 2
        return result


def patch(program, initial, m=None, *, full=False, left="0", right="0", backend="auto"):
    """Use devices whose two possible outputs are in stationary phases 0,1,2.

    The compact form supports arbitrary exterior and covers all openings.
    The full form uses period-101 stock and blank east for all-time silence
    after the last opening. Neither form computes any intermediate verdict.
    """
    program = tuple(program)
    if initial not in (0, 1) or any(not isinstance(p, Pass) for p in program):
        raise ValueError("expected a bit and a sequence of passes")
    required = minimum(program)
    if m is None:
        m = required
    _natural(m)
    if m < required:
        raise ValueError("delimiter too short")
    if full:
        if left != "0" or right != "0":
            raise ValueError("the full patch has fixed exteriors")
        left = WEST
    ticks = [0]
    for p in program:
        ticks.append(ticks[-1]+wait(m)+p.period)
    row = install(_tape(program, m, full, backend), 2*initial, left, right)
    result = Patch(row, tuple(ticks), m, full)
    if row.start != (cut(result.erase) if full else -2-result.erase):
        raise AssertionError("unexpected lower tape length")
    return result


if __name__ == "__main__":
    ops = Pass(0, 1), Pass(127, 1)
    watch = patch(ops, 0, full=True)
    print("openings", watch.ticks, "reports", watch.hits())
    p = ops[0]
    print("edited", watch.hits(flip=(wait(watch.m)+p.date, p.site)))
