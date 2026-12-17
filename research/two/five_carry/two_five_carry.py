"""The duration of a geometric countdown controls a three-bit register."""

from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.geometric.double_tape_geometric import PERIOD
from research.general.orbits.orbits import sample
from research.two.five_rearm.two_five_rearm import compile_program, launch
from research.two.five_resume.two_five_resume import _direct, _plan, _signal, receiver


def _data(a, b, c):
    if any(v not in (0, 1) for v in (a, b, c)):
        raise ValueError("expected three bits")
    return "".join(str(int(v)) for v in (a, b, c))


def payload(m, a, b, c, backend="auto"):
    """Sample the conditional write produced by four-pass periods."""
    _natural(m)
    tape = receiver(0, _data(a, b, c), backend)
    t = 6604+PERIOD*(4*m)
    j = t-7569
    _, raw = sample(_direct(4*m, tape), [(t-2, j, 2), (t, j-3, 5)], backend)
    return _signal(t, j, *raw)


@lru_cache(maxsize=2)
def _program(d, m, a, b, c, backend):
    _natural(m)
    lower = _plan(4*m, 0, _data(a, b, c), backend)
    return compile_program([d], lower, backend)


def arithmetic(d, m, a, b, c, q, backend="auto"):
    """Single unbroken cone from a guarded input through the sustained write.

    The optional longer test reads both candidate times and selects the
    first sampled hit. No current or future state is part of the tape.
    """
    x = launch(_program(d, m, a, b, c, backend), q)
    windows = [(d.ticks, d.ticks-d.cells, 2)]
    for i in (0, 4*m):
        t = d.ticks+122+472320*(4*m)+PERIOD*i
        j = t-len(x.data)+5
        windows.extend([(t-13, j+5, 1), (t-2, j, 2), (t, j-3, 5)])
    _, raw = sample(x, windows, backend)
    i = 1 if raw[1] == "1" else 4
    assert raw[i] == "1" and raw[0][1] == "1"
    t, j, _ = windows[i+2]
    return int(raw[0][0]), _signal(t, j+3, *raw[i+1:i+3])
