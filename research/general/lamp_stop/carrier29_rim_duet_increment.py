"""Read a common-date arithmetic decision at the two possible command values."""

from dataclasses import dataclass

from research.general.lamp_stop import carrier29_rim_duet_port as port
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def board(bits, p, q, offset=1, extra=0):
    """Use absolute phase 0 in the east. All cells west of the high ray are zero."""
    u = port.prepare(len(bits), p, q, (), offset=offset)
    x = u.install(bits, extra)
    ray = 8885+481*((61+88*offset) % 128)
    return Row(x.data[-ray-u.shift-x.start:], -ray, "0", x.right)


@dataclass(frozen=True)
class Read:
    engine: str
    date: int
    command: int
    old_digits: str
    increment: str
    toggle: int
    carry: int


def observe(bits, p, q, offset=1, *, extra=0, flip=False, backend="auto"):
    x = board(bits, p, q, offset, extra)
    u = port.prepare(len(bits), p, q, (), offset=offset)
    # Both possible commands use exactly the same windows.
    days = [u.event-8+2552*(427*extra+i) for i in range(len(bits)+1)]
    rows = [(t, t+x.start, 13) for t in days]
    jobs = [(t+4, t+4+x.start+5, 2) for t in days]
    later = [(t+6, t+6+x.start+1, 3) for t in days]
    windows = sorted(rows+jobs+later)
    n = bits.count("1")
    t = days[n]
    change = (t, t+x.start+12) if flip else None
    engine, values = sample(x, windows, backend, flip=change)
    data = dict(zip(windows, values, strict=True))
    prior, result, gates = (data[v[n]] for v in (rows, jobs, later))
    y = Read(engine, t, int(prior[-1]), "".join(prior[i] for i in (0, 3, 5, 6)),
             str(1-int(result[0]))+result[1], int(gates[2]), int(gates[0]))
    b = (p & q) ^ flip
    m = 427*extra+n
    d, e, f = m & 1, m >> 1 & 1, m >> 2 & 1
    toggle = f ^ (d & (1-b))
    carry = int(not e or not (d or f) or (not b and m % 8 == 7))
    if y != Read(engine, t, p & q, f"{m % 16:04b}", f"{(m+b) % 4:02b}", toggle, carry):
        raise AssertionError(y)
    return y
