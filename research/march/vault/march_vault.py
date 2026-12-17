"""Two input pins, four moving memory states and a delayed truth table."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.moving_reel.march.moving_reel_march import columns
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

LOAD = (0x3563e54, 0x287, 0x800023)
HOLD = (0x3563e54, 0x087, 0x800023)
RECORD = (0x17d2, 0x12d2, 0x18f7, 0x084a)
GATES = (
    (0x3577e14, 0x185, 0x8081c3),
    (0x3543e94, 0xaa6, 0x838002),
    (0x3573b54, 0x88a, 0x800402),
    (0x3543e74, 0x696, 0x838102),
    (0x356b654, 0x4b7, 0x800923),
    (0x352ae54, 0x180f, 0x804123),
    (0x354365c, 0x18b7, 0x83c103),
    (0x352ae54, 0x37, 0x804123),
    (0x352ae54, 0x10a7, 0x804023),
    (0x356ea4c, 0x97, 0x800033),
    (0x3542a5c, 0xa8f, 0x83c103),
    (0x3573e5c, 0x1a86, 0x808002),
    (0x3543a74, 0x148f, 0x838183),
    (0x3563e5c, 0xfa6, 0x898002),
    (0x357fe50, 0x15, 0x80010f),
    (0x3567e50, 0x89f, 0x81010f),
)


def western(program, width):
    """Solve each block from the suffix it must leave at the next station."""
    tail = bytearray(int(bit(251-i)) for i in range(width))
    for a, arm, b in reversed(program):
        new = bytearray((arm >> i) & 1 for i in reversed(range(13)))
        for i in range(width-13):
            new.append(a & 1)
            a, b = (a | b) ^ (a >> 1) ^ (tail[i] << 25), a
        tail = new
    return "".join(map(str, reversed(tail)))


def inputs(x, y):
    if x not in (0, 1) or y not in (0, 1):
        raise ValueError("expected two bits")
    return f"{0x3a3 + 8*x + 16*y:013b}"[::-1]

def replay(x, y, n, f=None, m=0, *, tail="0", full=False, backend="auto"):
    """Load, hold n times, then optionally compute and hold m more times."""
    if n < 0 or m < 0 or (f is not None and not 0 <= f < 16):
        raise ValueError("invalid delay or truth table")
    data = inputs(x, y)
    program = [LOAD] + [HOLD]*n
    expected = [int(data[::-1], 2)] + [RECORD[x+2*y]]*(1+n)
    if f is None:
        if m or full:
            raise ValueError("the infinite tape takes a finite observation horizon only")
        width = 39*(n+1)+64
        stream = columns()
        west = "".join(str(next(stream)[0] & 1) for _ in range(width-13))
        west = west[::-1]+f"{LOAD[1]:013b}"[::-1]
    else:
        program += [GATES[f]] + [HOLD]*m
        answer = (f >> (x+2*y)) & 1
        expected += [RECORD[1-answer]]*(m+1)
        width = 845*len(program) if full else 39*len(program)+64
        west = western(program, width)
    row = Row(west+data, -width, "".join(bit(251-width-i) for i in range(143)), tail)
    samples = [(26*j, -13*j, 13) for j in range(len(expected))]
    used, rows = sample(row, samples, backend)
    actual = [int(w[::-1], 2) for w in rows]
    if actual != expected:
        raise AssertionError((x, y, n, f, m, expected, actual))
    return used, actual
