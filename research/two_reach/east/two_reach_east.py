"""The eastern wake of the rotation-only five-state clock.

Words are little-endian in site order. A cycle lasts 195 raw ticks,
then recenters the row 90 sites to the west. Only write() and the
optional externally supplied controls change a physical cell.
"""

from research.general.recurrent.recurrent import LEFT, _evolve
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS, evaluate
from research.two_feedback.full.two_feedback_search import path
from research.two_feedback.serial.two_feedback_serial import clock
from research.two_reach.monitor.two_reach_monitor import BLOCK, WIDE

MASK = (1 << 537)-1
STOCK = int(clock(285), 2)
START = -12418


def cycle(z):
    """Run the east side for five low slots with the exact western stock."""
    z = (z << 285) | STOCK
    for _ in range(195):
        z ^= (z >> 1) | (z >> 2)
    return z


def discovery():
    """Find the four finite witnesses by sampling an orbit of the wide packet."""
    assert STOCK >> 228 == BLOCK[0]
    z = WIDE[0]
    for _ in range(36):
        z = cycle(z)
    words = []
    for _ in range(4):
        words.append(z & MASK)
        z = cycle(z)
    return tuple(words)


WORDS = discovery()
TAPS = tuple(next(i for i in range(537)
                  if all((w >> i & 1) == (table >> q & 1)
                         for q, w in enumerate(WORDS)))
             for table in range(16))


def update(q, c):
    """State after the single-site input and four cycles of settling."""
    if q not in range(4) or c not in (0, 1):
        raise ValueError("invalid phase or control")
    return 1 if c and q == 3 else q


def write(z, c):
    """Force site +509 to the control value."""
    if z < 0 or c not in (0, 1):
        raise ValueError("invalid register or control")
    return (z & ~(1 << 509)) | (c << 509)


def east(n):
    """Exact east word of the unmodified natural-number state."""
    if n < 0:
        raise ValueError("negative magnitude")
    z = WORDS[0]
    for _ in range(n):
        z = cycle(z)
    return z


def row(z, width):
    """Complete row on the standard left background, blank at the right."""
    if not 0 <= z < 1 << width:
        raise ValueError("insufficient width")
    return Row(clock(-START)[::-1]+f"{z:0{width}b}"[::-1], START, LEFT)


def counter(n):
    return row(east(n), 537+285*n)


def certificates():
    """Recompute every retained width and plan in Phase, Write and Zero."""
    for phase, w in enumerate(WORDS):
        yield "Phase", phase, 0, path((w << 285) | STOCK, 822, 195)
    for control in (0, 1):
        for phase, w in enumerate(WORDS):
            word = (write(w, control) << 570) | int(clock(570), 2)
            yield "Write", phase, control, path(word, 1107, 390)
    for b, t in enumerate((204, 196)):
        for phase, w in enumerate(WORDS):
            yield "Zero", phase, b, path((w << 285) | STOCK, 822, t)


TAIL = (31, 7, 17, 15, 3, 11, 31, 23, 5, 15, 15, 3, 16,
        11, 31, 9, 15, 19, 31, 7, 23, 5, 31, 7, 1)


def archive(raw, s=2, extra=0):
    """Decode raw east sites into the commands whose execution wrote them.

    Measurements are ordered from oldest to newest. At time T = 39*n
    + extra, the j-th site lies T-1-57*j from the starting packet.
    The measurement sites are also freely programmable, using this
    same decoder to obtain the command sequence that writes them.
    """
    raw = tuple(raw)
    if s not in range(5) or extra < 0 or any(b not in (0, 1) for b in raw):
        raise ValueError("invalid raw data, initial state or delay")
    z = PACKETS[s]
    out = []
    for j, v in enumerate(raw):
        t = 39*(len(raw)-j)+extra
        b = v ^ (_evolve(z << 1, t) & 1)
        out.append(b)
        z = _evolve((z << 57) | BLOCK[b], 39)
    return tuple(out)


def payload(data, s, r, size, extra=0):
    """Write desired bits, then enter state r before a size-slot program.

    Sample at the end of that program plus extra ticks. Use only
    the program length. The program itself is supplied separately.
    """
    if r not in range(5) or size < 0 or extra < 0:
        raise ValueError("invalid state, program length or delay")
    word = archive(data, s, 39*(size+5)+extra)
    tail = TAIL[5*evaluate(word, s)+r]
    return word+tuple(tail >> i & 1 for i in range(5))
