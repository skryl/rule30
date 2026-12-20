"""Route a delayed raw command into an independently fitted diagonal program."""

from functools import cache

from research.general.grid_revisit.grid_revisit_phase_fork_wake_table import receiver, ternary
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_phase import tick

J = -57928
SINGLE = (0, 0, 14)
COPY = (5, 3, 17)
OPPOSITE = (6, 38, 17)
SECOND = ((14, 9323, 23), (14, 5643, 23))


def due(k):
    return 55318+36720*k


def date(k, pad=SINGLE):
    return due(k)+pad[2]


def _clock(cells, ticks):
    """Pack the two columns of a repeating effective boundary, tick zero low."""
    n = len(cells)
    copies, rest = divmod(ticks, n)
    def packed(bit):
        bits = "".join(str(q >> bit & 1) for q in cells)
        return int((bits*copies+bits[:rest])[::-1] or "0", 2)
    return packed(0), packed(1), ticks


def _rewind(east, western):
    """Recover one temporal column at a time from its terminal bit.

    The OR of the two eastern columns gives the XOR differences of the
    new column. A parallel prefix XOR and its last bit fix the full history.
    """
    a, b, ticks = east
    low = (1 << ticks)-1
    result = []
    for bit in reversed(western):
        prefix = a | b
        shift = 1
        while shift < ticks:
            prefix ^= (prefix << shift) & low
            shift *= 2
        x = int(bit) ^ (prefix >> (ticks-1) & 1)
        result.append(str(x))
        a, b = ((prefix << 1) & low) ^ (low if x else 0), a
    return "".join(reversed(result))


@cache
def _idle(k):
    pairs = receiver()[1]
    return _clock([pairs[(603+i) % 68] for i in range(68)], due(k))


@cache
def _guide(pad):
    width, seed, wait = pad
    word = (0x151011D0D480 << width) + seed
    cells = []
    for _ in range(wait):
        cells.append(word & 3)
        word = tick(word)
    return _clock(cells, wait)


def prefix(a, western, pad=SINGLE):
    """Compute the initial western patch without a control or lateness input."""
    width, seed, _ = pad
    target = _rewind(_guide(pad), binary(western))
    if width:
        target += f"{seed:0{width}b}"[::-1]
    return _rewind(_idle(a), target)


def install(k, c, western, *, pad=SINGLE, base=None):
    """Place a command at record 4*k. western is the desired contact strip.

    For pad=SINGLE the strip occupies [J-len(western), J) in the moving
    frame at tick 55332+36720*k. With a pad of width r subtract r from J.
    An optional base selects one fixed prefix for k=base+2**(r+len)*m.
    """
    a = k if base is None else base
    if a < 0 or k < a or (k-a) % (1 << (len(western)+pad[0])):
        raise ValueError("k must be in the chosen progression")
    row = ternary(0, 0, c, 0, k=k)
    patch = prefix(a, western, pad)
    return Row(patch+row.data[32:], J-len(patch), right=row.right)


def stream(j, k, u, c):
    """Initial core for a delayed infinite program, given its first pairs.

    The diagonal input at site j-1 and tick date(k)+n is u[n]. Pass
    two-character binary strings or integers 0 through 3. This returns
    the exact row from j-2*(date(k)+len(u)) eastward. Earlier sites
    depend on the continuation and are represented by zero here.
    """
    from research.general.lamp_stop.borrow import fit

    digits = tuple(f"{q:02b}" if isinstance(q, int) else q for q in u)
    data = install(k, c, fit(digits))
    width = 2*(date(k)+len(digits))
    extra = max(0, width-len(data.data))
    copies = (extra+len(data.right)-1)//len(data.right)
    return Row(data.data+data.right*copies, j-width, right=data.right)
