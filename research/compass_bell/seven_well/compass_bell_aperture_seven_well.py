"""A recurring CTS read of moving Rule 30 probes. No stationary alarm."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell.seven_spring.compass_bell_aperture_seven_spring import east
from research.compass_bell.seven_twist.compass_bell_aperture_seven_twist import GLYPHS, TABLE

BASE = 32500
PHASES = 8*BASE


class Frame(NamedTuple):
    k: int
    t: int
    data: tuple[int, ...]


class Pulse(NamedTuple):
    phase: int
    next_appended_digit: int
    index: int | None


def packed(g):
    return (GLYPHS[g] << 45) | (0x35DE*((1 << 45)-1)//32767)


def _digits(x, width):
    return tuple(((x >> i) & 1)+2*(i == 73) for i in range(width))


def start(b):
    x = (int(east(b)[::-1], 2) << 75) | packed("I")
    z = (2, 2)+_digits(x, max(77, x.bit_length()+3))
    return Frame(len(z).bit_length(), 0, z)


def _dc(t, x, y):
    return 30+58*t+12*x+3*y


def tokens(frame):
    """One one-hot token index per token in the initial frame."""
    k, t, data = frame
    return (8+6, 8)*(1 << k)+(4,)+tuple(_dc(t, x, x) for x in data)+(20+58*t,)


@lru_cache(maxsize=None)
def width(code):
    """Binary width, including all zero heads after the single one."""
    if code < 8:
        d = {2: 7, 3: 1, 6: 5}.get(code, 0)
    elif code < 20:
        x, stage = divmod(code-8, 3)
        d = 2*x if stage == 0 else 0
    else:
        i = (code-20) % 58
        if i < 10:
            d = (2-i) % 8 if i >= 2 else 0
        else:
            y, stage = divmod(i-10, 3)
            d = 2*(y % 4) if stage == 1 else 0
    return BASE*(8+d)


@lru_cache(maxsize=None)
def _letters(t, g, a, b, c):
    """Final local pass. Negative entries name the three special tokens."""
    v = (a ^ (b | c)) & 1
    if b < 2:
        return (v,)
    load = t in (279, 559)
    if c >= 2:
        if load:
            return (2, 2)+_digits(packed(g if t == 279 else "I"), 75)
        return (2,)
    if a >= 2:
        return () if load else (2+((t+1) % 7 != 0),)
    if t == 27:
        return (-3, -1-v, -4)
    return (v+2*(not load),)


@lru_cache(maxsize=None)
def appendant(g, phase):
    """Tokens appended at a one head, indexed by the binary CTS phase."""
    p, code = divmod(phase, BASE)
    if code < 2:
        return (_dc(28, 2+code, 2+code),)
    if code in (2, 3):
        return ()
    if code == 4:
        return (5+(p == 4),)
    if code in (5, 6):
        return (7,)
    if code == 7:
        return (4,)
    if code < 20:
        x, stage = divmod(code-8, 3)
        if stage == 0:
            return (9+3*((p//2+x) % 4),)
        if stage == 1:
            return (16, 10) if p == 4 else (code+1,)
        return (code-2,)
    t, i = divmod(code-20, 58)
    u = (t+1) % 560
    if i == 0:
        return (code+1,)
    if i == 1:
        if p & 1:
            pad = _dc(u, 0, 0)+2
            return pad, pad, 22+58*u+p
        return (code+1+p,)
    if i < 10:
        return (code-i,)
    xy, stage = divmod(i-10, 3)
    x, y = divmod(xy, 4)
    if stage == 0:
        return (code+1,)
    if stage == 2:
        return (code-2,)
    z = (p//2+y) % 4
    if not p & 1:
        return (_dc(t, x, z)+2,)
    entries = _letters(t, g, (x-2*z+y) % 4, (x-z) % 4, x)
    return tuple(-1-q if q < 0 else _dc(u, q, q)+2 for q in entries)


def direct(frame, g, edit=False):
    """Execute all token passes. Skip only runs of zero heads."""
    k, t, data = frame
    n = 2 << k
    if not len(data) <= n//2 or data[-2:] != (0, 0):
        raise ValueError("the frame needs sufficient clock and right padding")
    if n > 4096:
        raise ValueError("use advance for large clocks")
    word = tokens(frame)
    ticks = 0
    hit = None
    for _ in range(3*(n-1)):
        pending = []
        for code in word:
            phase = (ticks+code) % PHASES
            if phase < 2:
                if hit is not None:
                    raise AssertionError("two tickets in one update")
                hit = Pulse(phase, 2+(phase ^ edit), ticks+code)
                phase ^= edit
            pending.extend(appendant(g, phase))
            ticks += width(code)
        word = pending
    z = tuple((i-30-58*((t+1) % 560))//15 for i in word[2*n+1:-1])
    next_frame = Frame(k+1, (t+1) % 560, z)
    if tuple(word) != tokens(next_frame) or ticks % PHASES:
        raise AssertionError("bad final frame")
    return next_frame, hit, ticks


def _sums(data, n):
    """Accumulate ceil(sum(Y)/4) over Y = X, PX, ..., P**(n-2)X."""
    m = len(data)
    q = 2 << (m-1).bit_length()
    if n < q or n % q:
        raise ValueError("insufficient prefix clock")
    lo = sum((x & 1) << i for i, x in enumerate(data))
    hi = sum((x >> 1) << i for i, x in enumerate(data))
    mask = (1 << m)-1
    total = 0
    omitted = 0
    # D is inverse to P. Two bit planes implement x_i - x_{i-1} mod 4.
    for i in range(q):
        piece = (lo.bit_count()+2*hi.bit_count()+3)//4
        total += piece
        if i == 1:
            omitted = piece
        hi = (hi ^ (hi << 1) ^ (~lo & (lo << 1))) & mask
        lo = (lo ^ (lo << 1)) & mask
    return (n//q)*total-omitted


def cost(frame):
    """Binary CTS bit steps of a complete epoch. See the companion note."""
    k, t, data = frame
    n = 2 << k
    growth = 2+75*(t in (279, 559))
    plain = 24*(n+len(data)+2)*(n-1)
    clocks = 4*(3**(k+1)-n)
    passes = 8*_sums(data, n)
    final = 12+8*(n+growth)+24*(t == 27)
    return BASE*(plain+clocks+passes+final)


def advance(frame, g, edit=False, timed=False):
    """Accelerate the repeated prefix passes without enumerating the clock."""
    k, t, data = frame
    values = bytes(data)
    r = values.index(2)
    if values[r+1] < 2 or values[r+75] < 2:
        raise ValueError("missing boundary or probe tag")
    m = len(data)
    # Each byte holds a data bit and a tag. The cell between the two
    # recovered lags uses the low bit of (a XOR (b OR c)).
    mask = ((1 << (8*m))-1)//255
    x = int.from_bytes(values, "little") & mask
    result = bytearray((((x << 16) ^ ((x << 8) | x)) & mask).to_bytes(m, "little"))
    result[r+1:r+3] = 2, 2+((t+1) % 7 != 0)
    where = None
    if t in (279, 559):
        result[r+3:r+3] = _digits(packed(g if t == 279 else "I"), 75)
    else:
        pos = r+3+73
        if t == 27:
            where = pos
            phase = result[pos]
            result[pos] ^= edit
        result[pos] += 2
    result.extend((0, 0))
    ticks = cost(frame) if timed else None
    hit = None
    if where is not None:
        # Remaining cells including this ticket, plus the end marker and reset.
        suffix = BASE*(8*(len(result)-where)+24)
        offset = ticks-suffix+phase if timed else None
        hit = Pulse(phase, result[where], offset)
    return Frame(k+1, (t+1) % 560, tuple(result)), hit, ticks


def replay(edits, g="X", b=0, timed=False):
    """Read one ticket per period, with optional absolute binary head indices."""
    if set(edits)-{"0", "1"} or g not in TABLE or b not in (0, 1):
        raise ValueError("binary controls and starting bit with a Twist command required")
    frame = start(b)
    now = 0
    pulses = []
    for i in range(max(0, 560*len(edits)-532)):
        frame, hit, elapsed = advance(frame, g, edits[i//560] == "1", timed)
        if hit:
            if timed:
                hit = hit._replace(index=now+hit.index)
            pulses.append(hit)
        if timed:
            now += elapsed
    return pulses


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("edits", nargs="?", default="00")
    parser.add_argument("--gate", choices=TABLE, default="X")
    parser.add_argument("--start", type=int, choices=(0, 1), default=0)
    parser.add_argument("--timed", action="store_true")
    args = parser.parse_args()
    for pulse in replay(args.edits, args.gate, args.start, args.timed):
        print(pulse)
