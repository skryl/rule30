"""A binary CTS scanning an entire period-155 command-machine orbit."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell.seven_well import compass_bell_aperture_seven_well as well
from research.watch.program import watch_program
from research.watch.quarter import watch_quarter
from research.watch.store.watch_store import left_cone


class Frame(NamedTuple):
    k: int
    t: int
    d: int
    m: int
    bits: int

    @property
    def data(self):
        return tuple(((self.bits >> i) & 1)+2*(i <= self.d+2) for i in range(self.m))


def _columns():
    a, b = 958, 640
    for _ in range(155):
        yield a
        a, b = ((a >> 1) | ((a & 1) << 9)) ^ (a | b), a


COLUMNS = tuple(_columns())
BINARY = bytes.maketrans(b"\0\1", b"01")


def west(t, i):
    return (COLUMNS[(t+1-i) % 155] >> (t % 10)) & 1


def prepare(commands, x, k=None):
    """x begins at physical site 1 of the unshifted command machine."""
    if x < 0:
        raise ValueError("negative word")
    d = 31*(len(watch_program.plan(commands))//2)
    m = d+5+max(1, x.bit_length())
    if k is None:
        k = m.bit_length()
    if k < (m-1).bit_length():
        raise ValueError("insufficient clock")
    left = int(left_cone(commands, d+2).translate(BINARY), 2)
    return Frame(k, 0, d, m, left | (x << (d+2)))


def counter(n, m, gate=6, a=0, b=0, ops="", extra=0):
    """Independent left program and right input of the quarter register."""
    cs = watch_quarter.commands(gate, n, ops)
    x = watch_quarter.pack(m+4, watch_quarter.load(a, b, extra))
    return cs, x


def tokens(f):
    """The two label-bearing digits are at the very start of the data."""
    data = f.data
    result = list(well.tokens(well.Frame(f.k, 28, data)))
    for i in range(2):
        result[(2 << f.k)+1+i] = well._dc(f.t, data[i], data[i])
    return tuple(result)


def positions(f):
    """Positions of all ones in the initial binary tape of the frame."""
    index = 0
    for code in tokens(f):
        yield index+code
        index += well.width(code)


def decode(ones):
    """Reconstruct the encoded window and the phase of its western tail."""
    data = []
    t = None
    for i in ones:
        code = i % well.BASE
        if code < 20:
            continue
        label, j = divmod(code-20, 58)
        if j >= 10 and (j-10) % 3 == 0:
            if t is None:
                t = label
            data.append((j-10)//12)
    d = max(0, sum(q >= 2 for q in data)-3)
    return t or 0, d, len(data), sum((q & 1) << i for i, q in enumerate(data))


def cell(t, a, b, c):
    """Final pass for the watch sensor. Negative numbers denote special tokens."""
    if b < 2 <= c:
        return (2+west((t+1) % 310, 0),)
    if a < 2 <= b:
        a = west(t, -1)
    elif b >= 2 > c and a & 1 == 0 and (b & 1 or not c):
        return -3, -1-(b & 1), -4
    return ((b & 2)+((a ^ (b | c)) & 1),)


@lru_cache(maxsize=None)
def appendant(phase):
    p, code = divmod(phase, well.BASE)
    if code < 20 or p % 2 == 0:
        return well.appendant("X", phase)
    t, i = divmod(code-20, 58)
    if i == 1:
        pad = well._dc(28, 0, 0)+2
        return pad, pad, 22+58*28+p
    if i < 10 or (i-10) % 3 != 1:
        return well.appendant("X", phase)
    x, y = divmod((i-10)//3, 4)
    z = (p//2+y) % 4
    a, b = (x-2*z+y) % 4, (x-z) % 4
    label = (t+1) % 310 if b < 2 <= x or a < 2 <= b else 28
    return tuple(-1-q if q < 0 else well._dc(label, q, q)+2 for q in cell(t, a, b, x))


def direct(f):
    """Enumerate binary one heads. Skip only the intervening zero runs."""
    n = 2 << f.k
    if n > 4096:
        raise ValueError("use advance for large clocks")
    word = tokens(f)
    elapsed = 0
    pulse = None
    for _ in range(3*(n-1)):
        emitted = []
        for code in word:
            phase = (elapsed+code) % well.PHASES
            if phase < 2:
                if pulse:
                    raise AssertionError("duplicate ticket")
                pulse = well.Pulse(phase, 2+phase, elapsed+code)
            emitted.extend(appendant(phase))
            elapsed += well.width(code)
        word = emitted
    data = tuple(((code-20) % 58-10)//12 for code in word[2*n+1:-1])
    bits = sum((q & 1) << i for i, q in enumerate(data))
    result = Frame(f.k+1, (f.t+1) % 310, f.d+1, f.m+2, bits)
    if tuple(word) != tokens(result) or elapsed % well.PHASES:
        raise AssertionError("bad epoch boundary")
    return result, pulse, elapsed


def advance(f, timed=False):
    """Bit-parallel version of the last pass, with optional full elapsed cost."""
    k, t, d, m, bits = f
    a, b, c = ((bits >> (d+j)) & 1 for j in (1, 2, 3))
    elapsed = well.cost(well.Frame(k, 28, f.data)) if timed else None
    pulse = None
    if not a and (b or not c):
        index = None
        if timed:
            elapsed += 24*well.BASE
            suffix = well.BASE*(8*(m+2-(d+3))+24)
            index = elapsed-suffix+b
        pulse = well.Pulse(b, 2+b, index)
    t1 = (t+1) % 310
    inside = ((bits << 1) | west(t, -1)) ^ (bits | (bits >> 1))
    return Frame(k+1, t1, d+1, m+2, (inside << 1) | west(t1, 0)), pulse, elapsed


def replay(commands, x, ticks, timed=False):
    """Compare every scanned window to an independent packed physical cone."""
    if ticks < 0:
        raise ValueError("negative number of ticks")
    f = prepare(commands, x)
    radius = f.d+2*ticks+9
    row = int(left_cone(commands, radius+1).translate(BINARY), 2) | (x << (radius+1))
    total = 0
    for t in range(ticks):
        if row >> (radius-f.d-1) != f.bits:
            raise AssertionError(f"bad window at {t}")
        if any((row >> (radius-f.d-1+i)) & 1 != west(f.t, i) for i in range(-7, 1)):
            raise AssertionError(f"western phase disagrees at {t}")
        f, pulse, elapsed = advance(f, timed)
        if bool(pulse and pulse.phase) != ((row >> radius) & 3 == 2):
            raise AssertionError(f"alarm disagrees at {t}")
        if timed:
            if pulse:
                pulse = pulse._replace(index=total+pulse.index)
            total += elapsed
        yield pulse
        row = (row << 1) ^ (row | (row >> 1))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--counts", type=int, nargs=2, metavar=("LEFT", "RIGHT"))
    parser.add_argument("--gate", type=int, default=6)
    parser.add_argument("--bits", type=int, nargs=2, default=(0, 0))
    parser.add_argument("--ops", default="")
    parser.add_argument("--word", type=lambda v: int(v, 0), default=164)
    parser.add_argument("--ticks", type=int, default=400)
    parser.add_argument("--timed", action="store_true")
    args = parser.parse_args()
    cs, x = (counter(*args.counts, args.gate, *args.bits, args.ops)
             if args.counts else ((), args.word))
    events = list(replay(cs, x, args.ticks, args.timed))
    first = next(((i, e) for i, e in enumerate(events) if e and e.phase), None)
    earlier = sum(e is not None for e in events[:first[0] if first else len(events)])
    print(args.ticks, "ticks verified")
    print(earlier, "initial negative probes")
    print("first mark in range", first)
