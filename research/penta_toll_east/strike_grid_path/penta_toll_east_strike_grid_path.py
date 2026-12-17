"""Small exact checks for the Cadence one-cell paths.

These cover the sparse register, replay calendar and clock acquisition.
The complete proof of the finite recording reader is in FifoCadenceSync.
No attempt is made here to materialize a universal machine or replay
an entire halting computation with its astronomical moving period.
"""

from argparse import ArgumentParser

from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import UNIT
from research.general.rule30.rule30 import Row, binary

RETURN = 7 * UNIT


def log2(n):
    if n < 0:
        raise ValueError("expected a natural number")
    return max(0, n.bit_length()-1)


def code(z):
    if z < 0:
        raise ValueError("expected a natural number")
    digits = f"{z:b}" if z else ""
    return "".join("1"+b for b in digits)+"0"


def parse(word):
    word = binary(word)
    z = 0
    for i in range(0, len(word), 2):
        if word[i] == "0":
            return z
        if i+1 < len(word):
            z = 2*z+int(word[i+1])
    return None


def cell(k):
    return 6*k*k


def scatter(word):
    data = ["0"]*cell(len(binary(word)))
    for i, b in enumerate(word):
        data[cell(i)] = b
    return "".join(data)


def axis(t):
    a = log2(t)
    k = max(0, a-(1 << log2(a)))
    return -(k//2) if k % 2 else k//2


def site(t):
    if t < 0:
        raise ValueError("negative time")
    return t+(axis(t) if t % 3 else 8+cell(t//3))


def opening(z, eastern="", *, west="0"):
    """Raw Rule 30 light cones for all startup bits. No moving read needed."""
    header = code(z)
    row = Row(scatter(header)+eastern, start=8, left=west)
    answer = []
    for k in range(len(header)):
        t = 3*k
        j = site(t)
        for bits in row.cone(j, j, t):
            bit = bits[0]
        answer.append(str(bit))
    return "".join(answer)


def block(j, e, s, cut):
    if min(e, s, cut) < 0:
        raise ValueError("expected nonnegative exponent, time and cutoff")
    index = 2*abs(j)+int(j < 0)
    return (1 << (log2(index+e+log2(s)+log2(cut)+4)+1))+index


def scheduled(j, e, s, cut):
    """Tick on the first path, at relative site j and time s modulo 2^e."""
    u = (1 << block(j, e, s, cut))+s
    return u+(0 if u % 3 else 1 << e)


def date(j, e, s, cut):
    """Tick on the self-synchronizing path with mod-seven phase five."""
    u = (1 << block(j, 3*e+5, s, cut))+s
    return u+(12-u % 7)*(1 << (3*e))


def starts(t):
    return t == RETURN << log2(t//RETURN)


def synced_site(t, idle):
    """Provide idle as the 3,670,016-entry western address table in Sync.idle."""
    if t < 0:
        raise ValueError("negative time")
    if t % 7 == 3:
        return site(t)
    if t % 7 == 5:
        return t+axis(t)
    if starts(t) or (t % 7 == 1 and starts(t-1)):
        return 1
    return idle[t % RETURN]


def acquire(word):
    """Return the recovered starting tick, or None until two pairs arrive."""
    a = binary(word).find("11")
    if a < 0:
        return None
    b = word.find("11", a+1)
    return b-2*a if b >= 0 else None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("register", type=int, nargs="?", default=37)
    args = parser.parse_args()
    if not 0 <= args.register < 1 << 16:
        parser.error("the small cone demo supports registers from 0 through 65535")
    result = opening(args.register, "1000101", west="101")
    print("register", args.register, "samples", result, "decoded", parse(result))
    if result != code(args.register) or parse(result) != args.register:
        raise AssertionError("raw cones disagree with the sparse header")
