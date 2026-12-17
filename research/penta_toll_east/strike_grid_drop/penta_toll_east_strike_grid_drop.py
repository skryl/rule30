"""Finite replays of the two causal Cadence observers.

The raw witness and the archive use real Rule 30 trajectories. The
Lean result in FifoCadenceDropDecode covers unbounded inputs. This
module does not materialize a doubly compiled universal queue.
"""

from argparse import ArgumentParser

from research.penta_toll_east.strike_grid_needle.penta_toll_east_strike_grid_needle import advance
from research.penta_toll_east.strike_grid_path.penta_toll_east_strike_grid_path import log2
from research.general.rule30.rule30 import Row, binary

MARK = "11011011"
WEST = f"{20241468566986483538029:076b}"[::-1]
COMMANDS = (140453, 140453, 140453, 136046)
PITCH = 3518437343100928


def glide_depth(t):
    return max(0, log2(t)-1)


def glide_origin(word):
    """First high of a valid Glide recording started before 2**gap."""
    a = binary(word).find("1")
    if a < 0:
        return None
    if a < 3:
        raise ValueError("outside the early-start guarantee")
    k = log2(a-1)
    return (1 << (k+1))-a, k


def pause(m):
    """Drop's pause on entering relative ray -m, for m positive."""
    if m < 0:
        raise ValueError("negative depth")
    return (1 << (2*m+4)) + (1 << log2(m)) + 11


def depth(t):
    m = max(0, log2(t)-4)//2
    return m-1 if m and t < pause(m) else m


def site(t):
    return t-depth(t)


def visit(d, t, *, glide=False):
    """One date on the path with the right relative ray and time residue."""
    if min(d, t) < 0:
        raise ValueError("expected nonnegative depth and time")
    return (1 << (d+1 if glide else 2*d+5)) + t % (1 << (d+1))


def origin(a, b):
    """Two observed mark offsets, with arbitrarily many missed marks."""
    if not 0 <= a < b:
        raise ValueError("expected increasing mark offsets")
    return pause(depth(2*(b-a)))-b-4


def acquire(word):
    word = binary(word)
    a = word.find(MARK)
    if a < 0:
        return None
    b = word.find(MARK, a+1)
    return None if b < 0 else origin(a, b)


def witness():
    """Check each 19-bit command and evolve the western cone exactly."""
    w = WEST
    for q in COMMANDS:
        if w[-19:] != f"{q:019b}"[::-1]:
            raise AssertionError("incorrect western command")
        # The guards make all seven unconstrained bits irrelevant.
        w += "0000000"
        for _ in range(13):
            w = advance(w)
    w = WEST
    answer = []
    for t in range(1, 15):
        w = advance(w)
        if t >= 7:
            answer.append(w[6+int(t < 11)])
    return "".join(answer)


def raw_witness(east=""):
    """Independent direct light cones, in stationary coordinates."""
    row = Row(WEST+binary(east), start=-76)
    return "".join(str(list(row.cone(j, j, t))[-1][0]) for t in range(7, 15)
                   for j in [t-70+int(t < 11)])


def record(row, n, *, glide=False):
    """Exact raw one-cell recording on a row known blank at all sites > 0."""
    if n < 0 or "1" in row.right or any(row[i] for i in range(1, row.start+len(row.data))):
        raise ValueError("need a nonnegative length and a blank eastern half-line")
    lag = glide_depth if glide else depth
    m = lag(n)
    z = sum(row[i-m] << i for i in range(m+1))
    w = []
    for t in range(n):
        w.append(str((z >> (m-lag(t))) & 1))
        z ^= (z >> 1) | (z >> 2)
    return "".join(w)


def fetch(row, cut, recording, i, t):
    """Return the observed offset and bit. None marks a synthesized bit.

    'row' stands for the initial row recovered by Drop's width scan.
    An insufficient recording has no result.
    """
    if min(cut, t) < 0:
        raise ValueError("negative tick")
    d = t-i
    if d >= log2(cut):
        j = visit(d, t)-cut
        return (j, int(recording[j])) if j < len(recording) else None
    if d < 0:
        return None, 0
    t0 = t % (1 << (d+1))
    j = t0-d
    return None, list(row.cone(j, j, t0))[-1][0]


def span(program_numeral, entry, counter, table_length):
    """Literal end position for a small interpreter numeral.

    The four arguments are natural numbers. The same formula holds for
    the full fixed table, whose numeral is too large for this replay.
    """
    if min(program_numeral, entry, counter, table_length) < 0:
        raise ValueError("expected natural numbers")
    level = log2(7**program_numeral * 11**counter) + 3*entry
    length = ((1 << (level+1))+2)*PITCH + 4194304
    pad = (22-length % 12) % 12
    return 7 + 2 + pad + 1 + length + table_length + 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify-stock", action="store_true",
                        help="regenerate both Cadence control prefixes with the preload tools")
    args = parser.parse_args()
    if witness() != MARK or raw_witness() != MARK:
        raise AssertionError("timing word mismatch")
    print(f"Drop timing word {MARK}, verified four commands and eight independent cones")
    if args.verify_stock:
        from research.penta_toll_east.strike_grid_cadence.penta_toll_east_strike_grid_cadence import stock
        for letter in ("00", "01"):
            if stock(letter)[-76:] != WEST:
                raise AssertionError(f"unexpected {letter} control")
            print(f"Verified the 76 western cells for gate {letter}", flush=True)
