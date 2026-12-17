"""Moving Rule 30 probes from a fixed, eventually periodic western tail."""

from argparse import ArgumentParser

from research.compass_bell.seven_twist.compass_bell_aperture_seven_twist import GLYPHS, TABLE
from research.general.rule30.rule30 import Row


def _stock(g):
    """75 literal bits at sites 0 through -74, in that order."""
    return bytearray(f"{GLYPHS[g]:030b}"+f"{0x35DE:015b}"*3, "ascii")


def west(g, width):
    """The true reservoir at sites 1-width through 0, in increasing order."""
    track = [_stock("I"), _stock(g)]
    column = int("1111110"*40, 2)
    a, b = [column, column], [0, 0]
    for j in range(width-75):
        for k in range(2):
            # The final bit of one column comes from the other slot
            # 75 positions closer to the front.
            track[k].append(48+(a[k] & 1))
            high = (track[1-k][j] & 1) << 280
            a[k], b[k] = (((a[k] | high) >> 1) ^ (a[k] | b[k])), a[k]
    return track[0][:width][::-1].decode()


def east(b):
    """Starting sites 1 onward. The unbounded remainder is blank."""
    x = (0x77C657C1 << 15) | 0x35DE
    for i in range(28 if b else 56):
        x = ((x << 1) | (i % 7 != 0)) ^ (x | (x >> 1))
    return f"{x:b}"[::-1]


def cut(g, b, n):
    """An exact finite cone for the first n periods, with unused zero padding."""
    left = west(g, 710*n+10)
    return Row(left+east(b), 1-len(left), "0", "0")


def replay(edits, g="X", b=0):
    """Read the two commands, state and generated probe in each period."""
    if set(edits)-{"0", "1"} or g not in TABLE or b not in (0, 1):
        raise ValueError("binary controls and starting bit with a Twist command required")
    row = cut(g, b, len(edits))
    x = int(row.data[::-1], 2)

    def check(site, value):
        if (x >> (site-row.start)) & 1 != value:
            raise AssertionError((n, site, value))

    def play(t):
        nonlocal x
        for _ in range(t):
            x = (x << 1) ^ (x | (x >> 1))

    def slot(offset, gate):
        check(offset-8, int(TABLE[gate][0]))
        check(offset-2, int(TABLE[gate][1]))
        check(offset+3, b)

    states = str(b)
    for n, e in enumerate(edits):
        i = -150*n
        slot(i, "I")
        play(28)
        check(i-1, b)
        if e == "1":
            x ^= 1 << (i-1-row.start)
            b ^= 1
        play(252)
        slot(i-75, g)
        b = int(TABLE[g][b])
        play(280)
        check(i-150+3, b)
        states += str(b)
    return states


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("edits", nargs="?", default="00000000")
    parser.add_argument("--gate", choices=TABLE, default="X")
    parser.add_argument("--start", type=int, choices=(0, 1), default=0)
    args = parser.parse_args()
    print(replay(args.edits, args.gate, args.start))
