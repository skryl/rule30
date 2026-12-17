"""Needle's monotone one-cell path, clocks and raw finite witnesses.

The deterministic path depends only on the tick. This module verifies
the timing mechanism on small cones and provides the address formulas.
The all-input late decoder is proved in FifoCadenceDecode.lean.
"""

from argparse import ArgumentParser

from research.penta_toll_east.strike_grid_path.penta_toll_east_strike_grid_path import log2
from research.general.rule30.rule30 import Row, binary

MARK = "1101100100"
WEST = "0111001101010010100100100010"
PACKET = "01001100"


def advance(word):
    """One exact right-moving Rule 30 cone step with both open edges removed."""
    w = list(map(int, binary(word)))
    return "".join(str(a ^ (b | c)) for a, b, c in zip(w, w[1:], w[2:]))


def diagonal(word):
    values = []
    while word:
        values.append(word[0])
        word = advance(word)
    return "".join(values)


def forbidden():
    values = {diagonal(f"{u:09b}") for u in range(512)}
    return {f"{u:05b}" for u in range(32)} - values


def witness():
    """Replay the western contact, checking both 19-bit commands."""
    if WEST[-19:] != f"{140453:019b}"[::-1]:
        raise AssertionError("incorrect first command")
    active = WEST+PACKET
    answer = []
    for t in range(1, 14):
        active = advance(active)
        if t <= 10:
            answer.append(active[int(2 <= t <= 9)])
    if active[:9] != WEST[-9:]:
        raise AssertionError("second command disagrees after 13 ticks")
    return "".join(answer)


def wave(i):
    if i < 4:
        return 0
    m = 1 << (log2(i)-2)
    if i <= 5*m:
        return i-4*m
    return 6*m-i if i <= 7*m else i-8*m


def ray(t):
    if t < 0:
        raise ValueError("negative tick")
    q = log2(t)
    baseline = wave(q//2)-28
    bump = q >= 8 and q % 2 == 1 and baseline == -28 and 2 <= t-(1 << q) < 10
    return baseline+int(bump)


def site(t):
    return t+ray(t)


def visit(j, s, p, cut):
    """A tick T > cut on ray j, with T = s + v*p and v > 0."""
    if p <= 0 or min(s, cut) < 0:
        raise ValueError("positive period and nonnegative time and cutoff required")
    n = log2(s+p)+log2(cut)
    m = 1 << (log2(abs(j+28)+n+4)+1)
    q = 2*(4*m+j+28 if j >= -28 else 6*m-(j+28))
    return s+p*((1 << q)//p+1)


def acquire(word):
    a = binary(word).find(MARK)
    if a < 0:
        return None
    b = word.find(MARK, a+1)
    if b < 0:
        return None
    return (1 << (b-a).bit_length())+1-b


def raw_witness():
    """Direct independent cone computation in laboratory coordinates."""
    x = Row(WEST+PACKET, start=-28)
    return "".join(str(list(x.cone(j, j, t))[-1][0]) for t in range(1, 11)
                   for j in [t-28+int(2 <= t <= 9)])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify-stock", action="store_true",
                        help="regenerate the western command prefix using the preload tools")
    args = parser.parse_args()
    if args.verify_stock:
        from research.penta_toll_east.strike_grid_cadence.penta_toll_east_strike_grid_cadence import stock
        if stock("00")[-28:] != WEST:
            raise AssertionError("western stock mismatch")
    print("absent on straight diagonals", sorted(forbidden()))
    print("ten-bit clock contact", raw_witness())
    if witness() != MARK or raw_witness() != MARK:
        raise AssertionError("incorrect timing word")
