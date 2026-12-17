"""A compressed first-hit scan using paired physical bit comparisons."""
from dataclasses import dataclass
from math import lcm
from typing import NamedTuple

from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import compact
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL
from research.two.five_maps.two_five_maps import latch
from research.two_reach.sparse.two_reach_sparse import ROTATE, patch


def _load(code):
    return (code, ROTATE, ROTATE, ROTATE)


def bit_gate(x, y):
    return ((53981, ROTATE) + _load(165510+(x << 18)) + _load(184645+(y << 18)))


def program(a, b, x, y):
    """Each command reads at most one operand, with fixed a and b."""
    if min(a, b, x, y) < 0:
        raise ValueError("expected nonnegative counters and reloads")
    out = []
    for i in range(b+1):
        left = (x+(a+1)*i) % (b+1)
        right = y % (b+1)
        for j in range(b.bit_length()):
            out.extend(bit_gate((left >> j) & 1, (right >> j) & 1))
        out.extend((latch(True, True), ROTATE))
    return tuple(out)


def stride(b):
    return 10*b.bit_length()+2


def event(b, i):
    return 13*stride(b)*i+130*b.bit_length()


def decode(a, b, x, y, tick):
    """Lift a compressed pulse time to the actual source visit."""
    i = tick//(13*stride(b))
    if not 0 <= i <= b or event(b, i) != tick:
        raise ValueError("not a legal marker date")
    n = x+(a+1)*i
    if n >= y:
        return n
    period = lcm(a+1, b+1)
    return n+period*((y-n-1)//period+1)


@dataclass(frozen=True)
class Installation:
    row: Row
    b: int
    origin: int = 0

    @property
    def date(self):
        return 13*(self.origin//6)+4 if self.origin else None

    def address(self, i, j, side):
        if i not in range(self.b+1) or j not in range(self.b.bit_length()) or side not in (0, 1):
            raise ValueError("expected a candidate, bit index and side")
        k = stride(self.b)*i+10*j+2+4*side
        return 13*k, self.origin-6*k-1


def install(a, b, x, y, *, stationary=False):
    word = program(a, b, x, y)
    if not stationary:
        return Installation(patch(word), b)
    # The same length-independent strip check as two_five_maps.physical.
    # The exact compact date is exposed in Installation.date.
    word += SEAL + (280326,)*41
    n = len(word)
    d = 8*((7*n+47)//48)
    while True:
        tape = compact(word, d, 1)
        if tape is not None:
            row = Row(tape+f"{PACKETS[4]:08b}"[::-1], -66*(n+d), "10")
            return Installation(row, b, 6*(n+d))
        if d >= 2048*n:
            raise AssertionError("the uniform guard failed")
        d = min(2048*n, 2*d)


class Trace(NamedTuple):
    pairs: tuple[tuple[int, int], ...]
    states: tuple[int, ...]
    hits: tuple[int, ...]


def replay(board, *, flip=None):
    """Read both physical bit arrays and both detectors on their own rows.

    Optional flip=(candidate, bit, side) with side=0 for X or 1 for Y.
    Every read samples the actual pre-edit value. The detector also sees
    the intervention tick after the toggle.
    """
    b, origin = board.b, board.origin
    period = 13*stride(b)
    end = board.date+23 if origin else period*(b+1)+260
    lo = min(-64, origin-4-6*end//13)-end
    z = int(cone(board.row, lo, max(73, origin+8)+end)[::-1], 2)
    chosen = None if flip is None else board.address(*flip)
    words = [[0, 0] for _ in range(b+1)]
    states, hits = [], []
    for t in range(end+1):
        base = origin-(6*t//13)-lo-t
        i, offset = divmod(t, period)
        if i <= b+1 and offset == 0:
            states.append(PACKETS.index((z >> base) & 255))
        if i <= b:
            j, dt = divmod(offset, 130)
            if dt in (26, 78):
                side = int(dt == 78)
                words[i][side] |= ((z >> (base-1)) & 1) << j
        if chosen is not None and t == chosen[0]:
            z ^= 1 << (chosen[1]-lo-t)
        if origin:
            if ((z >> (-64-lo-t)) & ((1 << 137)-1)) == DETECTOR:
                hits.append(t)
        elif ((z >> (base-4)) & 4095) == 2857:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    return Trace(tuple(map(tuple, words)), tuple(states), tuple(hits))


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    for name in ("a", "b", "x", "y"):
        parser.add_argument(name, type=int)
    parser.add_argument("--stationary", action="store_true")
    parser.add_argument("--flip", type=int, nargs=3, metavar=("I", "J", "SIDE"))
    args = parser.parse_args()
    values = args.a, args.b, args.x, args.y
    board = install(*values, stationary=args.stationary)
    trace = replay(board, flip=args.flip)
    print(trace)
    if trace.hits and args.flip is None and not args.stationary:
        print("First joint visit", decode(*values, trace.hits[0]))
