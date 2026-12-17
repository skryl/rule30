"""Compare independent distances with a one-cell Rule 30 tie breaker.

Schedule sparse frames symbolically. Replay the actual contact gate
with small distances. The latter uses literal input bits and clips the
row only outside the finite detector cone.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import raw_origin
from research.forward_loom.switch.forward_loom_switch import PROFILE, invert, plate
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary
from research.general.sparse_tag.sparse_tag import D, E, PROGRAM, U, deadline, write


@dataclass(frozen=True)
class Schedule:
    word: str
    payload: str
    address: int
    contact: int
    budget: int

    def arm(self, operand, polarity):
        return 2*(self.budget + operand) + polarity


def schedule(m, n, b):
    """The contact age uses the literal post-write payload."""
    if min(m, n) < 0 or b not in (0, 1):
        raise ValueError("expected two counts and one bit")
    word = write(("E" if b else "D") + "U"*(m+1) + "D" + "U"*n + "E")
    payload = str(int(b))+"000"+U*(m+1)+D+U*n+E+("" if b else D)
    address = 3*(len(word)+3)
    period = raw_origin(PROGRAM).period
    contact = period * (launch(address, payload) - launch(0, word))
    budget = period << (3*len(word)+24*(deadline(len(word))+3))
    return Schedule(word, payload, address, contact, budget)


def reading(j, k, bit, suffix="", *, extra=120):
    """Clipped contact row. West depends on k, east on j and bit."""
    if min(j, k, extra) < 0 or bit not in (0, 1):
        raise ValueError("expected nonnegative distances and one bit")
    due = 15+286*k
    horizon = 15+286*min(j, k)+53+extra
    width = max(10, 23+horizon-due)
    start = 21-due-width
    west = invert(plate(124-width, width-10)+bits(545, 10), due)
    gap = plate(124-40*due, due+143*j+6)
    top = bits(202, 9)+str(int(bit))+binary(suffix)
    return Row(west+gap+top, start, plate(103-39*due+start-143, 143)[::-1]), horizon


def replay(j, k, bit, suffix="", backend="auto", *, extra=120):
    row, horizon = reading(j, k, bit, suffix, extra=extra)
    due = 15+286*k
    alerts = [(s, -2, 4) for s in range(horizon+1)]
    tags = [(15, 21+143*j, 10)]
    if j >= k:
        tags.append((due, 11, 18))
    windows = sorted(alerts+tags)
    mode, cells = sample(row, windows, backend)
    v = dict(zip(windows, cells, strict=True))
    if int(v[tags[0]][::-1], 2) not in PROFILE[1-bit]:
        raise AssertionError(("packet", j, k, bit, v[tags[0]]))
    tie = (1-bit) ^ (j % 2)
    if j >= k:
        entry = 173 if j > k else (97 if tie else 49)
        if v[tags[1]] != bits(545 + 1024*entry, 18):
            raise AssertionError(("contact", j, k, bit, v[tags[1]]))
    first = next((s for s, i, w in alerts if v[s, i, w] == "0011"), None)
    expected = (15+286*min(j, k)+42 if j != k else due+53 if tie else None)
    if first != expected:
        raise AssertionError(("first", j, k, bit, first, expected))
    return mode, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("east", type=int)
    parser.add_argument("west", type=int)
    parser.add_argument("--suffix", default="")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for bit in range(2):
        print(bit, replay(args.east, args.west, bit, args.suffix, args.backend))
