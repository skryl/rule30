"""Sparse event replay of Pitch's single shared line.

Skip empty slots and use the proved tap laws. For independent raw
checks of those laws, see the full cones in tests/python/penta/test_penta_pitch.py.
This is an assisted machine.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.penta.pitch.penta_pitch import Pitch, column
from research.penta.triad.penta_triad import TRANSFER, alert, base, encode, toggle


class Pass(NamedTuple):
    slots: tuple
    launches: tuple
    admitted: tuple
    alarms: tuple
    carry: bool


def arm_events(D, launches):
    """Arrival ticks at the two site-zero contacts of the folded line."""
    for k in launches:
        top = 9+21*D*k
        yield top, top+105*D


def simulate(program, pc, x, y, passes):
    m = Pitch(program)
    word = base(encode(pc, x, y))
    N = m.R*len(word)
    slots = tuple(m.R*i+m.pos[v] for i, v in enumerate(word))
    carry = False
    for _ in range(passes):
        emitted = []
        for j in slots:
            token = m.label[j % m.R]
            gate = m.mask[token]
            if alert(program, token):
                gate = [4, 9, *gate]
            emitted.extend(m.D*j+h for h in gate if h % 5 == column(carry))
            carry ^= toggle(program, token)

        # Both contacts see precisely this line, including ordinary data.
        upper, lower = set(), set()
        for first, second in arm_events(m.D, emitted):
            upper.add(first)
            lower.add(second)
        accepted = tuple(k+N for k in emitted if (k+N) % m.R % 5 == 0)
        yield Pass(slots, tuple(emitted), accepted, tuple(sorted(upper & lower)), carry)
        slots = accepted


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    args = parser.parse_args()
    if args.x < 0:
        parser.error("--x must be nonnegative")
    print("Assisted Pitch machine, sparse replay")
    for g, r in enumerate(simulate(TRANSFER, 0, args.x, 0, 5*args.x+6)):
        print("generation", g, "highs", len(r.launches), "admitted", len(r.admitted),
              "site 0 alarm ticks", *r.alarms)
