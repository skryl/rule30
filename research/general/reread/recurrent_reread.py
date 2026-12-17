"""Direct Rule 30 verification of the three low-cell receiver layouts.

The finite cone starts at the initial physical row. A short schedule
reaches each layout without waiting for simultaneous archival return.
"""
import argparse
from dataclasses import dataclass

from research.general.recurrent.recurrent import _evolve
from research.general.dual_tape.recurrent_dual import seed


@dataclass(frozen=True)
class Contact:
    tick: int
    site: int
    bit: int


@dataclass(frozen=True)
class Trace:
    stored: Contact
    inputs: tuple[int, int, int]
    first: Contact
    second: Contact


LAYOUTS = (
    (59, -9, -2076),
    (1139, -1591, -3652),
    (327, -404, -2466),
)


def reread(program, a, b, fresh=None, storage=False, gate=False):
    """Observe either the last programmed pair or a chosen fresh pair.

    storage and gate independently invert one physical cell. The
    reported values are after any intervention.
    """
    if fresh is None:
        if not program:
            raise ValueError("supply a program or a fresh pair")
        launch = 32 + 96*(len(program)-1)
        layout = 0
    elif fresh >= 0:
        launch = 32 + 96*len(program) + 132*fresh
        layout = 1 + (fresh % 2)
    else:
        raise ValueError("fresh pair index must be nonnegative")
    row = seed(program, a, b)
    delay, low, point = LAYOUTS[layout]
    t = 13*launch + delay
    u = t + 1411
    v = u + 416
    low -= 19*launch
    point -= 19*launch
    lo = point - 608
    hi = max(low + 2*t, point + 2*u, lo + 2*v)
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    z = _evolve(z, t)
    if storage:
        z ^= 1 << (low-lo)
    stored = Contact(t, low+t, z >> (low-lo) & 1)
    z = _evolve(z, 1410)
    inputs = tuple(z >> (608+j) & 1 for j in range(3))
    z = _evolve(z, 1)
    if gate:
        z ^= 1 << 608
    first = Contact(u, point+u, z >> 608 & 1)
    z = _evolve(z, 416)
    return Trace(stored, inputs, first, Contact(v, lo+v, z & 1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="*", help="command triples ABC")
    parser.add_argument("--fresh", type=int, help="zero-based fresh pair")
    parser.add_argument("--storage", action="store_true", help="flip the low result")
    parser.add_argument("--gate", action="store_true", help="flip the receiver")
    args = parser.parse_args()
    trace = reread(args.program, 1, 1, args.fresh, args.storage, args.gate)
    print("Low result", trace.stored)
    print("Receiver inputs", trace.inputs)
    print("First receiver", trace.first)
    print("Second receiver", trace.second)
