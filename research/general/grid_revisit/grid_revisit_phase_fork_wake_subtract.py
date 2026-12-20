"""A live three-input command decrements two stored bits on their own rays."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit.grid_revisit_phase_fork_wake_table import receiver, ternary
from research.general.lamp_stop.octave_half import cycle
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SEED = 0x7C077BFE31 << 3
WIDTH = 44
EPOCH = 54885
RAY = -57972


def layers():
    return cycle(SEED, WIDTH, receiver()[1], 1088)[0]


def install(k, a, b, c):
    """Only the three separate records and the query are input-dependent."""
    row = ternary(a, b, c, 0, k=k)
    strip = f"{layers()[-EPOCH % 1088]:044b}"[::-1]
    return Row(strip+row.data[32:], RAY, right=row.right)


@dataclass(frozen=True)
class Contact:
    tick: int
    site: int
    wake: int
    early_units: int
    window: str
    next_units: int
    next_twos: int
    complemented: int

    @property
    def before(self):
        return 2*int(self.window[0])+int(self.window[2])

    @property
    def after(self):
        return 2*self.next_twos+self.next_units


def replay(k, a, b, c, *, flip=None, backend="auto"):
    """Observe raw cells on one ordinary Rule 30 orbit, or flip a contact cell."""
    row = install(k, a, b, c)
    h = (1-a)+2*(1-(a ^ b))
    t = 55158+36720*k+68*h
    i = RAY+t
    windows = [(t-273, t-273-57623, 1), (t-44, i-44+2, 1),
               (t, i, 6), (t+1, i+3, 1), (t+2, i+2, 3)]
    if flip not in (None, 0, 2, 3):
        raise ValueError("flip must target twos, units or command")
    change = None if flip is None else (t, i+flip)
    engine, (wake, early, raw, low, out) = sample(row, windows, backend, flip=change)
    return engine, Contact(t, i, int(wake), int(early), raw, int(low), int(out[0]), int(out[2]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, help="place the first request at index 4*k")
    parser.add_argument("abc", help="three separate bits")
    parser.add_argument("--flip", type=int, choices=(0, 2, 3))
    args = parser.parse_args()
    engine, result = replay(args.k, *map(int, args.abc), flip=args.flip)
    print(engine, result)
    print(result.before, "->", result.after)
