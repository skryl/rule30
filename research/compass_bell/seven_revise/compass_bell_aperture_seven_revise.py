"""Follow one flipped generated control to the stationary Rule 30 detector."""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.compass_bell.seven_duet.compass_bell_aperture_seven_duet import encode, evaluate, flight, read_time
from research.general.orbits.orbits import sample


class Report(NamedTuple):
    control: int
    pair: str
    first: int | None
    last_tick: int


ORIGINAL = (784, 770, 763, 882)
REVISED = (1106, 2009, 1169, 2590)


def replay(n, a, b, gate=None, backend="auto"):
    """Check every tick of both runs and sample the control before the edit."""
    if n < 14:
        raise ValueError("expected at least fourteen transits")
    k = a+2*b
    t = read_time(n)
    j = 15*n+2
    if gate is None:
        row = flight(n, a, b)
        end = REVISED[k]+70*n
    else:
        row = encode(n, gate, a, b)
        end = t+96
    windows = [(i, 0, 2) for i in range(end+1)]
    windows.insert(t+1, (t, 15, 2))
    windows.insert(775, (774, j, 1))
    results = []
    for edit in (False, True):
        _, samples = sample(row, windows, backend, flip=(774, j) if edit else None)
        control = int(samples.pop(775))
        pair = samples.pop(t+1)
        first = next((i for i, bits in enumerate(samples) if bits == "01"), None)
        expected = "11" if edit else f"{int(a == b)}{a}"
        if control != 1-b or pair != expected:
            raise AssertionError((n, a, b, edit, control, pair))
        if gate is None:
            wanted = (REVISED if edit else ORIGINAL)[k]+70*n
        else:
            wanted = t+49 if evaluate(gate, *map(int, pair)) else None
        if first != wanted:
            raise AssertionError((n, a, b, edit, first, wanted))
        results.append(Report(control, pair, first, end))
    return tuple(results)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=14)
    parser.add_argument("--gate", type=lambda x: int(x, 0))
    args = parser.parse_args()
    for a, b in product(range(2), repeat=2):
        print(a, b, *replay(args.n, a, b, args.gate))
