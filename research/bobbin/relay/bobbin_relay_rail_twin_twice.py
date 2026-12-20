"""Two raw tests on one ordinary Rule 30 orbit.

At tick 2 one cell enables or clears a channel. At tick 557 an adjacent
pair selects the payload if enabled. All observations in this module
are direct forward samples. Inverse scans prepare only the initial row.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_opposed import DRAIN, KEEP, _retime
from research.bobbin.relay.bobbin_relay_rail_twin_stage import H, HEAD, PULSE, _prepare, program
from research.bobbin.relay.bobbin_relay_shadow import move
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

ADAPTER = int(
    "30b0d7684d6d2c03bc4f56d9e5eedf70efe15171d0890498cefc7fae1f2f76fb877f0b0d7684"
    "d6d2c03bc4f5767926c22e3c18517911a6fe96586407adc4160149874224126204d4ca267ca4f"
    "503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1df", 16)


@lru_cache(maxsize=1)
def _stock():
    word = KEEP | (ADAPTER << 174)
    word |= sum(DRAIN << (1072+268*r) for r in range(15))
    return _prepare(PULSE[:2], word, 5092), f"{_prepare(PULSE[:2], DRAIN, 268):0268b}"[::-1]


def layout(a: int, b: int, k: int, m: int, trim: int) -> Row:
    """First reference code, fixed adapter, fixed rephasing and periodic stock."""
    if a not in (0, 1) or b not in (0, 1) or min(k, m, trim) < 0:
        raise ValueError("expected two bits and nonnegative lengths")
    if trim > (22+b)*k+10+30*m:
        raise ValueError("trim exceeds the rear count")
    stock, n = program(k, m)
    head = move(HEAD ^ (a << 28) ^ (b << 11), 13) % (1 << H)
    east = _retime(head | (stock << H), H+n, 15*trim+2)
    adapter, period = _stock()
    width = H+n+5092
    raw = _retime(east | (adapter << (H+n)), width, 555)
    return Row(f"{raw:0{width}b}", 1, period)


def compact(k: int, b=1, a=0) -> Row:
    """Small demonstrations, with I = 154k + 67 and J = bk."""
    return layout(a, b, k, 0, 22*k+10)


def square(n: int, i: int, j: int) -> Row:
    """The independent family, using the phase 1920n + 10 − 81j.

    Its encoded lengths are large. Use compact for fast demonstrations.
    """
    if min(n, i, j) < 0 or max(i, j) > n:
        raise ValueError("expected 0 <= i,j <= n")
    return layout(0, 1, 30*i+50*j, 23*(n-i)+41*(n-j), 1920*n+10-81*j)


def probe(q: int, r=0):
    if min(q, r) < 0:
        raise ValueError("negative index")
    return 182+15*q+180*r, -85+15*q-88*r, 1


@dataclass(frozen=True)
class Reading:
    early: str
    late: str
    pulses: str

    @property
    def first_low(self):
        return self.pulses.find("0")


def read(row: Row, length: int, *, enable=None, clear=None, repeat=0, backend="auto"):
    """Sample controls and output. Optional settings are intervention trials.

    The reported controls always describe the ordinary run. Assignments
    change only site 2 at tick 2 and sites 5648 and 5649 at tick 557.
    """
    if length < 1 or repeat < 0 or enable not in (0, 1, None) or clear not in (0, 1, None):
        raise ValueError("expected positive length, nonnegative repeat and optional bits")
    controls = [(0, 1, 1), (1, 2, 1), (2, 2, 1),
                (555, 5648, 1), (556, 5649, 1), (557, 5648, 2)]
    _, values = sample(row, controls, backend)
    changes = []
    if enable is not None and enable != int(values[2]):
        changes.append((2, 2))
    for p, bit in enumerate(values[5], start=5648):
        if clear is not None and clear != int(bit):
            changes.append((557, p))
    windows = [probe(q, repeat) for q in range(length)]
    engine, pulses = sample(row, windows, backend, flips=changes)
    return engine, Reading("".join(values[:3]), "".join(values[3:]), "".join(pulses))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("-k", type=int, default=2)
    args = parser.parse_args()
    print("I    J   early   late   ordinary   forced 00  01  10  11   runner")
    for k in range(args.k+1):
        row = compact(k)
        i = 154*k+67
        engine, output = read(row, i+266)
        trials = [read(row, i+266, enable=b, clear=c)[1].first_low
                  for b in (0, 1) for c in (0, 1)]
        print(f"{i:<4} {k}    {output.early}   {output.late}    {output.first_low:>4}"
              f"       {trials!s:<18}   {engine}")


if __name__ == "__main__":
    main()
