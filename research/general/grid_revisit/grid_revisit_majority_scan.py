"""A generated carry writes a pair per tick across a dyadic memory.

The simulator receives a finite row. Inspecting these particular writes
uses the known arrival time, so the trace is an external readout.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal_digit as digit
from research.general.grid_revisit.grid_revisit_majority_higher import Panel, payload
from research.general.grid_revisit.grid_revisit_majority_lever import HEADER, PILOT, index
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.lookup import weighted
from research.general.orbits.orbits import sample


@lru_cache(maxsize=12)
def install(weights, last):
    """Prepare the western receiver once, independently of every raw input."""
    if not isinstance(last, int) or last < 0:
        raise ValueError("expected a nonnegative final offset")
    raw = HEADER + unscan(PILOT, "0"*(last+1))
    section = Panel(int(raw[::-1], 2), len(raw), ())
    return weighted.launch((1,) + tuple(4*w for w in weights), payload(section, 0))


@dataclass(frozen=True)
class Trace:
    backend: str
    tick: int
    site: int
    marker: int
    writes: str
    oscillator: tuple[str, ...]

    def broken(self):
        """First failed local transition, indexed by its preceding pair."""
        for t in range(1, len(self.oscillator)-1):
            expected = "01" if self.oscillator[t] == "00" else "00"
            if self.oscillator[t+1] != expected:
                return t
        return None

    def first(self):
        j = self.writes.find(str(1-self.marker))
        return j if j >= 0 else None

    def code(self, width):
        """Read the selected writes, least significant digit first."""
        return "".join(self.writes[index(k)] for k in range(width))


def replay(weights, value, bit, *, last=None, flip=None, backend="auto"):
    """A flip at 0 changes the marker. Later flips change generated odd cells.

    The flip takes effect after that tick's sample. With no flip, the
    entire trace comes from the original row.
    """
    if bit not in (0, 1):
        raise ValueError("expected a marker bit")
    weights = tuple(weights)
    if last is None:
        last = 96*sum(weights)
    launch = install(weights, last)
    x = launch.row((value << 1) | bit)
    count = sum(w*((value >> r) & 1) for r, w in enumerate(weights))
    n = launch.cut + digit.WIDTH[0]
    t = launch.ticks + digit.DELAY[0] + 48*count + 104
    site = t-n-12
    probes = [(t, site, 1)]
    for j in range(0, last+1, 2):
        u = j//2+1
        width = min(2, last+1-j)
        probes.append((t+u, site-u+2-width, width))
    if flip is not None and flip not in range((last+1)//2+1):
        raise ValueError("expected the marker or an observed odd write")
    cutoff = len(probes)
    probes.extend((t+u, site+2-u, 2) for u in range(cutoff+1))
    change = None if flip is None else (t+flip, site-flip)
    ordered = sorted(probes)
    used, captures = sample(x, ordered, backend, flip=change)
    observed = dict(zip(ordered, captures))
    cells = [observed[p] for p in probes]
    return Trace(used, t, site, int(cells[0]),
                 "".join(pair[::-1] for pair in cells[1:cutoff]), tuple(cells[cutoff:]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--weights", nargs="+", type=int, default=(1, 2, 4))
    parser.add_argument("--bit", type=int, choices=(0, 1), default=0)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    weights = tuple(args.weights)
    k = sum(weights).bit_length()
    last = max(index(k), 15)
    print("literal pins", install(weights, last).pins)
    print("input  arrival  marker  writes            code  first  break")
    for value in range(1 << len(weights)):
        result = replay(weights, value, args.bit, last=last, flip=args.flip, backend=args.backend)
        print(f"{value:5}  {result.tick:7}  {result.marker:6}  {result.writes}  "
              f"{result.code(k):4}  {str(result.first()):5}  {result.broken()}")
    print("backend", result.backend)


if __name__ == "__main__":
    main()
