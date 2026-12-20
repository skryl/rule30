"""Read an unbounded Hamming count and the first change in a moving pair."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_route as route
from research.general.grid_revisit import grid_revisit_phase_fork_wake_table as table
from research.general.grid_revisit import grid_revisit_phase_fork_xor as xor
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def program(a, b, c):
    if c not in (0, 1) or len(a) != len(b):
        raise ValueError("two equal-length words and a control bit required")
    ops = []
    for x, y in zip(binary(a), binary(b)):
        ops.append(f"{x}{y}0000000{1-int(y)}{1-int(x)}")
    return "".join(ops)+str(1-int(c))


def nominal(n):
    return 11826+4097*(11*n+1)+34*n


@cache
def preimage(t, width):
    """Only the nominal time and requested trace precision enter here."""
    q = table.receiver()[1]
    phase = -(t+2438)
    boundary = route._clock([q[(phase+i) % 68] for i in range(68)], t+2438+229)
    target = route._rewind(route._guide(route.SINGLE), "0"*width)
    return route._rewind(boundary, target)


def mount(core, phase, t, width):
    """The western boundary is exact from core.start-3533-width east."""
    row = table.connect(core, phase, t+2438, 0)
    return Row(preimage(t, width)+row.data[32:], row.start+32-width, right=row.right)


def install(a, b, c, r, width):
    if min(r, width) < 0:
        raise ValueError("nonnegative address and precision required")
    jobs = program(a, b, c)
    request = "0"*(4*r)+"1"
    core = xor.install(request, request, jobs)
    return mount(core, 24+85*len(jobs), nominal(len(a)), width)


@dataclass(frozen=True)
class Comparison:
    engine: str
    comparisons: tuple[int, ...]
    count: int
    launch: int
    site: int
    live: tuple[str, ...]

    @property
    def change(self):
        return next((i for i, q in enumerate(self.live) if q != self.live[0]), None)


def replay(a, b, c, r=0, *, ticks=12, backend="auto"):
    """Use arithmetic to select probe sites, without feeding it to the orbit."""
    if ticks < 0:
        raise ValueError("negative trace length")
    row = install(a, b, c, r, 2*(ticks+1))
    ops = program(a, b, c)
    d, t = 1, 12326+36720*r
    probes = []
    for i, bit in enumerate(ops):
        if i % 11 == 2:
            probes.append((t, t-675-5511*i, 1))
        t += 4097+34*(1-d)
        d ^= int(bit)
    count = 135*r+sum(x != y for x, y in zip(a, b))
    launch = nominal(len(a))+2681+272*count
    if d != c or t-500+2681 != launch:
        raise AssertionError("inconsistent timing")
    site = -5511*len(ops)-3533+launch
    probes.extend((launch+i, site-i, 2) for i in range(ticks+1))
    engine, words = sample(row, probes, backend)
    return Comparison(engine, tuple(map(int, words[:len(a)])), count, launch, site,
                      tuple(words[len(a):]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a")
    parser.add_argument("b")
    parser.add_argument("c", type=int, choices=(0, 1))
    parser.add_argument("--r", type=int, default=0)
    parser.add_argument("--ticks", type=int, default=12)
    args = parser.parse_args()
    trace = replay(args.a, args.b, args.c, args.r, ticks=args.ticks)
    print(trace)
    print("first change", trace.change)
