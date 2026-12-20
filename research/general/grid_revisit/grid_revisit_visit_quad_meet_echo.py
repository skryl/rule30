"""Count down to the first low gate on fixed 632- and 20-cell exteriors."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair import field
from research.general.grid_revisit import grid_revisit_visit_quad_meet as meet
from research.general.grid_revisit import grid_revisit_visit_quad_toggle as toggle
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_meet_loop import TERMINATOR
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


ROUTE = "1000111000111101"
STOCK = field(ROUTE + TERMINATOR)


def install(h, backend="auto"):
    """Load 2*h units. The two exterior words and their phases are common."""
    if h < 0:
        raise ValueError("expected a nonnegative initial count")
    source = toggle.install()
    t = 96*(45-h % 45)
    width = 6080*(h//45+1)+36
    data = sample(source, [(t, t-width+1, width)], backend)[1][0]
    return Row(data, -35, STOCK, source.right)


class Read(NamedTuple):
    tick: int
    site: int
    before: int
    after: int
    marker: int
    high: int
    suffix: str


def replay(h, backend="auto"):
    """Inspect the entire input and output train at every stage through underflow.

    The final stage uses the altered suffix. Later samples are unconstrained.
    """
    row = install(h, backend)
    windows = []
    for j in range(2*h+1):
        t, r = 456*j, 36+632*j
        s, y = t+216, r+278
        windows.extend((u, u-r+1, 2) for u in range(t, t+48*(2*h-j)+26))
        windows.append((s, s-y-31, 32))
        windows.extend((u, u-y+1, 2) for u in range(s, s+48*max(2*h-j-1, 0)+12))
        windows.append((s+4, s+6-y, 1))

    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    engine, observed = sample(row, [windows[i] for i in order], backend)
    values = [""]*len(order)
    for i, value in zip(order, observed):
        values[i] = value
    it = iter(values)
    stages = []
    for j in range(2*h+1):
        n = 2*h-j
        history = meet._trits(next(it) for _ in range(48*n+26))
        if history != Q*(4*n)+meet.FENCE:
            raise RuntimeError(f"inconsistent input train at stage {j}")
        suffix = next(it)[::-1]
        pulses, marker = toggle._read([next(it) for _ in range(48*max(n-1, 0)+12)])
        high = int(next(it))
        if pulses % 4:
            raise RuntimeError(f"incomplete pulse group at stage {j}")
        stages.append(Read(456*j+220, -92-176*j, n, pulses//4, marker, high, suffix))
    return engine, stages


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, help="start at twice this value")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, reads = replay(args.h, args.backend)
    print("runner", engine)
    print("  tick    site   before   after   marker   high   western 32 rays")
    for r in reads:
        print(f"{r.tick:6d} {r.site:7d} {r.before:8d} {r.after:7d}"
              f" {r.marker:8d} {r.high:6d}   {r.suffix}")


if __name__ == "__main__":
    main()
