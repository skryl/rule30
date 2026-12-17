"""Countdown to a timed trit program and a fixed eight-cell detector."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.packets.relay import expand, packed
from research.general.trit_latch.trit_latch import PATTERN, TRIT, left
from research.watch.far.watch_far import BLOCK, PATTERN as TAGS, load, pack

BRIDGE = expand("BBAAB") + "0"
NAMES = tuple(TRIT.commands)
STATES = tuple(map(packed, TRIT.states))
PULSE = packed(PATTERN)


@dataclass(frozen=True)
class Row:
    first: int
    cells: int
    sync: int
    stop: int
    head: int
    steps: int
    interior: int
    program: tuple[str, ...]

    def signal(self, k):
        """Return the physical site of the carried bit at tick 60*k."""
        return self.head + 60*k + 89 + 12*(self.interior - 7*k) + 3


@lru_cache(maxsize=64)
def controller(ticks, width):
    # The cone needs only the nearest cells on the left half-line.
    return packed(left(ticks, width)[:width][::-1])


def prepare(n, long, gate, a, b, ops=(), accept=(2,), extra=0, periods=2):
    if n < 0 or periods < 0 or long not in (0, 1):
        raise ValueError("expected a nonnegative distance and period count, and route 0 or 1")
    if any(s not in range(3) for s in accept) or any(op not in NAMES for op in ops):
        raise ValueError("invalid accepting state or trit instruction")
    guard = TRIT.programs()[tuple(int(i in accept) for i in range(3))]
    program = tuple(ops) + guard
    pairs = (max(0, 784 + 60*n - 110*len(program)) + 219) // 220
    program += ("swap01", "swap01")*pairs
    lead = () if long else ("swap01", "swap01")
    steps = n + (8 if long else 1)
    blocks = 7*steps + 2 + int(long)
    sync = 60*n + 564
    elapsed = sync + 216*len(program)
    head = 1 - elapsed + 326*(len(program) + len(lead))
    stop = elapsed + 21
    first = -stop - 17*periods - 6
    width = 1 - elapsed - first
    packets = "".join(TRIT.packet(c) for c in reversed(lead + program))
    word = pack(blocks, load(gate, a, b, extra))
    shift = width + len(packets)
    assert head == first + shift and head >= 221
    cells = controller(elapsed, width) | packed(packets + BRIDGE) << width | word << (shift+89)
    return Row(first, cells, sync, stop, head, steps, blocks, program)


def replay(n, long, gate, a, b, ops=(), accept=(2,), extra=0, periods=2, change=None):
    """Run the unmodified local rule on every row of the measured light cones."""
    spec = prepare(n, long, gate, a, b, ops, accept, extra, periods)
    if change is not None and not 1 <= change < spec.steps:
        raise ValueError(f"choose a change k with 1 <= k < {spec.steps}")
    release = 60*spec.steps + (84 if long else 72)
    answer = (gate >> (a+2*b)) & 1
    state = 1 if answer ^ (change is not None) else 2*int(long)
    lead = () if long else ("swap01", "swap01")
    all_ops = lead + spec.program
    sites, registers, hits = [], [], []
    row = spec.cells
    for t in range(spec.stop+17*periods+1):
        low = spec.first + t
        if t % 60 == 0 and t <= 60*spec.steps:
            k = t // 60
            x = spec.signal(k)
            if not k:
                assert (row >> (x+5-low)) & 3 == a+2*b
            else:
                tag = (row >> (x-3-low)) & 8191
                assert tag == TAGS[answer ^ (change is not None and k > change)]
                if k == change:
                    row ^= 1 << (x-low)
                sites.append((t, x, (row >> (x-low)) & 1))
            j = spec.head + t
            assert (row >> (j-low)) & ((1 << 89)-1) == packed(BRIDGE)
            if k < spec.steps:
                assert (row >> (j+89-low)) & 4095 == BLOCK
        if t >= release and (t-release) % 216 == 0 and t <= spec.stop-21:
            k = (t-release)//216
            if k:
                state = TRIT.act(all_ops[k-1], state)
            j = spec.head + release - 110*k
            observed = STATES.index((row >> (j-low)) & 65535)
            assert state == observed
            if t == spec.sync:
                assert j == 1 + 110*len(spec.program)
            registers.append((t, j, observed))
        if (row >> (-6-low)) & 255 == PULSE:
            hits.append(t)
        row ^= (row >> 1) | (row >> 2)
    assert registers[-1][1] == 1
    assert state in (0, 1)
    expected = [spec.stop+17*i for i in range(periods+1)] if state else []
    assert hits == expected
    return spec, sites, registers, hits

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("distance", type=int, nargs="?", default=2)
    p.add_argument("--route", choices=("short", "long", "both"), default="both")
    p.add_argument("--gate", type=lambda x: int(x, 0), default=6)
    p.add_argument("--inputs", choices=("00", "01", "10", "11"), default="11", metavar="AB")
    p.add_argument("--ops", choices=NAMES, nargs="*", default=[])
    p.add_argument("--accept", type=int, choices=(0, 1, 2), nargs="*", default=[2])
    p.add_argument("--change", type=int, metavar="K", help="flip only the carried cell at tick 60*K")
    args = p.parse_args()
    a, b = map(int, args.inputs)
    for long, label in enumerate(("short", "long")):
        if args.route not in ("both", label):
            continue
        row, sites, values, hits = replay(args.distance, long, args.gate, a, b,
                                         args.ops, args.accept, change=args.change)
        print(f"{label} route, {row.interior} blocks, connector at site {row.head}")
        for t, x, value in sites:
            cut = " (diagnostic flip)" if t == 60*(args.change or 0) else ""
            print(f"{t:6}  site {x:6}   bit {value}{cut}")
        for t, x, value in values:
            meet = " (synchronized)" if t == row.sync else ""
            print(f"{t:6}  site {x:6}  trit {value}{meet}")
        print("pulse at −6 through 1", hits or "never")


if __name__ == "__main__":
    main()
