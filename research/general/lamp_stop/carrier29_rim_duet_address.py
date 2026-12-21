"""Write a computed Duet output into one selected binary clock tap.

The address order is the length of the lower word. These finite replays
use the first five tap positions in results/clocks.json. The counter
prefix is sampled from the single-cell clock independently of the input.
The prepared zero margin suffices for the two full cycles measured here.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_bridge as bridge
from research.general.lamp_stop import carrier29_rim_duet_mediator as relay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

TAPS = (3, 8, 29, 400, 87867)


class Report(NamedTuple):
    engine: str
    marker: str
    high: int
    address: int
    time: int
    width: int
    samples: tuple[str, ...]


@lru_cache(maxsize=8)
def clock(lower, backend="auto"):
    """The lower tap bits specify the phase of the guard prefix."""
    i = len(binary(lower))
    if i >= len(TAPS):
        raise ValueError("order beyond the recorded tap positions")
    width = TAPS[i]
    ready = (width-1)*(1 << i)
    windows = [(ready+t, -ready-t, width) for t in range(1 << i)]
    _, rows = sample(Row("1"), windows, backend)
    matches = [s for s in rows if "".join(s[j] for j in TAPS[:i]) == lower]
    if len(matches) != 1:
        raise AssertionError("incorrect phase count")
    return matches[0]


@lru_cache(maxsize=8)
def material(n, lower, program, backend):
    prefix = clock(lower, backend)
    period = 1 << (len(lower)+1)
    payload = relay.line(relay.header(program), "0"*(4*period)+prefix)
    payload = bridge._sensor(payload, 1, False)
    return bridge._undo(payload, 23+5*16*n, 6+488*16*n, False)


def board(bits, lower, program=None, *, backend="auto"):
    source = bridge.q.counter.board(binary(bits)*16)
    prefix = material(len(bits), lower, program, backend)
    return Row(prefix+source.data, source.start-len(prefix), "0", source.right)


def observe(bits, lower, program=None, *, stamp=False, force=False, backend="auto"):
    row = board(bits, lower, program, backend=backend)
    s = relay.stages(len(bits), program)[0]
    i = len(lower)
    width = TAPS[i]
    period = 1 << (i+1)
    delay = len(relay.header(program))
    time = s.start+8+delay
    origin = s.start+8-s.ray-10-delay-width
    windows = [s.window(1, -10, 11), s.window(8, -10, 1), (time, origin, width)]
    windows.extend((time+t, origin-t+j, 1) for t in range(2*period+1) for j in TAPS[:i+1])
    flips = []
    if stamp:
        flips.append(s.window(1, 0, 1)[:2])
    if force:
        flips.append(s.window(8, -10, 1)[:2])
    engine, values = sample(row, windows, backend, flips=flips)
    if values[2] != clock(lower, backend):
        raise AssertionError("incorrect lower counter prefix")
    samples = tuple("".join(values[j:j+i+1]) for j in range(3, len(values), i+1))
    return Report(engine, values[0], int(values[1]), i, time, width, samples)


def check(report, bits, lower, program=None, *, stamp=False, force=False):
    live = int("1" in bits)
    if report.marker != f"{1209-live:011b}" or report.high != live ^ stamp:
        raise AssertionError("incorrect old marker or high")
    value = live ^ stamp ^ force
    for op in program or "":
        value = relay.action(op, value)
    # A direct high edit happens after the initial observation.
    initial = value ^ (program is None and force)
    samples = report.samples
    period = 1 << (len(lower)+1)
    if samples[0] != lower+str(initial) or samples[period] != lower+str(value):
        raise AssertionError("incorrect write")
    if len(set(samples[1:period+1])) != period or samples[1:period+1] != samples[period+1:]:
        raise AssertionError("missing or repeated address")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("lower")
    parser.add_argument("--program", help="optional instructions I N 0 1")
    parser.add_argument("--stamp", action="store_true", help="invert marker bit")
    parser.add_argument("--force", action="store_true", help="invert high bit")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    opts = dict(stamp=args.stamp, force=args.force)
    report = observe(args.bits, args.lower, args.program, backend=args.backend, **opts)
    check(report, args.bits, args.lower, args.program, **opts)
    print(report)


if __name__ == "__main__":
    main()
