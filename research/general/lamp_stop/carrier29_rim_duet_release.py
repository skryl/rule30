"""Delay one bank until an older register has completed 4270*M rounds.

The same 11 rays retain the weight of the input after that many loops.
This finite replay ends with the fresh count and omits the stationary
alarm suffix. The detector theorem uses the longer periodic installation.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_bridge as b
from research.general.lamp_stop import carrier29_rim_duet_watch as watch
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import rays
from research.general.rule30.rule30 import Row, binary

IDENTITY = Banks("1", "0")


class Report(NamedTuple):
    first: int | None
    contact: int
    history: b.Report


def operand(bits, blocks):
    if blocks < 0 or 32*len(bits) > 4060*blocks:
        raise ValueError("input does not fit")
    return (binary(bits)*32).ljust(4060*blocks, "0")


def schedule(length, blocks):
    start = 6+b.q.base(1)+464*(4270*blocks)
    resume = start+8+780+22712+b.q.base(0)
    return (b.Stage(start, watch.RAY, 2*length),
            b.Stage(resume, watch.RAY+10841+31344, 1))


@lru_cache(maxsize=3)
def material(blocks):
    """Inverse transport for the idle history, without reading any input bits."""
    if blocks < 0:
        raise ValueError("negative delay")
    payload = b._sensor("", 0, False)
    payload = b._bank(IDENTITY, payload, False)
    payload = b._undo(payload, 26, b.LEAD, False)+b.PLATE
    payload = b._restore(payload, 8, "21102121", False)+b.duet._word(b.SEED)
    # The complete receiver and working register are rewound together.
    # The latter returns to its initial word every 928 ticks.
    clock = b.duet._clock(b.q.idle(1), b.q.base(1))
    phase = len(clock) % 116
    payload = b._restore(payload, 464*(4270*blocks), clock[phase:116]+clock[:phase], False)
    if not payload.endswith(b.duet._word(b.SEED)):
        raise AssertionError("incorrect register phase")
    payload = b._restore(payload, len(clock), clock, False)
    return b._undo(payload+b.q.phase(1)+b.q.driver(), 23, 6, False)


def board(bits, blocks=1):
    source = b.q.counter.board(operand(bits, blocks))
    prefix = material(blocks)
    return Row(prefix+source.data, -1-len(prefix), "0", source.right)


def observe(bits, blocks=1, *, edit=False, scan=True, backend="auto"):
    """Sample the contact and both counts. Optionally scan the first old hit."""
    row = board(bits, blocks)
    stages = schedule(len(bits), blocks)
    history = b._scan(row, stages, 1, False, 0 if edit else None, backend)
    first = None
    if scan:
        # Scan the ordinary, unedited trajectory up to the latest possible hit.
        last = stages[0].start+1+928*len(bits)
        engine, hits = rays(row, watch.MARKER, last, backend, site=-watch.RAY-10)
        if engine != history.engine or not hits:
            raise AssertionError("first hit scan failed")
        first = hits[0]
    return Report(first, stages[0].start+8, history)


def check(report, bits, *, edit=False):
    residual = 2*bits.count("1")
    b._check(report.history, residual, (IDENTITY,), 0 if edit else None)
    if report.first is not None and report.first+7 != report.contact+464*residual:
        raise AssertionError("wrong time of first old marker")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--blocks", type=int, default=1)
    parser.add_argument("--edit", action="store_true", help="invert the old high at contact")
    parser.add_argument("--no-scan", action="store_true", help="skip the moving first-hit scan")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    report = observe(args.bits, args.blocks, edit=args.edit, scan=not args.no_scan,
                     backend=args.backend)
    check(report, args.bits, edit=args.edit)
    print(report)


if __name__ == "__main__":
    main()
