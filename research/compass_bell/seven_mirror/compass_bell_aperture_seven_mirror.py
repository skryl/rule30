"""Redirect one active appendant and compare to a one-cell Rule 30 flip."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell.seven_anchor.compass_bell_aperture_seven_anchor import (
    MARK, PERIOD, SIZE, frame, initial, line, rule, scan,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Report(NamedTuple):
    trigger_step: int
    old_phase: int
    new_phase: int
    change_in_bits: int
    first_physical: int | None
    source_mark_step: int | None


def redirect(tape, clock, tick, left, site, bit):
    """Keep the consumed bit and phase advance. Change just one appendant."""
    old = 27+58*(tick % 7)+15*bit
    new = 27+58*(tick % 7)+15*(1-bit)
    prefix = 8460*(clock//2)+3384*(tick+left+site+1)
    trigger = prefix+old
    if trigger % SIZE != old or not tape[trigger] or tape[prefix+new]:
        raise AssertionError("the expected one is missing")
    words = []
    j = tape.find(b"\1")
    while j >= 0:
        if j % SIZE == MARK:
            raise AssertionError("unexpected mark in data pass")
        words.append(rule(new if j == trigger else j % SIZE))
        j = tape.find(b"\1", j+1)
    result = b"".join(words), len(tape) % SIZE, len(tape)
    # A different run moves the encoded one to the opposite data address.
    test = bytearray(tape)
    test[trigger], test[prefix+new] = 0, 1
    if scan(test, 0) != result:
        raise AssertionError("the branches failed to rejoin after one scan")
    return result, trigger, old, new


def replay(bits, cut=0, site=2, ticks=3, backend="auto"):
    """Start at site -1. Check a literal binary source up to the requested tick count."""
    if any(x not in "01" for x in bits) or not (0 <= cut < ticks and site >= 2):
        raise ValueError("expected a binary patch, an included tick and a site above 1")
    left = 2
    periods = max(1, (len(bits)+12)//15, (site+14)//15)
    tail = "".join(str(line(0, i-1)) for i in range(len(bits), 2+15*periods))
    row = Row(bits+tail, -1, "10", PERIOD)
    _, reports = sample(row, [(d, 0, 2) for d in range(ticks)], backend,
                        flip=(cut, site))
    first = next((j for j, bits in enumerate(reports) if bits == "01"), None)
    if first is not None and first <= cut:
        raise ValueError("the detector already fired")
    _, (value,) = sample(row, [(cut, site, 1)], backend)
    clock, data = initial(row, left, periods)
    tape = frame(clock, 0, data)
    phase = steps = 0
    for d in range(ticks):
        for r in range(3*(clock-1)):
            if d == cut and r == 0:
                if phase:
                    raise AssertionError("unexpected phase at frame start")
                result, offset, old, new = redirect(tape, clock, d, left, site, int(value))
                trigger = steps+offset
                delta = len(rule(new))-len(rule(old))
                tape, phase, cost = result
            else:
                tape, phase, cost = scan(tape, phase)
            steps += cost
            if tape is None:
                if first != d or r+1 != 3*(clock-1):
                    raise AssertionError(("wrong detection time", first, d))
                return Report(trigger, old, new, delta, first, steps)
        clock *= 2
    if first is not None:
        raise AssertionError("missed the edited event")
    return Report(trigger, old, new, delta, first, None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="0000")
    parser.add_argument("--cut", type=int, default=0)
    parser.add_argument("--site", type=int, default=2)
    parser.add_argument("--ticks", type=int, default=3)
    args = parser.parse_args()
    print(replay(args.bits, args.cut, args.site, args.ticks))
