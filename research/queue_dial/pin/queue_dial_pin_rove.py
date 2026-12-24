"""Follow a continuous sensor pair with two external time scales.

The observer sees the fixed appendant table and only cells at the pair.
The first one at site zero starts the clock. No reference tap trajectory,
input length, or copy of the word is provided.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.queue_dial.beacon.queue_dial_beacon import Field, seed


@dataclass(frozen=True)
class Visit:
    start: int
    site: int
    turn: int
    side: int
    echo: int
    spot: int
    bit: int
    head: str | None


def observe(field, program, visits):
    if visits < 1:
        raise ValueError("expected a positive visit bound")
    while not field.read(0):
        field.advance()
    crossing = field.tick
    front = 1
    rear = max(1, 2*crossing)
    tip = 0
    log = []

    def travel(ticks, velocity):
        nonlocal tip
        for _ in range(ticks):
            field.advance()
            tip += velocity

    travel(1, 0)
    travel(7, 1)
    for n in range(visits):
        start, site = field.tick, tip
        # Stop at the first one. Inspect the right side before the left.
        for sweep in range(8*front):
            if field.read(tip):
                side = 0
                break
            if field.read(tip-1):
                side = 1
                break
            travel(1, -1)
        else:
            raise AssertionError("no turn within eight laps")
        turn = field.tick
        travel(8*front-sweep, 1)
        echo, spot = field.tick, tip-side
        bit = field.read(spot)
        head = None
        if bit:
            travel(4*front, 1)
            head = str(field.read(tip-side))
        log.append(Visit(start, site, turn, side, echo, spot, bit, head))
        if not bit or n+1 == visits:
            break
        travel((40-2*int(head))*front, 1)
        front *= 8
        if head == "1":
            for b in program.rules[n % len(program.rules)]:
                travel((4+2*int(b))*rear, 1)
                rear *= 8
    return crossing, log


def replay(program, word, visits, backend="auto"):
    """Replay every local reading natively, then compare with the source."""
    row = seed(word)
    field = Field(row)
    crossing, log = observe(field, program, visits)
    windows = [(t, x, 1) for t, x, _ in field.readings]
    mode, raw = sample(row, windows, backend)
    if raw != [str(b) for _, _, b in field.readings]:
        raise AssertionError("sensor transcript disagrees with the forward orbit")
    states = program.states(word, visits-1)
    for n, (visit, (_, v)) in enumerate(zip(log, states, strict=True)):
        if visit.head != (v[:1] or None) or visit.bit != int(bool(v)):
            raise AssertionError((visit, v))
        if body(word)+visit.start-crossing != 8**n*(body(v)+8):
            raise AssertionError("scan charge disagrees with the simulated queue")
    return mode, crossing, log


if __name__ == "__main__":
    print(replay(Program(("01", "", "")), "1", 5))
