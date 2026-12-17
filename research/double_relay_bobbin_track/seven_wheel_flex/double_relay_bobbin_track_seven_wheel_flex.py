"""Repeated literal Duo high windows and the seven-phase pair listener.

Arrival bounds cover every possible tap in East.radius. They are not
a simulation of transmission. The slot phases are exact.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay_bobbin_track.latch_duo_east.double_relay_bobbin_track_latch_duo_east import PITCH, windows
from research.double_relay_bobbin_track.seven_wheel.double_relay_bobbin_track_seven_wheel import ROUND, SLOT, advance


def role(r):
    return r if r in (4, 0) else -1


def protects(phases, mask):
    """Check one representative per maximal run on a finite list."""
    if len(phases) != len(mask):
        raise ValueError("missing delivery flags")
    previous, retained = None, True
    for r, keep in zip(phases, mask):
        if role(r) != previous:
            if not retained:
                return False
            previous, retained = role(r), False
        retained |= bool(keep)
    return retained


def starts(phases):
    return [i == 0 or role(phases[i-1]) != role(r) for i, r in enumerate(phases)]


@dataclass(frozen=True)
class Pulse:
    high: int
    command: int
    copy: int
    phase: int
    earliest: int
    latest: int


def packets(payload, word, commands, budget, *, rounds=10):
    """Project each 143-choice retry window to a bounded arrival interval."""
    if rounds < 0:
        raise ValueError("negative hop cost")
    hop = rounds*ROUND
    high, previous = 0, -1
    for command in windows(payload, word, commands, budget):
        if command.head != "1":
            continue
        for j in range(command.copies):
            lo = command.start(j)
            hi = lo+PITCH-1
            first = command.date(lo)+2097151 + hop*command.bounds(lo)[0]
            last = command.date(hi)+2097151 + hop*command.bounds(hi)[1]
            if not previous < first <= last:
                raise AssertionError("unordered return bounds")
            if first % SLOT or last % SLOT or first % 7 != command.tick % 7 or last % 7 != first % 7:
                raise AssertionError("misaligned copy")
            yield Pulse(high, command.index, j, first % 7, first, last)
            previous = last
        high += 1


def confirm(pulses):
    state = 0
    for event in pulses:
        state = advance((4, 0), event.phase, state, True)
        if state == 3:
            return event.high
    return None


def example(word, commands=1600):
    # Vary the budget by command, including large and small adjacent allocations.
    full = list(packets("001", word, commands, lambda i: 1+(i*17 % 23)))
    first = [p for p in full if not p.copy]
    mask = starts([p.phase for p in first])
    reduced = [p for p in first if mask[p.high]]
    return [(len(xs), confirm(xs)) for xs in (full, first, reduced)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--commands", type=int, default=1600)
    args = parser.parse_args()
    for w in ("0"*11, "0"*10+"1"):
        print(w, "all, one per high, one per run", example(w, args.commands))
