"""Three independent timers feeding a stationary, all-tick Strike detector.

Dates and moving reads are evaluated symbolically with Aria's proved ray
recurrence. With --raw, each actual Strike contact is replayed in Rule 30.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_queue.overview.compass_queue import body
from research.forward_loom.b75_strike.forward_loom_b75_strike import MARK, UNIT, replay
from research.general.rule30.rule30 import binary
from research.track.clock.track_clock import accepted, schedule
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode

RATIO = 1 << 32
S = 7 * (1 << 40) * UNIT


def edges(k, z):
    """Independent reset, rank, age timers. Strike raises its pin 19 ticks later."""
    launch = S*z
    return (launch+10*UNIT,
            launch+(7*RATIO*(1 << (6*k))+6)*UNIT,
            launch+(7*z+4)*UNIT)


class Command(NamedTuple):
    head: int
    opening: int
    edges: tuple


def commands(rules, tape, count):
    """Exact recurrence, without an explicit queue after boot."""
    if not rules or not binary(tape) or count < 0:
        raise ValueError("expected rules, a nonempty tape and a nonnegative count")
    age, extent = body(tape)+1, 3*len(tape)
    for k in range(count):
        if extent <= 3*k:
            raise ValueError("empty queue, expected an ongoing run")
        factor = 1 << (3*k)
        z = factor*age
        period = S*factor*factor
        turns, remain = divmod(S*z-3*period, 2*period)
        assert turns > 0 and not remain
        head = int(turns % 2 == 0)
        yield Command(head, S*z, edges(k, z))
        appended = rules[k % len(rules)] if head else ""
        age += (1 if head else 3)*factor + (body(appended) << extent)
        extent += 3*len(appended)


def contacts(raw=False, backend="auto"):
    """Each reachable entry slot, tested with and without the pin event."""
    active = {}
    for slot in range(7):
        for edit in (0, 1):
            yes = bool(edit and accepted(UNIT*slot))
            if raw:
                _, hits = replay(str(edit), start=slot, short=True, scan=True, backend=backend)
                assert hits == ((MARK,) if yes else ())
                yes = bool(hits)
            if edit:
                active[slot] = yes
    return active


def reports(stream, active):
    """Instrument the detector. Chronological sorting is only for replay."""
    previous = 0
    for k, command in enumerate(stream):
        for date in sorted(command.edges):
            gap = date-previous
            assert gap > 0 and gap % UNIT == 0
            if active[(gap//UNIT) % 7]:
                yield k, date+MARK
            previous = date


def check(payload, word, count, active):
    """Independent verification against the ordinary eight-rule command stream."""
    program = latch(payload)
    stream = list(commands(program.rules, encode(word), count))
    reference = schedule(program, word, count)
    for k, command in enumerate(stream):
        assert next(reference).head == str(command.head)
        assert command.opening+3*UNIT < min(command.edges)
        if k:
            assert max(stream[k-1].edges)+19 < command.opening
    return stream, list(reports(stream, active))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--raw", action="store_true", help="run all 14 Strike contacts")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--count", type=int, default=360)
    args = parser.parse_args()
    channels = contacts(args.raw, args.backend)
    print("Strike contacts", "raw" if args.raw else "symbolic", channels)
    for word in ("00000", "00100"):
        run, alarms = check("010", word, args.count, channels)
        print(word, len(run), "symbolic commands,", len(alarms), "alarm word occurrences")
        print("First trigger intervals", [k for k, _ in alarms[:12]])
