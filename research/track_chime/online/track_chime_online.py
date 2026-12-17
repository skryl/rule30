"""Single-pass external observer of the raw westbound flight lengths.

The input stream is consumed once. The rule table is the only setup.
Positions and pulse motion are external, not extra Rule 30 cells.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

from research.general.rule30.rule30 import binary
from research.track_chime.flights.track_chime_flights import JOBS, compile_runner, fly, install, pack


@dataclass(frozen=True)
class Visit:
    launch: int
    third: int
    head: str
    depth: int
    selected: int | None
    reply: int | None


def observe(rules, stream, commands=6):
    if not rules or commands < 1:
        raise ValueError("need a nonempty rule table and a positive command limit")
    rates = tuple(pack(binary(a)) for a in rules)
    history = []  # Display only. The controller never reads a previous visit.
    phase = 0
    mark = None
    first = None
    pending = None
    wait = None
    target = None
    selected = None
    speed = cycle = slow = 0

    def begin(t, s):
        nonlocal first, remaining, half, fast, odd, launch, speed, cycle, slow
        first = s
        launch = t
        half = 0
        odd = False
        fast = None
        remaining = 1 if mark is None else 4
        # A possible high starts its slow cursor speculatively.
        if pending is None:
            speed = rates[phase]
            cycle = slow = 0

    launch = remaining = half = odd = fast = None
    for t, s in enumerate(stream):
        if speed:
            cycle += 1
            if cycle == speed:
                cycle = 0
                slow += 1

        if target is not None:
            if slow == target:
                if s != pending[3]:
                    raise ArithmeticError("selected flight changed the head")
                selected = t
                wait = pending[3], pending[4], True
                target = None
            continue

        if wait is not None:
            old, new_mark, real = wait
            if s < old:
                continue
            if s == old:
                raise ArithmeticError("first fresh packet did not pass")
            wait = None
            mark = new_mark
            if real:
                history.append(Visit(*pending[:4], selected, t))
                if len(history) == commands:
                    return history, "command limit"
                phase = (phase+1) % len(rates)
                pending = selected = None
            begin(t, s)
            continue

        if first is None:
            begin(t, s)
            continue

        odd = not odd
        half += odd
        if fast is not None:
            fast += 1
        if mark is not None and s < mark:
            continue
        remaining -= 1
        if remaining:
            continue
        if fast is None:
            fast = 0
            remaining = 1 if mark is None else 4
            continue
        if fast != half:
            raise ArithmeticError("triple pulses did not meet")

        if s == first:
            if pending is None:
                history.append(Visit(launch, t, "E", s, None, None))
                return history, "empty"
            # End of the no-append walk. The old cursor has yet to arrive.
            if not slow < half:
                raise ArithmeticError("cursor arrived before the collision")
            target = half
            continue

        new_mark = min(first, s)
        if s > first:  # A low. Its reply is this same third sample.
            if pending is None:
                history.append(Visit(launch, t, "0", first, launch, t))
                if len(history) == commands:
                    return history, "command limit"
                phase = (phase+1) % len(rates)
            mark = new_mark
            begin(t, s)
        else:  # A high. The next bare reply is still ahead.
            real = pending is None and not speed
            if pending is None:
                pending = launch, t, "1", first, new_mark
                if real:
                    selected = launch
            wait = first, new_mark, real
    return history, "launch limit"


def replay(exe, launches=1 << 18, commands=6, backend="auto"):
    mode, streams = fly(exe, [install(w) for _, w in JOBS], launches, backend)
    result = []
    for (rules, tape), stream in zip(JOBS, streams):
        records, status = observe(rules, iter(stream), commands)
        for i, rec in enumerate(records):
            if rec.head != (tape[:1] or "E"):
                raise ArithmeticError("wrong live command")
            tape = tape[1:]+(rules[i % len(rules)] if tape[:1] == "1" else "")
        result.append((records, status))
    return mode, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--launches", type=int, default=1 << 18)
    parser.add_argument("--commands", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"flights"
        compile_runner(exe)
        mode, rows = replay(exe, args.launches, args.commands, args.backend)
        print(mode)
        for job, (events, reason) in zip(JOBS, rows):
            print(job, reason)
            for event in events:
                print(" ", event)
