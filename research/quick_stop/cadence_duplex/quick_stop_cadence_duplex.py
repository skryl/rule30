"""Five moving sites, a stationary site-3 clock and a reversible choice.

A copy can flip the singleton generated on 10 or 01. The first switch
works both ways. Later switches still drain the moving tape without
reaching the alarm. All comparisons are made on separate copies.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY
from research.quick_stop.free.quick_stop_free import install

SUPPORT = 0x505214243B7A5A8E
INPUT = (58, 54)
OFFSET = (5, 1, 0, 2, 6)
RULES = ("0", "1", "01")
DUE = {"00": 428, "01": None, "10": 340, "11": 384}


def seed(word):
    if word not in DUE:
        raise ValueError("expected two input bits")
    return SUPPORT | sum(int(b) << (x-1) for b, x in zip(word, INPUT))


@dataclass(frozen=True)
class Event:
    tick: int
    pins: str
    phase: int
    tape: str
    append: str
    beats: int


def decode(t, pins):
    """No command count, input, reference row, history or lookahead."""
    a, b, c, _, _ = pins
    key = sum(int(bit) << i for bit, i in zip(pins, OFFSET))
    if key in (5, 7, 37, 39, 99, 68):
        phase, head, rear, beats = 0, a, b, 1
    elif key in (101, 102, 69, 71, 33):
        phase, head, rear, beats = 1, b, a, 3 if b == "1" else 1
    elif key in (0, 1, 36, 38, 66):
        phase, head, rear, beats = 2, c, a, 28 if c == "1" else 3
    else:
        raise ValueError(f"unrecognized contact key {key}")
    if key in (38, 68, 66):
        return Event(t, pins, phase, "", "", 0)
    tape = head+rear if key in (5, 7, 37, 39, 69, 71, 36) else head
    return Event(t, pins, phase, tape, RULES[phase] if head == "1" else "", beats)


@dataclass(frozen=True)
class Trace:
    runner: str
    events: tuple[Event, ...]
    alarm: int | None
    clock: str


def intervention(word, lap):
    if lap is None:
        return None
    if lap < 0 or word not in ("10", "01") or (word == "10" and lap):
        raise ValueError("switch a generated singleton at 10 lap zero or 01 lap zero or later")
    return 22 if word == "10" else 44+352*lap


def replay(word, backend="auto", lap=None, turns=15):
    if turns < 6 or (lap is not None and turns < 3*lap+4):
        raise ValueError("allow enough contacts to see the selected comparison")
    edit = intervention(word, lap)
    end = max(680, 352*((turns+2)//3))
    windows = [(t, 3, 1) for t in range(end+1)]
    windows.extend((t, 53+t+d, 1) for t in range(0, end+1, 11) for d in OFFSET)
    windows.sort(key=lambda w: w[0])
    changes = [] if edit is None else [(edit, 53+edit)]
    runner, rows = sample(install(seed(word)), windows, backend, flips=changes)
    clock = "".join(row for row, (_, x, _) in zip(rows, windows) if x == 3)
    observed = [row for row, (_, x, _) in zip(rows, windows) if x != 3]
    if edit is not None:
        # The engine samples a changed tick just before making the flip.
        j = 5*(edit//11)+2
        observed[j] = str(1-int(observed[j]))
    t, tape = 0, word
    events = []
    for j in range(turns):
        if t == edit:
            assert tape in ("0", "1")
            tape = str(1-int(tape))
        k = 5*(t//11)
        event = decode(t, "".join(observed[k:k+5]))
        events.append(event)
        assert event.phase == j % 3 and event.tape == tape
        if t:
            assert clock[t-11:t-7] == "1010"
        if not tape:
            break
        tape = tape[1:]+(RULES[j % 3] if tape[0] == "1" else "")
        t += 11*event.beats
    expected = DUE[word] if edit is None else (483 if edit == 44 else None)
    alarms = [i for i in range(4, len(clock)) if clock[i-4:i+1] == "11101"]
    first = next((i for i, b in enumerate(clock) if b != EARLY[i % 11]), None)
    assert alarms == ([] if expected is None else [expected])
    assert first == expected
    return Trace(runner, tuple(events), first, clock)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in DUE:
        for lap in {"01": (None, 0, 1), "10": (None, 0)}.get(word, (None,)):
            result = replay(word, args.backend, lap)
            print(result.runner, word, "edit tick", intervention(word, lap),
                  "→", " → ".join(f"{e.tape or 'ε'}@{e.tick}" for e in result.events[:7]),
                  "site 3 alarm", result.alarm)
