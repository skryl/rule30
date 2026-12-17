"""A fixed two-input Rule 30 board with distinct generated strings.

The cyclic tag table (001, 01, ε) halts on equal input bits.
A separate comparison inverts just the generated head on tick 50.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY
from research.quick_stop.cadence.quick_stop_cadence import reports
from research.quick_stop.free.quick_stop_free import install

SUPPORT = 0x3A24F98899A5A8E
INPUT = (29, 27)
COLUMNS = (3, 27, 29, 30)
RULES = ("001", "01", "")
WAIT = (15, 6, 12)
SITES = (30, 27, 29)
# The first entry at each phase is its direct head read.
ADDRESS = (
    ((0, 30), (0, 27), (1, 27), (1, 29), (4, 30)),
    ((0, 27), (0, 29), (1, 29), (2, 27)),
    ((0, 29), (0, 30), (2, 30), (3, 30)),
)
LOOKUP = (
    {20: "00", 26: "01", 12: "01", 17: "1", 5: "1", 13: "10",
     3: "11", 28: "0101", 11: "101", 16: "001", 24: ""},
    {2: "0", 11: "1", 8: "001", 0: "001", 6: "0001", 15: "1001",
     9: "101", 4: "01001", 12: "01"},
    {8: "01", 0: "01", 2: "01", 14: "01", 10: "001", 4: "00101",
     12: "0101", 15: "1001", 9: "1", 11: ""},
)


def seed(word):
    if len(word) != 2 or set(word) - {"0", "1"}:
        raise ValueError("expected two input bits")
    return SUPPORT | sum(int(b) << (x-1) for b, x in zip(word, INPUT))


@dataclass(frozen=True)
class Pins:
    clock: int
    x27: int
    x29: int
    x30: int

    def read(self, site):
        return {3: self.clock, 27: self.x27, 29: self.x29, 30: self.x30}[site]


def observe(word, end, backend="auto", edit=False):
    if edit and word != "11":
        raise ValueError("the diagnostic applies to input 11")
    windows = [(t, x, 1) for t in range(end+1) for x in COLUMNS]
    runner, seen = sample(install(seed(word)), windows, backend,
                          flips=[(50, 27)] if edit and end >= 50 else [])
    if edit and end >= 50:
        # The raw sampler reports an edited tick just before the edit.
        seen[4*50+1] = str(1-int(seen[4*50+1]))
    return runner, [Pins(*map(int, seen[i:i+4])) for i in range(0, len(seen), 4)]


@dataclass(frozen=True)
class Event:
    tick: int
    phase: int
    head: int
    tape: str
    append: str


def decode(pins, t):
    """The decoder consults only a window of at most five ticks."""
    phase = (1 if pins[t+1].clock else 0) if pins[t].clock else 2
    head = pins[t].read(SITES[phase])
    key = sum(pins[t+dt].read(x) << j for j, (dt, x) in enumerate(ADDRESS[phase]))
    tape = LOOKUP[phase][key]
    return Event(t, phase, head, tape, RULES[phase] if tape and head else "")


@dataclass(frozen=True)
class Trace:
    runner: str
    events: tuple[Event, ...]
    alarm: int | None


def replay(word, backend="auto", turns=24, edit=False):
    if turns < 13:
        raise ValueError("allow at least thirteen contacts")
    runner, pins = observe(word, 11*turns+110, backend, edit)
    t, tape = 2, word
    events = []
    for j in range(turns):
        if edit and j == 4:
            assert tape == "101"
            tape = "0"+tape[1:]
        event = decode(pins, t)
        assert event.phase == j % 3 and event.tape == tape
        events.append(event)
        if not tape:
            break
        assert event.head == int(tape[0])
        expected = RULES[j % 3] if tape[0] == "1" else ""
        assert event.append == expected
        tape = tape[1:]+expected
        t += WAIT[event.phase]
    alarm = {"00": 43, "11": 153}.get(word) if not edit else None
    assert reports(pins) == ([] if alarm is None else [alarm])
    first = next((i for i, p in enumerate(pins) if str(p.clock) != EARLY[i % 11]), None)
    assert first == alarm
    return Trace(runner, tuple(events), alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--turns", type=int, default=24)
    args = parser.parse_args()
    for word in ("00", "01", "10", "11"):
        for edit in ((False, True) if word == "11" else (False,)):
            trace = replay(word, args.backend, args.turns, edit)
            print(trace.runner, word, "edited" if edit else "ordinary",
                  "→", " → ".join(e.tape or "ε" for e in trace.events[:13]),
                  "site 3 alarm", trace.alarm)
