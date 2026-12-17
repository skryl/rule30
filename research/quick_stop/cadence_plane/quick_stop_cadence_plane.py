"""One fixed Rule 30 support for all sixteen four-bit Cadence inputs.

The even contact reads site 84 when site 31 is high, otherwise zero.
The odd contact reads site 30. Site 3 controls their timing and is
the only site needed to detect a halt.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY
from research.quick_stop.cadence.quick_stop_cadence import reports
from research.quick_stop.free.quick_stop_free import install

SUPPORT = 0x19C3380C4A5A8E
INPUT = (81, 24, 89, 32)
COLUMNS = (3, 30, 31, 84)


def seed(word):
    if len(word) != len(INPUT) or set(word) - {"0", "1"}:
        raise ValueError("expected four input bits")
    return SUPPORT | sum(int(b) << (x-1) for b, x in zip(word, INPUT))


@dataclass(frozen=True)
class Pins:
    clock: int
    odd: int
    enable: int
    even: int

    @property
    def head(self):
        return self.odd if self.clock else self.enable & self.even

    @property
    def append(self):
        return self.clock and self.odd

    @property
    def step(self):
        return 17 if self.clock else 27


def observe(word, end, backend="auto", edit=False):
    if edit and word[1::2] != "00":
        raise ValueError("the diagnostic applies only on the four halting inputs")
    windows = [(t, x, 1) for t in range(end+1) for x in COLUMNS]
    engine, rows = sample(install(seed(word)), windows, backend,
                          flips=[(30, 30)] if edit else [])
    if edit and end >= 30:
        # Samples on a modified tick are taken just before its edit.
        rows[4*30+1] = str(1-int(rows[4*30+1]))
    return engine, [Pins(*map(int, rows[j:j+4])) for j in range(0, len(rows), 4)]


def decode(pins, t, depth=6):
    """Read the whole queue. The external decoder receives no command index."""
    p = pins[t]
    if pins[t+(24 if p.clock else 29)].clock:
        return ""
    if not depth:
        extra = not pins[t+(1 if p.clock else 2)].odd
        return ("1" if p.clock else "01")+("01" if extra else "")
    rest = decode(pins, t+p.step, depth-1)
    return str(p.head)+(rest[:-2] if p.append else rest)


@dataclass(frozen=True)
class Event:
    tick: int
    tape: str
    pins: Pins


@dataclass(frozen=True)
class Trace:
    runner: str
    events: tuple[Event, ...]
    alarm: int | None


def replay(word, backend="auto", turns=16, edit=False):
    """Verify all selected contacts against the raw autonomous or diagnostic orbit."""
    if turns < 7:
        raise ValueError("allow at least seven contacts")
    engine, pins = observe(word, 22*turns+210, backend, edit)
    if edit:
        # Start at the changed contact. The earlier decoder can see the edit.
        t, j, tape = 30, 1, "1"+word[2:]
    else:
        t, j, tape = 3, 0, word
    events = []
    while j < turns:
        p = pins[t]
        seen = decode(pins, t)
        assert seen == tape and p.clock == j % 2
        events.append(Event(t, seen, p))
        if not tape:
            break
        assert p.head == int(seen[0])
        if j in (0, 2):
            assert p.enable and p.even == int(word[j])
        assert p.append == (j % 2 and tape[0] == "1")
        tape = tape[1:]+("01" if p.append else "")
        t += p.step
        j += 1
    alarm = 120 if not edit and word[1::2] == "00" else None
    assert reports(pins) == ([] if alarm is None else [alarm])
    first = next((t for t, p in enumerate(pins) if str(p.clock) != EARLY[t % 11]), None)
    assert first == alarm
    return Trace(engine, tuple(events), alarm)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--edits", action="store_true")
    args = ap.parse_args()
    for bits in product("01", repeat=4):
        word = "".join(bits)
        for edit in ([False, True] if args.edits and word[1::2] == "00" else [False]):
            trace = replay(word, args.backend, edit=edit)
            print(trace.runner, word, "edited" if edit else "ordinary",
                  "→", " → ".join(e.tape or "ε" for e in trace.events[:8]),
                  "site 3 alarm", trace.alarm)
