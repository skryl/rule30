"""One vertical sample at each moving command. Separate site-3 alarm.

The ordinary runs have no changes. A diagnostic one-pin change on
any beat of 01 drains the tape. The first six reach the alarm.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY
from research.quick_stop.free.quick_stop_free import install

SUPPORT = 0x148F0C16A5A8E
INPUT = (48, 45)
RULES = ("0", "01")
DUE = {"00": 175, "01": None, "10": 175, "11": 461}
SINGLE = (175, 417, 241, 241, 516, 274)
UNFOLD = (10, 28, 4, 19, 13, 27, 0, 22, 8, 30, 6, 17, 15, 25, 2, 20,
          11, 29, 5, 18, 12, 26, 1, 23, 9, 31, 7, 16, 14, 24, 3, 21)


def seed(word):
    if word not in DUE:
        raise ValueError("expected two input bits")
    return SUPPORT | sum(int(b) << (x-1) for b, x in zip(word, INPUT))


def decode(key):
    """Five adjacent sites in increasing order of significance."""
    c, b, e, _, a = (key >> i & 1 for i in range(5))
    if key in (8, 31):
        return 0, ""
    if key == 7:
        return 1, ""
    if key in (9, 11, 25, 27):
        return 0, f"{a}{b}"
    if key in (3, 0, 4):
        return 1, f"{1-(c|e)}{e}"
    if key == 29:
        return 0, f"{1-c}{b}{e}"
    if key in (22, 20, 2, 30, 24):
        return int(key in (22, 20, 2)), str(1-b)
    raise ValueError(f"unknown contact key {key}")


@dataclass(frozen=True)
class Event:
    tick: int
    site: int
    column: str
    key: int
    phase: int
    tape: str
    append: str


@dataclass(frozen=True)
class Trace:
    runner: str
    events: tuple[Event, ...]
    alarm: int | None
    clock: str


def replay(word="01", backend="auto", *, exchange=None, repair=False, turns=12, stream=None):
    """Exchange one bit on the given beat, or try a controlled data stream."""
    if turns < 7:
        raise ValueError("allow at least seven contacts")
    edits = set()
    expected = DUE.get(word)
    if exchange is not None:
        if word != "01" or exchange < 0 or exchange+3 > turns or stream is not None:
            raise ValueError("use 01 and allow two more contacts after a single exchange")
        edits.add(exchange)
        expected = SINGLE[exchange] if exchange < 6 else None
        if repair:
            if exchange not in (0, 2, 4):
                raise ValueError("use a repair after an exchange on beat 0, 2 or 4")
            edits.add(exchange+1)
            expected = None
    elif repair:
        raise ValueError("specify a pair to exchange")
    if stream is not None:
        if word != "01" or set(stream)-set("01") or 2*len(stream)+1 > turns:
            raise ValueError("use 01 and allow two contacts per control bit plus one more")
        edits = {2*k+d for k, b in enumerate(stream) if b == "0" for d in (0, 1)}
    end = max(1120, 11*turns+55)
    windows = [(t, 3, 1) for t in range(end+1)]
    for j in range(turns):
        t = 11*j
        windows.append((t, 44+t, 5))
        windows.extend((t+d, 48+t, 1) for d in range(5))
    windows.sort()
    changes = [(11*k, 45+11*k) for k in sorted(edits)]
    runner, data = sample(install(seed(word)), windows, backend, flips=changes)
    readings = dict(zip(windows, data))
    clock = "".join(readings[t, 3, 1] for t in range(end+1))
    events = []
    tape = word
    for j in range(turns):
        t = 11*j
        row = int(readings[t, 44+t, 5][::-1], 2)
        # The native runner samples first and changes after. The separate
        # vertical column never coincides with an edited cell at edit time.
        assert decode(row) == (j % 2, tape)
        if j in edits:
            row ^= 2
            tape = tape[:-1]+str(1-int(tape[-1]))
        column = "".join(readings[t+d, 48+t, 1] for d in range(5))
        key = UNFOLD[int(column[::-1], 2)]
        phase, observed = decode(key)
        assert row == key and (phase, observed) == (j % 2, tape)
        if stream is None:
            assert clock[t:t+4] == "1010"
        append = RULES[phase] if observed.startswith("1") else ""
        events.append(Event(t, 48+t, column, key, phase, observed, append))
        if not observed:
            break
        tape = tape[1:]+append
    alarms = [i for i in range(4, len(clock)) if clock[i-4:i+1] == "11101"]
    first = next((i for i, b in enumerate(clock) if b != EARLY[i % 11]), None)
    if stream is None:
        assert alarms == ([] if expected is None else [expected])
        assert first == expected
    return Trace(runner, tuple(events), first, clock)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in DUE:
        run = replay(word, args.backend)
        print(run.runner, word, "→", " → ".join(f"{e.tape or 'ε'}@{e.tick}"
              for e in run.events[:7]), "alarm", run.alarm)
    for beat in range(8):
        tested = replay("01", args.backend, exchange=beat)
        print("exchange", beat, "empty", tested.events[-1].tick, "alarm", tested.alarm)
        if beat in (0, 2, 4):
            repaired = replay("01", args.backend, exchange=beat, repair=True)
            print("  restore on next beat, alarm", repaired.alarm)
