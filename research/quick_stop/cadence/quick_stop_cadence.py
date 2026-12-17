"""Rule 30 contacts for the cyclic tag program (empty, 01).

All 63 tapes through length five use one decoder and the same clock.
The finite support table was fitted using the target traces. For all
four-bit tapes the last literal input needs no support changes.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import EARLY
from research.quick_stop.free.quick_stop_free import ARMED, install

# Sites 21 through 50, indexed by the tape in low-bit-first order with
# a trailing 1 sentinel. Entry zero is unused.
SUPPORT = (
    None,
    0x00000F1D, 0x0005B977, 0x000338B2, 0x0000BC5A, 0x000E48D1, 0x00001776,
    0x00005CF9, 0x0013D4CE, 0x000E779A, 0x008B74FE, 0x016D5296, 0x0012E6C9,
    0x000D216F, 0x0136FEEA, 0x0083D602, 0x0FD18C89, 0x06E34FD2, 0x0A2C5099,
    0x181EB292, 0x0E43AEEF, 0x0022CD36, 0x08738686, 0x03779BC2, 0x0FD18C89,
    0x06E34FD2, 0x0A2C5099, 0x181EB292, 0x0E43AEEF, 0x0022CD36, 0x08738686,
    0x03779BC2, 0x011704F0, 0x00E71CCE, 0x02CD31CE, 0x038D1017, 0x032A458F,
    0x06055021, 0x1F37CED9, 0x15B00B8F, 0x00426ABF, 0x00E1CD4E, 0x32F67491,
    0x234C8D2A, 0x22BC6F8F, 0x03A34A64, 0x1E1C4EA2, 0x10C53F4E, 0x029B7262,
    0x0076F9C2, 0x01D6DD86, 0x025A9434, 0x0091A964, 0x0078B672, 0x001551B6,
    0x01863317, 0x00AF673A, 0x0027BBE1, 0x0322CEEA, 0x0AB6F12F, 0x02C3A4AF,
    0x01A8932F, 0x00836E89, 0x00E25A52,
)


def words():
    for n in range(6):
        for bits in product("01", repeat=n):
            yield "".join(bits)


def seed(word):
    if len(word) > 5 or set(word) - {"0", "1"}:
        raise ValueError("expected a binary tape with at most five bits")
    index = int("1"+word[::-1], 2)
    return ARMED | (SUPPORT[index] << 20) | (index << 50)


@dataclass(frozen=True)
class Pins:
    clock: int
    extra: int
    odd: int
    even: int

    @property
    def head(self):
        return self.odd if self.clock else self.even

    @property
    def append(self):
        return self.clock and self.odd

    @property
    def step(self):
        return 17 if self.clock else 27

    @property
    def test(self):
        return 24 if self.clock else 29


def observe(word, end, backend="auto"):
    engine, rows = sample(install(seed(word)), [(t, 3, 29) for t in range(end+1)], backend)
    return engine, [Pins(int(r[0]), int(r[24]), int(r[27]), int(r[28])) for r in rows]


def decode(pins, t, depth=9):
    """Read the current queue with bounded lookahead in four columns."""
    p = pins[t]
    if pins[t+p.test].clock:
        return ""
    if depth == 0:
        return ("1" if p.clock else "01")+("01" if p.extra else "")
    rest = decode(pins, t+p.step, depth-1)
    return str(p.head)+(rest[:-2] if p.append else rest)


def reports(pins):
    """A physical observer needs only these five consecutive clock bits."""
    clock = "".join(str(p.clock) for p in pins)
    return [t for t in range(4, len(clock)) if clock[t-4:t+1] == "11101"]


@dataclass(frozen=True)
class Event:
    tick: int
    tape: str
    site: int
    bit: int
    write: bool


@dataclass(frozen=True)
class Trace:
    runner: str
    events: tuple[Event, ...]
    empty: int | None
    report: int | None


def replay(word, backend="auto", turns=14):
    """Compare the actual four-column decoder with the independent source."""
    if turns < 10:
        raise ValueError("allow at least ten contacts")
    engine, pins = observe(word, 22*turns+280, backend)
    tape, events, t, empty = word, [], 3, None
    for j in range(turns):
        p = pins[t]
        visible = decode(pins, t)
        assert visible == tape, (word, j, visible, tape)
        assert p.clock == j % 2 and t == 22*j+(8 if p.clock else 3)
        events.append(Event(t, visible, 30 if p.clock else 31, p.head,
                            bool(visible and p.append)))
        if not tape:
            empty = 22*j
            break
        assert p.head == int(tape[0])
        assert p.append == (j % 2 and tape[0] == "1")
        if len(word) == 4 and j >= 4:
            assert p.extra == (word[1] == word[3] == "1")
        tape = tape[1:]+("01" if j % 2 and tape[0] == "1" else "")
        t += p.step
    report = None if empty is None else empty+32
    assert reports(pins) == ([] if report is None else [report])
    first = next((j for j, p in enumerate(pins) if str(p.clock) != EARLY[j % 11]), None)
    assert first == report
    return Trace(engine, tuple(events), empty, report)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--word", help="inspect one binary tape")
    ap.add_argument("--turns", type=int, default=14)
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    if args.word is None:
        rows = [replay(w, args.backend, args.turns) for w in words()]
        ended = sum(r.report is not None for r in rows)
        print(rows[0].runner, len(rows), "inputs,", ended, "alarms,",
              len(rows)-ended, "live prefixes checked")
        return
    r = replay(args.word, args.backend, args.turns)
    for e in r.events:
        use = ("append 01" if e.write else "delete") if e.tape else "empty"
        print(e.tick, e.tape or "ε", f"site {e.site}", e.bit if e.tape else "-", use)
    print(r.runner, "empty frame", r.empty, "site 3 alarm", r.report)


if __name__ == "__main__":
    main()
