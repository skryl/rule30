"""Replay the 272-site cyclic tag bank on one exact Rule 30 cone.

Geometric slots contain two payload cells and one occupancy cell. Slots
are interpreted at two stationary receivers. The second one sees the two
previous payload bits as independent marks on a physical 11,00 template.
The filters below read every tick. No filter drives the evolution.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

WIDTH = 272
BASE = 0x50DAF152E2118C38AF150E2118C3884630E2118C3884630E2118C3884630E213DECA
HIGH = 0xE42D497DDFFD29350000000000000000000000000000000000000000000000000000
PROGRAM = Program(("11", "00"))
KEY = (267, 271, 279, 296, 297)
LO, HI = 186, 331
LAYERS = (0, 1, 2, 4, 5, 9, 16, 17)


@dataclass(frozen=True)
class Record:
    present: int
    high: int

    def __post_init__(self):
        if self.present not in (0, 1) or self.high not in (0, 1):
            raise ValueError("nonbinary record")

    def tile(self):
        mask = (int(self.present) << 241) ^ (HIGH if self.high else 0)
        return f"{BASE ^ mask:0272b}"[::-1]

    def block(self):
        bit = str(int(self.present))
        return bit+"0" if self.high else "0"+bit


BLANK = Record(0, 0).tile()


def seed(records):
    """The first real tile starts at -272. The same blank repeats on both sides."""
    data = "".join(r.tile() for r in reversed(records))
    return Row(data, -len(data), BLANK[::-1], BLANK)


def compile_even(word):
    """Allocate one editable site for each input bit, without running the source."""
    if len(binary(word)) % 2:
        raise ValueError("supply an even-length tape")
    return tuple(Record(int(b), 1-i % 2) for i, b in enumerate(word))


def marked(prefix, switch):
    """Input (0d1)...(0dn)(x0) with the only high record at the end."""
    return tuple(Record(int(b), 0) for b in binary(prefix)) + (Record(switch, 1),)


def source(records):
    return "".join(r.block() for r in records)


def next_tape(word):
    """Reference source only. Each generation begins at phase zero."""
    if len(binary(word)) % 2:
        raise ValueError("need a whole number of input pairs")
    for phase, tape in PROGRAM.states(word, len(word)):
        pass
    if phase:
        raise AssertionError("phase did not reset")
    return tape


def pin(i):
    return 241-WIDTH*i


def clock(frame, shift=0):
    return "".join(frame[j+shift-LO] for j in KEY) == "01000"


def occupied(slot):
    return slot[:2] if slot[2] == "1" else ""


def first(frame):
    return occupied(frame[244-LO:247-LO]) if clock(frame) else ""


def second(frame):
    if not clock(frame, 34) or frame[280-LO] == "0":
        return ""
    a, b = frame[278-LO:280-LO]
    pairs = frame[299-LO:303-LO]
    return (pairs[:2] if a == "1" else "") + (pairs[2:] if b == "1" else "")


@dataclass(frozen=True)
class Trace:
    backend: str
    frames: tuple
    layers: dict
    start: int

    def slot(self, i):
        """Raw simultaneous payload, payload, occupancy at tick 9."""
        k = 244-WIDTH*i-self.start
        return self.layers[9][k:k+3]

    def generated(self):
        return "".join(occupied(self.slot(i)) for i in range(1, 1-self.start//WIDTH))

    def stream(self, read):
        return "".join(read(f) for f in self.frames)

    def alarms(self):
        return [t for t, f in enumerate(self.frames) if f[291-LO:296-LO] == "00000"]

    def temporal(self):
        """Start ticks. The final bit of each report comes five ticks later."""
        column = "".join(f[292-LO] for f in self.frames)
        return [t for t in range(len(column)-5) if column.startswith("110011", t)]


def capture(records, *, flips=(), backend="auto", extra=WIDTH):
    """One run, including every tick at both ports and early whole-bank rows.

    Diagnostic flips apply *after* the requested samples of their tick.
    """
    if extra < 0:
        raise ValueError("negative observation extension")
    row = seed(records)
    last = WIDTH*(len(records)+1)+extra
    requests = [(t, row.start if t in LAYERS else LO,
                 HI+1-(row.start if t in LAYERS else LO)) for t in range(last+1)]
    name, raw = sample(row, requests, backend, flips=flips)
    frames = tuple(r[-(HI-LO+1):] for r in raw)
    return Trace(name, frames, {t: raw[t] for t in LAYERS}, row.start)


def check(got, expected, context):
    if got != expected:
        raise AssertionError(f"{context}: got {got!r}, expected {expected!r}")


def verify(records, *, original=None, backend="auto", extra=WIDTH):
    """Validate raw writes, clocks, arrivals, both source tapes and both alarms."""
    trace = capture(records, backend=backend, extra=extra)
    old = trace.layers[0]
    check(trace.layers[17][17:], old[:-17], "whole-bank return")
    for i, r in enumerate(records, 1):
        j = pin(i)-trace.start
        x, y = int(r.present), int(r.high)
        q = x & y
        p = 1 if y else 16
        check(old[j], str(1-x), (i, "input"))
        check(trace.layers[p][j+p], str(x), (i, "generated occupancy"))
        check(trace.layers[2][j-2:j+2:2], f"{x & (1-y)}{1-q}", (i, "gates"))
        check(trace.layers[2][j+1], str(x), (i, "presence"))
        check(trace.layers[4][j]+trace.layers[5][j], f"{q}{q}", (i, "serial"))
        check(trace.slot(i), f"{q}{q}{x}", (i, "written"))
    for t, f in enumerate(trace.frames):
        i, phase = divmod(t, WIDTH)
        check(clock(f), phase == 9, (t, "first strobe"))
        check(clock(f, 34), phase == 43, (t, "second strobe"))
        if phase in (9, 43):
            j = (244 if phase == 9 else 278)-LO
            expected = trace.slot(i) if 1 <= i <= len(records) else "000"
            check(f[j:j+3], expected, (t, "received payload and occupancy"))
            check(f[j+21:j+25], "1100", (t, "template"))
        if phase == 10:
            r = records[i-1] if 1 <= i <= len(records) else Record(0, 0)
            check(f[245-LO], str(int(r.present and not r.high)), (t, "local rule output"))
    a = next_tape(source(records) if original is None else original)
    b = next_tape(a)
    check(trace.generated(), a, "simultaneous first tape")
    check(trace.stream(first), a, "stationary first tape")
    check(trace.stream(second), b, "stationary second tape")
    check(next_tape(b), b, "source return")
    hits = [WIDTH*i+55 for i, r in enumerate(records, 1) if r.high and not r.present]
    check(trace.alarms(), hits, "spatial alarms")
    check(trace.temporal(), [t-2 for t in hits], "single-site alarms")
    return trace


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="101", help="low-record bits or even tape")
    parser.add_argument("--switch", type=int, choices=(0, 1), default=0)
    parser.add_argument("--even", action="store_true", help="use direct even-tape encoding")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    records = compile_even(args.bits) if args.even else marked(args.bits, args.switch)
    raw = args.bits if args.even else source(records)
    trace = verify(records, original=raw, backend=args.backend)
    print(f"Input {raw!r} on {len(records)} tiles. {trace.backend} through tick {len(trace.frames)-1}.")
    print(f"Written at tick 9 and read at port 1   {trace.generated()!r}")
    print(f"Read at port 2                         {trace.stream(second)!r}")
    print(f"Five-zero event ticks                 {trace.alarms()}")
    print(f"Site-292 word start ticks             {trace.temporal()}")
    if args.even:
        print("Here alarms flag missing high records. The halting equivalence needs the marked family.")
    else:
        i = len(records)
        alt = marked(args.bits, 1-args.switch)
        changed = capture(records, backend=args.backend, flips=[(1, pin(i)+1)])
        control = capture(alt, backend=args.backend)
        check(changed.frames[2:], control.frames[2:], "one-cell changed future")
        print(f"Flip site {pin(i)+1} at tick 1. New event ticks {changed.alarms()}.")


if __name__ == "__main__":
    main()
