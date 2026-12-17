"""Two forward Bell cursors, one auxiliary pass, then six records per output bit.

The compact physical replay visits the original strobe rows and checks
every observation against one unedited Rule 30 light cone. The separate
arithmetic replay uses the proved clock law to skip long record intervals.
The table and payload fix the receiver, including its finite cadence.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.ring import compass_ring as ring
from research.compass_bell.overview.compass_bell import Target, charge, encode_program, launch
from research.general.rule30.rule30 import Program, words
from research.watch_head.pilot.watch_head_pilot import DISPLAY


EXAMPLE = Target(Program(("1", "", "", "")), 1)


@dataclass(frozen=True)
class Output:
    bit: str | None
    gate: bool


@dataclass(frozen=True)
class Visit:
    main: int
    auxiliary: int
    tick: int
    output: Output


def delay(slot):
    return 6 if slot % 2 else 20


def scale(z):
    if z < 0:
        raise ValueError("negative payload")
    return 1 << (13+26*z).bit_length()


def extra(z):
    """Fixed number of initial alignment records, compiled once."""
    cap = scale(z)
    s, count = 14+26*z, 0
    while s < cap:
        s += s & -s
        count += 1
    return count


def cadence(p, z, slot, fresh, bit):
    cost = charge(p, slot, bit)
    cycles = 64*63*scale(z)
    advance = 64*(63*(13+26*z)-cost)-(0 if fresh else cost+13)
    if not 0 < advance < cycles:
        raise AssertionError(("cadence", advance, cycles))
    return advance, cycles


class Controller:
    """Finite control shared by both replay backends."""

    def __init__(self, p, z):
        self.p = p
        self.z = z
        self.period = 2*p.size
        self.head = self.tail = 0

    @staticmethod
    def pop(cursor):
        current, empty = cursor.record_ports()
        while True:
            cursor.record()
            hue, vacant = cursor.record_ports()
            if (hue-current) % 13 in (1, 12):
                return empty
            current, empty = hue, vacant

    def preflight(self, auxiliary):
        while auxiliary.display(delay(self.tail)).bit is not None:
            self.pop(auxiliary)
            self.tail = (self.tail+1) % self.period
        for _ in range(extra(self.z)):
            auxiliary.record()

    def follow(self, main, auxiliary, bit):
        fresh = self.pop(main)
        if bit == "1":
            for b in self.p.program.rules[self.head % self.p.size]:
                speed, period = cadence(self.p, self.z, self.tail, fresh, b)
                auxiliary.shift(main, speed, period)
                self.tail = (self.tail+1) % self.period
                fresh = False
        self.head = (self.head+1) % self.period

    def run(self, main, auxiliary):
        """Both cursors enter one strobe past the installed row.

        Position fields are diagnostic. Only the slot and the displayed
        bits choose the transitions. Continue after a mark for testing.
        """
        self.preflight(auxiliary)
        while True:
            wait = delay(self.head)
            output = main.display(wait)
            yield Visit(main.time, auxiliary.time, ring.P*main.time+wait+1, output)
            if output.bit is None:
                break
            self.follow(main, auxiliary, output.bit)


@lru_cache(maxsize=26)
def upper(t):
    return ring.move(ring.raw(ring.BASE, 0), 0, t)


class Arithmetic:
    """Reference clock. This is not the raw observation algorithm."""

    def __init__(self, s):
        self.s, self.time = s, 1

    def record(self):
        n = self.s+self.time
        self.time += n & -n

    def panel(self, d):
        return upper((ring.P*(self.s+self.time)+1+d) % 26)

    def display(self, d):
        a = self.panel(d)
        bit = None if (a >> 2) & 1 else str((a >> 15) & 1)
        return Output(bit, bool((self.panel(d+1) >> 9) & 1))

    def record_ports(self):
        a = self.panel(0)
        return DISPLAY.index(a >> 7 & 31), bool(a >> 2 & 1)

    def shift(self, main, speed, period):
        saved = self.time
        for _ in range(6):
            self.record()
        n, r = divmod(self.time-saved, period)
        if r:
            raise AssertionError(("partial cycle", r))
        main.time += n*speed


class Strip:
    """Read one exact moving interval with the 143-cell continuation."""

    def __init__(self, width, origin, bits, samples):
        self.width = width
        self.origin = origin
        self.bits = bits
        self.samples = samples
        self.time = 1

    def window(self, d, r, size):
        if not -self.width <= r < r+size <= 150:
            raise ValueError("replay strip too narrow")
        bits = ring.move(self.bits, self.width, d) if d else self.bits
        value = bits >> (self.width+r) & ((1 << size)-1)
        key = self.origin+ring.P*self.time+d, r, size
        text = f"{value:0{size}b}"[::-1]
        if self.samples.setdefault(key, text) != text:
            raise AssertionError(("different samples at one position", key))
        return value

    def display(self, d):
        empty = self.window(d, 2, 1)
        bit = None if empty else str(self.window(d, 15, 1))
        return Output(bit, bool(self.window(d+1, 9, 1)))

    def record_ports(self):
        return DISPLAY.index(self.window(0, 7, 5)), bool(self.window(0, 2, 1))

    def depth(self):
        lower = self.bits & ((1 << (self.width-2))-1)
        if not lower:
            raise ValueError("replay strip too narrow")
        ray = lower.bit_length()-1-self.width
        self.window(0, ray, -2-ray)
        return ray

    def tick(self):
        self.bits = ring.move(self.bits, self.width, ring.P)
        self.time += 1

    def record(self):
        previous = self.depth()
        self.tick()
        while self.depth() >= previous:
            self.tick()

    def shift(self, main, speed, period):
        phase = 0
        for _ in range(6):
            previous = self.depth()
            while True:
                self.tick()
                if phase < speed:
                    main.tick()
                phase = (phase+1) % period
                if self.depth() < previous:
                    break
        if phase:
            raise AssertionError(("partial physical cycle", phase))


def validate(p, z, word, visits):
    """Cross-check every reached state after observation."""
    s = launch(p, z, 0, word)
    states = p.program.states(word, len(visits)-1)
    for j, ((slot, tape), event) in enumerate(zip(states, visits, strict=True)):
        main = launch(p, z, j, tape)+(1 << (6*j))-s
        auxiliary = (scale(z) << (6*(j+len(tape))))-s
        output = Output(tape[:1] or None, slot == p.mark and tape.startswith("1"))
        want = Visit(main, auxiliary, ring.P*main+delay(j)+1, output)
        if event != want or main > auxiliary:
            raise AssertionError((j, event, want))


def replay(p, word, steps=5, *, raw=False, packed=False, width=128, backend="auto"):
    """The step bound limits the replay transcript only."""
    from itertools import islice
    if steps < 1 or width < 3:
        raise ValueError("need one or more visits and a positive strip")
    z = encode_program(p) if packed else 0
    s = launch(p, z, 0, word)
    ctl = Controller(p, z)
    if raw:
        origin = ring.P*s+1
        initial = ring.move(ring.raw(ring.BASE, width), width, origin+ring.P)
        samples = {}
        a, b = (Strip(width, origin, initial, samples) for _ in range(2))
    else:
        a, b = Arithmetic(s), Arithmetic(s)
    visits = list(islice(ctl.run(a, b), steps))
    validate(p, z, word, visits)
    if raw:
        name = ring.verify(ring.BASE, samples, width, backend)
    else:
        name = "arithmetic"
    return name, visits


def check(bound):
    tables = [
        EXAMPLE, Target(Program(("",)), 0),
        Target(Program(("01", "", "", "1000")), 2),
        Target(Program(("011", "", "10", "0", "001")), 4),
        Target(Program(("1", "", "00", "11", "0", "101", "1010")), 6),
    ]
    return sum(len(replay(p, word, 12, packed=packed)[1])
               for p in tables for word in words(bound) for packed in (False, True))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,,,")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--word", default="1")
    parser.add_argument("--bound", type=int)
    parser.add_argument("--visits", type=int, default=5)
    parser.add_argument("--raw", action="store_true")
    parser.add_argument("--packed", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    table = Target(Program(tuple(args.rules.split(","))), args.mark)
    if args.bound is not None:
        print(check(args.bound), "arithmetic visits")
    device, rows = replay(table, args.word, args.visits, raw=args.raw,
                          packed=args.packed, backend=args.backend)
    print(device)
    for item in rows:
        print(item)
