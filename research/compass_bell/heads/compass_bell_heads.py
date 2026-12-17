"""A three-head Bell reader. The controller gets only local bits and moves."""

from dataclasses import dataclass
from typing import Protocol


class Pin(Protocol):
    def bit(self) -> int: ...
    def left(self) -> None: ...
    def right(self) -> None: ...
    def tick(self) -> None: ...


@dataclass(frozen=True)
class Together:
    """Before the first write, the unused clock head follows the reference."""

    a: Pin
    b: Pin

    def bit(self):
        return self.a.bit()

    def left(self):
        self.a.left()
        self.b.left()

    def right(self):
        self.a.right()
        self.b.right()

    def tick(self):
        self.a.tick()
        self.b.tick()


def move(pin, ticks=32):
    for _ in range(ticks):
        pin.tick()


def ray(pin, index):
    # All calls use fixed nonnegative ray numbers.
    for _ in range(index + 2):
        pin.right()
    out = pin.bit()
    for _ in range(index + 2):
        pin.left()
    return out


def colour(pin):
    word = sum(ray(pin, 7 + i) << i for i in range(5))
    return (0xA005000100002690047000C0003008B >> (4 * word)) & 15


def scan(x, y, boundary=None):
    """Read towards the left. On return all heads are back at the source."""
    heads = (x, y) if boundary is None else (x, y, boundary)
    marker = heads[-1]
    equal = True
    while True:
        for pin in heads:
            pin.left()
        if marker.bit():
            break
        equal = equal and x.bit() == y.bit()
    far = x.bit()
    while True:
        for pin in heads:
            pin.right()
        if marker.bit():
            return equal, far


def hop(ref, trial, spent=0):
    move(trial, 32 - spent)
    while scan(trial, ref) != (True, 0):
        move(trial)
    while not scan(ref, trial)[0]:
        move(ref)


def pop(ref, trial, spent=0):
    previous = colour(ref)
    while True:
        hop(ref, trial, spent)
        current = colour(ref)
        if (current - previous) % 13 in (1, 12):
            return
        previous, spent = current, 0


def vacancy(pin, odd):
    return colour(pin) == (12 if odd else 1)


@dataclass(frozen=True)
class Panel:
    """All constants are fixed before the input is installed."""

    rules: tuple
    mark: int
    payload: int = 0

    def __post_init__(self):
        if not 0 <= self.mark < len(self.rules) or self.payload < 0:
            raise ValueError("invalid table or payload")

    def advance(self, slot):
        phase, odd = slot
        return (phase + 1) % len(self.rules), not odd

    @property
    def top(self):
        return 13 + 26 * self.payload

    @property
    def cap(self):
        return 1 << self.top.bit_length()

    @property
    def extra(self):
        n = self.top + 1
        count = 0
        while n < self.cap:
            n += n & -n
            count += 1
        return count

    def rate(self, slot, fresh, bit):
        phase, odd = slot
        charge = ((3, 25), (9, 23))[phase == self.mark][int(bit)]
        if odd:
            charge = 26 - charge
        old = 0 if fresh else charge + 13
        return 64 * (63 * self.top - charge) - old, 64 * self.cap * 63

    def preflight(self, ref, trial, slot):
        while not vacancy(ref, slot[1]):
            pop(ref, trial)
            slot = self.advance(slot)
        for _ in range(self.extra):
            hop(ref, trial)
        return slot

    def transfer(self, main, spare, aux, end, fresh, bit):
        while not scan(spare, aux)[0]:
            move(spare)
        rate, period = self.rate(end, fresh, bit)
        phase = 0
        for _ in range(63):
            while True:
                move(aux)
                if phase < rate:
                    move(main)
                phase = (phase + 1) % period
                if scan(aux, spare)[0]:
                    break
        while not scan(spare, main, aux)[0]:
            move(spare)

    def reads(self, main, spare, aux):
        for pin in (main, spare, aux):
            move(pin)
        slot = (0, False)
        end = None
        while True:
            ref = Together(spare, aux) if end is None else spare
            blank = vacancy(ref, slot[1])
            wait = 6 if slot[1] else 20
            move(main, wait)
            bit = ray(main, 15)
            move(main, 1)
            gate = ray(main, 9)
            yield None if blank else bit, gate
            if blank:
                return
            rule = self.rules[slot[0]] if bit else ()
            pop(ref, main, wait + 1)
            slot = self.advance(slot)
            fresh = vacancy(main, slot[1])
            for next_bit in rule:
                if end is None:
                    end = self.preflight(spare, aux, slot)
                self.transfer(main, spare, aux, end, fresh, next_bit)
                end = self.advance(end)
                fresh = False

    def alarm(self, *pins):
        return any(gate for _, gate in self.reads(*pins))


@dataclass(frozen=True)
class Reading:
    main: int
    auxiliary: int
    tick: int
    bit: str | None
    gate: bool


class Diagram:
    """Replay harness. State and coordinates are private to the device.

    Record the complete moving strip at every observed tick. The native
    runner replays all those strips on one Rule 30 evolution afterwards.
    """

    def __init__(self, launch, width):
        from research.compass.ring import compass_ring as ring
        if width < 3:
            raise ValueError("replay width must include ray -3")
        self.width = width
        self.start = ring.P * launch + 1
        self.rows = {0: ring.move(ring.raw(ring.BASE, width), width, self.start)}
        self.reads = 0
        self.leftmost = -2

    def verify(self, backend):
        from research.compass.ring import compass_ring as ring
        size = self.width + 150
        windows = {(self.start + t, -self.width, size): f"{bits:0{size}b}"[::-1]
                   for t, bits in self.rows.items()}
        return ring.verify(ring.BASE, windows, self.width, backend)


class Reader:
    """A local read head. tick carries it one cell to the right."""

    def __init__(self, diagram, row=0, site=-2):
        self.diagram = diagram
        self.time = self.cached = row
        self.site = site
        self.bits = diagram.rows[row]

    def bit(self):
        board = self.diagram
        if self.cached != self.time:
            if self.time not in board.rows:
                from research.compass.ring import compass_ring as ring
                board.rows[self.time] = ring.move(self.bits, board.width, self.time - self.cached)
            self.cached = self.time
            self.bits = board.rows[self.time]
        if not -board.width <= self.site < 150:
            raise ValueError("replay strip too narrow")
        board.reads += 1
        return (self.bits >> (board.width + self.site)) & 1

    def left(self):
        self.site -= 1
        if self.site < self.diagram.leftmost:
            self.diagram.leftmost = self.site

    def right(self):
        self.site += 1

    def tick(self):
        self.time += 1


def replay(p, word, steps=5, *, width=96, z=0, backend="auto"):
    """No clock, numerical shortcut or record-length test in the reader.

    The replay bound and coordinate checks belong to this test harness.
    """
    from itertools import islice
    from research.compass_bell.overview.compass_bell import launch
    from research.compass_bell.duet.compass_bell_duet import delay, scale
    if steps < 1:
        raise ValueError("need a positive visit limit")
    panel = Panel(p.program.rules, p.mark, z)
    origin = launch(p, z, 0, word)
    diagram = Diagram(origin, width)
    pins = [Reader(diagram) for _ in range(3)]
    main, spare, aux = pins
    rows = []
    for bit, gate in islice(panel.reads(*pins), steps):
        if any(pin.site != -2 for pin in pins) or spare.time % 32 or aux.time % 32:
            raise AssertionError("a reader failed to return to the source")
        rows.append(Reading(spare.time // 32, aux.time // 32, main.time,
                            None if bit is None else str(bit), bool(gate)))

    old = False
    states = p.program.states(word, len(rows) - 1)
    for j, ((slot, tape), reading) in enumerate(zip(states, rows, strict=True)):
        t = launch(p, z, j, tape) + (1 << (6 * j)) - origin
        u = (scale(z) << (6 * (j + len(tape)))) - origin if old else t
        want = Reading(t, u, 32 * t + delay(j) + 1, tape[:1] or None,
                       slot == p.mark and tape.startswith("1"))
        if reading != want:
            raise AssertionError((reading, want))
        old = old or bool(tape.startswith("1") and p.program.rules[slot])
    return diagram.verify(backend), rows, diagram.reads, -2 - diagram.leftmost


if __name__ == "__main__":
    from argparse import ArgumentParser
    from research.compass_bell.overview.compass_bell import Target
    from research.general.rule30.rule30 import Program

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--rules", default="1,,,")
    cli.add_argument("--mark", type=int, default=1)
    cli.add_argument("--word", default="1")
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--visits", default=5, type=int)
    cli.add_argument("--width", default=96, type=int)
    args = cli.parse_args()
    table = Target(Program(tuple(args.rules.split(","))), args.mark)
    result = replay(table, args.word, args.visits, backend=args.backend, width=args.width)
    print(result[0], result[2], "reads, maximum depth", result[3])
    for row in result[1]:
        print(row)
