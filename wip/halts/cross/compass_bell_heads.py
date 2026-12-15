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

