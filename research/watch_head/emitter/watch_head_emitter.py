"""Two four-entry tables, one active program bit and a moving Rule 30 queue."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import zip_longest

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.rom import watch_head_rom as rom


@dataclass(frozen=True)
class Book:
    low: Program
    high: Program
    mark: int = 0
    mask: int = 5

    def __post_init__(self):
        if len(self.low.rules) != 4 or len(self.high.rules) != 4:
            raise ValueError("expected two four-entry tables")
        if not 0 <= self.mark < 4 or not 0 <= self.mask < 16:
            raise ValueError("invalid mark or mask")

    def deck(self, word: str) -> tuple[int, ...]:
        a = rom.cards(self.low, word, self.mark)
        b = rom.cards(self.high, word, self.mark)
        return (self.mask, *(x for pair in zip_longest(a, b, fillvalue=0) for x in pair))

    def program(self, mode: bool) -> Program:
        """The effective cyclic tag rules, for comparing the independent replay."""
        return Program(tuple((self.low, self.high)[mode ^ (self.mask >> i & 1)].rules[i]
                             for i in range(4)))


def place(bank: bool, i: int) -> int:
    return 1 + 2*i + int(bank)


def base(book: Book, word: str, mode: bool) -> Row:
    upper = rom.base(book.deck(word))
    return Row(("11" if mode else "10")+upper.data, -2, "0", upper.right)


def encode(book: Book, word: str, mode: bool, backend: str = "auto") -> Row:
    """Install the whole row including the leftmost 1 and the common right period."""
    src = base(book, word, mode)
    t = rom.P*rom.launch(0, word)+1
    start = -2-2*t
    end = src.start+len(src.data)+(420*t) % 450
    _, (data,) = sample(src, [(t, start+t, end-start)], backend)
    return Row(data, start, "0", rom.TAIL)


def panel(book: Book, word: str, mode: bool, s: int) -> Row:
    """Only rays -10 and above for local tests at large launch ranks."""
    upper = rom.panel(book.deck(word), s)
    low = rom._advance((7 if mode else 5) << 8, 10, 1) & 1023
    return Row(rom.bits(low, 10)+upper.data, -10, "0", upper.right)


@lru_cache(maxsize=256)
def depth(mode: bool, k: int) -> int:
    """Absolute depth of the k-th tap below the socket of this setting."""
    if k < 0:
        raise ValueError("negative tap index")
    width = 64
    while True:
        z = rom._advance((7 if mode else 5) << (width-2), width, rom.P << k)
        z &= (1 << (width-2))-1
        if z:
            return width+1-z.bit_length()
        width *= 2


@dataclass(frozen=True)
class Command(rom.Output):
    pulse: bool
    wait: int
    bank: bool


class Reader(rom.Reader):
    """Observe an installed row with no program, mode or tape argument.

    The observed lower width limits this finite run. The Lean relation uses
    the actual finite band at each successive address with no global limit.
    """

    def __init__(self, row: Row, width: int = 128):
        if width < 10:
            raise ValueError("at least ten lower rays are needed")
        super().__init__(row, width)
        self.mode = not row[-1]
        self.front: dict[int, str] = {}

    def window(self, t: int, j: int, size: int = 1) -> str:
        if j >= 0 or t % rom.P == 0:
            return super().window(t, j, size)
        if j < -self.width or size < 1 or j+size > 1:
            raise ValueError("outside the lower strip")
        k, r = divmod(t, rom.P)
        while len(self.lower) <= k:
            self.lower.append(rom._advance(self.lower[-1], self.width, rom.P))
        x = rom._advance(self.lower[k], self.width, r) >> (self.width+j)
        out = rom.bits(x & ((1 << size)-1), size)
        self.samples[t, j, size] = out
        return out

    def ready(self, t: int) -> bool:
        clock = int(self.window(t, -10, 5)[::-1], 2)
        return clock in (3, 18) if self.gate(t, 0) else clock == 0

    def issue(self, t: int) -> Command:
        stop, zero, one = (int(self.window(t, j)) for j in (12, 14, 202))
        if stop+zero+one != 1 or (self.window(t, -1) == "0") != self.mode:
            raise AssertionError(("bad command entry", t))
        u = t
        while not self.ready(u):
            u += 1
            if u > t+15:
                raise AssertionError(("no local coincidence", t))
        pulse = self.gate(u, 0)
        bank = self.window(u+1, -1) == "1"
        if (u-t, bank) != (15*pulse, self.mode ^ pulse):
            raise AssertionError(("bad bank choice", t))
        for ray, target, value in ((-10, -8, pulse and not self.mode),
                                   (-6, -3, pulse and self.mode)):
            bit = self.window(u, ray) == "1"
            held = self.window(u+1, target) == self.window(u+2, target)
            if bit != value or held != bit:
                raise AssertionError(("bad lower write", u, ray))
        for tick, b in ((u, not bank), (u+1, bank)):
            self.front[tick] = "110"+str(int(b))+"1"+str(int(b))*2

        def out(i: int) -> bool:
            return self.gate(u, place(bank, i))

        marked = out(0)
        data = ""
        i = fresh = suffix = 0
        while out(1+5*i):
            fresh |= out(2+5*i) << i
            suffix |= out(3+5*i) << i
            present, value = out(4+5*i), out(5+5*i)
            if present:
                data += str(int(value))
            i += 1
        return Command("" if stop else str(one), marked, data, fresh, suffix,
                       pulse, u-t, bank)

    def band(self, t: int, j: int) -> str:
        d = depth(self.mode, 5*j)
        return self.window(t, 1-d, d-4)

    def wait(self, t: int, j: int, target: str | None = None) -> int:
        if target is None:
            target = "0"*(depth(self.mode, 5*j)-5)+"1"
        while True:
            t += rom.P
            if self.band(t, j) == target:
                return t

    def address(self, t: int) -> int:
        j = 0
        while self.window(t, -depth(self.mode, 5*j)) == "0":
            j += 1
        if self.band(t, j) != "0"*(depth(self.mode, 5*j)-5)+"1":
            raise AssertionError(("invalid address", t, j))
        return j

    def verify(self, backend: str = "auto", chunk: int = 16384) -> str:
        """Check the inner strip and the first seven cells of the other front.

        A left-moving edge window of width seven has no dependence on
        anything initially to its right. The two independent exact cones
        are much smaller than the cone covering the intervening cells.
        """
        used = super().verify(backend, chunk)
        if self.front:
            if self.row.left != "0" or self.row[self.row.start] != 1:
                raise ValueError("full left boundary is required for the far write")
            row = Row(cone(self.row, self.row.start, self.row.start+7))
            t, i = 0, 0
            keys = sorted(self.front)
            while i < len(keys):
                stop = min(t+chunk, keys[-1])
                batch = []
                start = i
                while i < len(keys) and keys[i] <= stop:
                    u = keys[i]-t
                    batch.append((u, -u, 7))
                    i += 1
                batch.append((stop-t, t-stop, 7))
                _, raw = sample(row, batch, backend)
                for tick, data in zip(keys[start:i], raw[:-1], strict=True):
                    if data != self.front[tick]:
                        raise AssertionError(("bad far write", tick, data))
                t, row = stop, Row(raw[-1])
        return used


def replay(book: Book, word: str, mode: bool, steps: int = 3,
           backend: str = "auto") -> tuple[str, list[rom.Event]]:
    if steps < 1:
        raise ValueError("need at least one event")
    reader = Reader(encode(book, binary(word), mode, backend))
    events = []
    initial = rom.launch(0, word)
    program = book.program(mode)
    for j, (phase, data) in enumerate(program.states(word, steps-1)):
        event = reader.observe()
        payload = program.rules[phase] if data.startswith("1") else ""
        pulse = data.startswith("1") and bool(book.mask >> phase & 1)
        expected = Command(data[:1], phase == book.mark and data.startswith("1"),
                           payload, *rom.counts(payload), pulse, 15*pulse, mode ^ pulse)
        if (event.address, event.output) != (j, expected):
            raise AssertionError(("command mismatch", event, expected))
        if event.tick != rom.P*(rom.launch(j, data)-initial):
            raise AssertionError(("wrong command entry", event))
        if data:
            pop = rom.P*(rom.launch(j+1, data[1:])-initial)
            end = rom.P*(rom.launch(j+1, data[1:]+payload)-initial)
            if (event.popped, event.end) != (pop, end):
                raise AssertionError(("wrong transition", event, pop, end))
        events.append(event)
    return reader.verify(backend), events


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--low", default=",,,", help="four comma-separated binary words")
    parser.add_argument("--high", default="1,,,", help="four comma-separated binary words")
    parser.add_argument("--word", default="1")
    parser.add_argument("--mode", default=0, type=int, choices=(0, 1))
    parser.add_argument("--mask", default=5, type=int)
    parser.add_argument("--mark", default=0, type=int)
    parser.add_argument("--steps", default=3, type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    tables = Book(Program(tuple(args.low.split(","))), Program(tuple(args.high.split(","))),
                  args.mark, args.mask)
    name, trace = replay(tables, args.word, bool(args.mode), args.steps, args.backend)
    print(name)
    for event in trace:
        print(event)
