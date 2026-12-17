"""Recurring Rule 30 tap writes and a streaming timing rule for a moving queue."""

from __future__ import annotations

from research import REPO_ROOT
import argparse
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from itertools import islice
import json
from pathlib import Path

from research.general.counter.fanout import Code
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.emitter.watch_head_emitter import Book, place
from research.watch_head.rom import watch_head_rom as rom


@lru_cache(maxsize=None)
def clock(n: int) -> Code:
    """Use the finite moving clocks saved by the project's native search."""
    data = json.loads((REPO_ROOT / "results/clocks.json").read_text())
    clocks = data["clocks"][:n]
    if n < 1 or len(clocks) != n or any(c["site"] is None for c in clocks):
        raise ValueError("the saved replay clocks cover one through five active bits")
    return Code(clocks)


def store(mode: bool, word: str) -> str:
    return str(int(not mode)) + "".join("1"+b for b in binary(word))+"0"


def gap(n: int) -> int:
    return 1 << max(n+1, (clock(n).width+4).bit_length())


def lower(z: str) -> tuple[int, int]:
    """Pack rays -D through 0 with the socket's initial 1 at ray 0."""
    c = clock(len(binary(z)))
    d = gap(len(z))
    before = c.order[c.phase[z]-1]
    return d, c.seeds[before] | (1 << c.width) | (5 << (d-2))


def seed(book: Book, z: str) -> Row:
    d, bits = lower(z)
    upper = rom.base(book.deck(""))
    return Row(rom.bits(bits & ((1 << d)-1), d)+upper.data, -d, "0", upper.right)


def key(z: str, signal: bool) -> bool:
    """Prediction for comparison with a measured selector, never used by Reader."""
    c = clock(len(binary(z)))
    return c.order[(c.phase[z]+int(signal)+1) % c.period][-1] == "1"


def program(book: Book, z: str) -> Program:
    tables = (book.low, book.high)
    return Program(tuple(tables[key(z, bool(book.mask >> i & 1))].rules[i] for i in range(4)))


@lru_cache(maxsize=None)
def period(z: str, power_limit: int = 21) -> int:
    """Replay budget only. The formal return bound grows with the full gap."""
    d, x = lower(z)
    x <<= 4
    for e in range(5, power_limit+1, 4):
        if 1 << e >= d and rom._advance(x, d+4, 1 << e) == x:
            return 1 << e
    raise ValueError(f"return exceeds replay budget 2^{power_limit}")


def encode(book: Book, z: str, word: str, backend: str = "auto") -> Row:
    """Construct the unmodified finite patch from the seed's full light cone."""
    source = seed(book, z)
    age = period(z)*rom.launch(0, word)+1
    start = source.start-2*age
    end = source.start+len(source.data)+(420*age) % 450
    _, (data,) = sample(source, [(age, start+age, end-start)], backend)
    return Row(data, start, "0", rom.TAIL)


def recover(series: str) -> str:
    """Decode the active word using the highest tap and its zero guard.

    Time is the low-to-high bit index in each cyclic column. Step in
    decreasing spatial order, reconstructing one whole column per step.
    """
    n = len(binary(series)).bit_length()
    if not n or len(series) != 1 << (n-1):
        raise ValueError("need a positive power-of-two sample length")
    c = clock(n)
    low = int(series[::-1], 2)
    x = low | ((low ^ ((1 << len(series))-1)) << len(series))
    guard = 0
    out = []
    for j in range(c.taps[-1], c.taps[0]-1, -1):
        if j == c.taps[-1-len(out)]:
            out.append(str(x & 1))
        later = (x >> 1) | ((x & 1) << (c.period-1))
        x, guard = guard, later ^ (x | guard)
    return "".join(reversed(out))


def trace(z: str, backend: str = "auto") -> str:
    """Compare one native left-moving history against all active bits."""
    c = clock(len(binary(z)))
    d, raw = lower(z)
    src = Row(rom.bits(raw, d+1), -d)
    times = range(1, 2+c.period//2)
    _, rows = sample(src, [(t, -d-t+c.taps[-1]-2, 3) for t in times], backend)
    actions = ""
    for old, new in zip(rows, rows[1:]):
        control = str(int(old[0]) ^ int(new[2]))
        if old[1] != "0" or old[2] != control:
            raise AssertionError(("local write failed", old, new))
        actions += control
    if recover(actions) != z:
        raise AssertionError(("serial read failed", actions, z))
    return actions


def rewrite(width: str, fresh: str, suffix: str) -> str:
    """Stream low bits first. Only nine unread width bits need buffering."""
    remaining = iter(binary(width))
    out = []
    for _ in range(2):
        for b in remaining:
            out.append("0")
            if b == "1":
                break
        else:
            raise ValueError("missing second one")
    out[-1] = "1"
    for b in islice(remaining, 4):
        out.append("1" if b == "0" else "0")
    ahead = deque(islice(remaining, 9), maxlen=9)
    if len(ahead) == 4:
        return "".join(out)+binary(fresh)
    if len(ahead) < 9:
        raise ValueError("missing terminal")
    for b in remaining:
        out.append("0")
        ahead.append(b)
    return "".join(out)+binary(suffix)


@dataclass(frozen=True)
class Event:
    tick: int
    half_width: int
    head: str
    marked: bool
    pulse: bool
    bank: bool
    payload: str
    delay: str

    @property
    def end(self) -> int:
        return self.tick+(int(self.delay[::-1], 2) if self.head else 0)


class Reader(rom.Reader):
    """Read the installed patch with no active word, strobe, table or source input."""

    def __init__(self, row: Row):
        if row.left != "0" or "1" not in row.data:
            raise ValueError("finite left support with a visible edge is required")
        self.edge = row.start+row.data.index("1")
        self.pointer = next((j for j in range(-5, self.edge-1, -1) if row[j]), None)
        if self.pointer is None:
            raise ValueError("missing sentinel")
        super().__init__(row, 7-self.pointer)
        self.near_time = 0
        self.raw = self.lower[0]
        self.front: dict[int, tuple[int, str]] = {}

    def window(self, t: int, j: int, size: int = 1) -> str:
        if j >= 0:
            return super().window(t, j, size)
        if j < -self.width or j+size > 1 or size < 1 or t < self.near_time:
            raise ValueError("near taps must be read in temporal order")
        self.raw = rom._advance(self.raw, self.width, t-self.near_time)
        self.near_time = t
        x = self.raw >> (self.width+j)
        out = rom.bits(x & ((1 << size)-1), size)
        self.samples[t, j, size] = out
        return out

    def observe(self) -> Event:
        t = self.tick
        # The left edge recedes two rays per tick.
        width = (-self.edge-2)//2+t
        pointer = next(j for j in range(-5, -self.width-1, -1) if self.window(t, j) == "1")
        stop, zero, one = (self.window(t, j) == "1" for j in (12, 14, 202))
        if stop+zero+one != 1:
            raise AssertionError(("unrecognized head", t))
        pulse = self.gate(t, 0)
        hit = next(k for k in (0, 1) if any(self.window(t+k, j) == "1"
                                             for j in (0, 712, 713)))
        if hit != int(pulse):
            raise AssertionError(("wrong first hit", t))
        selector = []
        # The isolated padding bit gives the origin of the restored near copy.
        # It is used only to check the simultaneous remote writes.
        depth = 2*(width & -width)
        top = pointer+depth-1
        for k in range(3):
            u = pointer-3-2*k
            tap = self.window(t+k, u, 1)
            self.front[t+k] = top, tap
            selector.append(tap)
            if k and tap != str(int(prev[0]) ^ int(prev[2])):
                raise AssertionError(("broken handoff", t, k))
            if k < 2:
                prev = self.window(t+k, u-2, 3)
                if prev[1] != "0":
                    raise AssertionError(("broken guard", t, k))
        bank = selector[hit+1] == "1"

        def out(i: int) -> bool:
            return self.gate(t, place(bank, i))

        marked = out(0)
        data = fresh = suffix = ""
        while out(1+5*len(fresh)):
            i = len(fresh)
            fresh += str(int(out(2+5*i)))
            suffix += str(int(out(3+5*i)))
            if out(4+5*i):
                data += str(int(out(5+5*i)))
        delay = "" if stop else rewrite(f"{width:b}"[::-1], fresh, suffix)
        event = Event(t, width, "" if stop else str(int(one)), marked, pulse, bank, data, delay)
        self.tick = event.end
        return event

    def verify(self, backend: str = "auto", chunk: int = 16384) -> str:
        """Exact native cones at both ends, with no observation of the middle."""
        used = super().verify(backend, chunk)
        top = max(i for i, _ in self.front.values())
        row = Row(cone(self.row, self.edge, self.edge+top+1))
        t = k = 0
        keys = sorted(self.front)
        while k < len(keys):
            stop = min(t+chunk, keys[-1])
            start, windows = k, []
            while k < len(keys) and keys[k] <= stop:
                u = keys[k]-t
                windows.append((u, self.front[keys[k]][0]-u, 1))
                k += 1
            windows.append((stop-t, t-stop, top+1))
            _, raw = sample(row, windows, backend)
            for tick, bits in zip(keys[start:k], raw[:-1], strict=True):
                if bits != self.front[tick][1]:
                    raise AssertionError(("remote tap mismatch", tick, bits))
            row, t = Row(raw[-1]), stop
        return used


def replay(book: Book, z: str, word: str, steps: int, backend: str = "auto") -> tuple[str, list[Event]]:
    if steps < 1:
        raise ValueError("need at least one observation")
    reader = Reader(encode(book, z, binary(word), backend))
    events = []
    source = program(book, z)
    q, rank = period(z), rom.launch(0, word)
    for j, (phase, tape) in enumerate(source.states(word, steps-1)):
        event = reader.observe()
        high = tape.startswith("1")
        expected = (tape[:1], high and phase == book.mark, high and bool(book.mask >> phase & 1))
        if (event.head, event.marked, event.pulse) != expected:
            raise AssertionError(("head mismatch", j, event, tape))
        data = source.rules[phase] if high else ""
        if event.bank != key(z, event.pulse) or event.payload != data:
            raise AssertionError(("program mismatch", j, event, data))
        if event.tick != q*(rom.launch(j, tape)-rank):
            raise AssertionError(("bad entry", j, event))
        if tape and event.end != q*(rom.launch(j+1, tape[1:]+data)-rank):
            raise AssertionError(("bad transition", j, event))
        events.append(event)
    return reader.verify(backend), events


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", default="00")
    parser.add_argument("--word", default="1")
    parser.add_argument("--low", default=",,,")
    parser.add_argument("--high", default="1,,,")
    parser.add_argument("--mask", type=int, default=5)
    parser.add_argument("--mark", type=int, default=0)
    parser.add_argument("--steps", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--trace-only", action="store_true")
    args = parser.parse_args()
    history = trace(args.tag, args.backend)
    print(f"Highest tap decisions {history} recover {recover(history)}")
    if not args.trace_only:
        tables = Book(Program(tuple(args.low.split(","))), Program(tuple(args.high.split(","))),
                      args.mark, args.mask)
        name, events = replay(tables, args.tag, args.word, args.steps, args.backend)
        print(f"Native check {name}, strobe {period(args.tag)}")
        for e in events:
            print(f"tick {e.tick}, head {e.head or 'empty'}, mask signal {int(e.pulse)}, "
                  f"bank {int(e.bank)}, payload {e.payload or 'empty'}, next {e.end}")
