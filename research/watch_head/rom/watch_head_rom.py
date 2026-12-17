"""Rule 30 parallel four-entry read-only memory with a moving tag queue."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary

P = 32
WIDTH = 402
SOCKET = 479
OFFSET = 232
WALL = 0x2fb77a7cc8a65642dd61a1f44605791ee01a5b94ff8e886c93cdde2db2c44f450c1ecaebc04c34d2fec0ac749403411daff1fb98c904885c3
BRIDGE = 0x7e41955
CARDS = (
    0x950c1b8e92a18371d2543fb864a183c74543fb877dbbd3e1d7f8fdcc6482442e1df6ef4f36d5e029e6daff1fb98c904885c3,
    0x2fb77a7cc8a65642dd61a18371d250c1e3a2a1fdc32500d0476bc04f375780a79b6af014f36d5e029e6daff1fb98c904885c3,
    0x950c1b8e92a18371d254306e3a4a87f70c9403411dabc04f3757929f0ebc04c34d2fec0ac749403411daff1fb98c904885c3,
    0x2fb77a79b6af014f36d5e029e6daf013cdd5e4a7cc8a65642dd61a1f446057929f0ebc04f36d5e029e6daff1fb98c904885c3,
    0x2fb77a7cc8a65642dd61a1f446057809e6eaf253cdd5e4a7c3af013cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3,
    0x2fb77a79b6af014f36d5e029e6dabc053cdb57929f32299590b758687d11815e4a7c3af013cdd5e4a7c3aff1fb98c904885c3,
    0x2fb77a7cc8a65642dd61a1f446057809e6eaf253e1d7809e6eaf253cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3,
    0x950c1b8e92a18371d254306e3a4a183c74543fb864a18371d250c1ecaebc04c34d2fec0ac749403411daff1fb98c904885c3,
    0x950c1b8e92a18371d150fee192860f1d150fa2302bc94f9914cac85bac343e88c0af014f36d5e029e6daff1fb98c904885c3,
    0x950c1b8e92a18371d2543078e8a87f70c943078e886c93cdd5e47b80696e53fe3a21b24f36d5e029e6daff1fb98c904885c3,
    0x943078e8a87f70c94307b2baf0130d34bfac85bac343fb877dbbd3cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3,
    0x943078e8a87f70c94307b2baf0130d34bfb02b1d250c1ecaebc053cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3,
    0x2fb77a79b6af014f36d5e029e6dabc053cdb5e0261a697f590b758687d11815e4a7c3af013cdd5e4a7c3aff1fb98c904885c3,
    0x943078e8a87f70c9403411daff1fb98c904885c74543fb877dbbd3cdb5780a79b6af014f36d5e029e6daff1fb98c904885c3,
    0x950c1b8e92a18371d254306e3a4a860f1d150fee1df6ef4f3757929f0ebc04c34d2fec0ac749403411daff1fb98c904885c3,
    0x943078e8a87f70c943078e8a87f70c943078e886c93cdd5e4a7c3af013cdd5e4a7c3af013cdd5e4a7c3aff1fb98c904885c3,
)


def bits(n: int, length: int) -> str:
    return f"{n:0{length}b}"[::-1]


TAIL = bits(WALL, 450)
HEADER = bits(BRIDGE, 29) + TAIL


def body(word: str) -> int:
    """An even low digit. The next digit fixes the lookahead correction."""
    n, suffix = 14, ""
    for b in reversed(binary(word)):
        n = 32*n + {"": 26, "0": 6, "1": 10}[suffix] - 2*int(b)
        suffix = b
    return n


def launch(j: int, word: str) -> int:
    if j < 0:
        raise ValueError("negative address")
    return (body(word)+1) << (5*j)


def counts(v: str) -> tuple[int, int]:
    return body(v)-14, body("0"+v)-474


def span(v: str) -> int:
    return 5*(len(v)+2) if v else 0


def cards(program: Program, word: str, mark: int) -> tuple[int, ...]:
    if len(program.rules) != 4 or not 0 <= mark < 4:
        raise ValueError("expected four entries and a mark in 0 through 3")
    columns = max(map(span, program.rules))
    fields = [counts(v) for v in program.rules]
    out = [1 << mark]
    for i in range(columns):
        rows = []
        for v, (fresh, suffix) in zip(program.rules, fields, strict=True):
            rows.append([i < span(v), (fresh >> i) & 1, (suffix >> i) & 1,
                         i < len(v), v[i:i+1] == "1"])
        out.extend(sum(x << j for j, x in enumerate(col)) for col in zip(*rows, strict=True))
    out.append(0)
    out.extend(15 if b == "1" else 1 for b in binary(word))
    out.append(0)
    return tuple(out)


def base(tiles: tuple[int, ...]) -> Row:
    if any(not 0 <= c < 16 for c in tiles):
        raise ValueError("invalid tile code")
    return Row(HEADER + "".join(bits(CARDS[c], WIDTH) for c in tiles), 0, "0", TAIL)


def encode(program: Program, word: str, mark: int = 0, backend: str = "auto") -> Row:
    """Construct the actual finite patch, including the full lower register."""
    src = base(cards(program, word, mark))
    t = P*launch(0, word)+1
    end = len(src.data)+(420*t) % 450
    _, (data,) = sample(src, [(t, -t, 2*t+end)], backend)
    return Row(data, -2*t, "0", TAIL)


def panel(tiles: tuple[int, ...], s: int) -> Row:
    """Construct only nonnegative rays at strobe s, using their exact recurrence."""
    if s < 0:
        raise ValueError("negative strobe")
    src = base(tiles)
    t = (P*s+1) % 30
    end = len(src.data)+(420*t) % 450
    x = int(cone(src, 0, end+2*t)[::-1], 2)
    for _ in range(t):
        x ^= x >> 1 | x >> 2
    return Row(bits(x & ((1 << end)-1), end), 0, "0", TAIL)


def mark_ray(i: int) -> int:
    return SOCKET+WIDTH*i+OFFSET


def decision(x: Row, i: int) -> bool:
    u = mark_ray(i)
    return not (x[u+1] or x[u+2])


def _advance(x: int, depth: int, ticks: int) -> int:
    """Retain [-depth,0]. Rays -1 and 0 always toggle by the socket theorem."""
    tip = 3 << (depth-1)
    for _ in range(ticks):
        x ^= x >> 1 | x >> 2 | tip
    return x


@lru_cache(maxsize=256)
def distance(k: int) -> int:
    """Calibrate the alternating reference on rays through zero."""
    if k < 0:
        raise ValueError("negative tap")
    depth = 64
    while True:
        z = _advance(1 << depth, depth, P << k) & ((1 << depth)-1)
        if z:
            return depth+1-z.bit_length()
        depth *= 2


@dataclass(frozen=True)
class Output:
    head: str
    marked: bool
    payload: str
    fresh: int
    suffix: int


@dataclass(frozen=True)
class Event:
    tick: int
    address: int
    output: Output
    popped: int
    slot: int | None
    terminal: int | None
    returns: int
    end: int


class Reader:
    """An external reader, with no access to the source program or tape.

    Read the actual moving cells at each launch. Cache a finite band and
    restart comparisons at each event. The replay width limits only this
    implementation. It is absent from the mathematical event relation.
    """

    def __init__(self, row: Row, width: int = 128):
        if width < 4 or row.right != TAIL:
            raise ValueError("expected an installed deck and a positive lower width")
        self.row = row
        self.width = width
        self.high = row.start+len(row.data)
        if self.high < SOCKET:
            raise ValueError("incomplete socket")
        self.tick = 0
        self.lower = [int(cone(row, -width, 1)[::-1], 2)]
        self.samples = {}
        self.upper = []
        x = int(cone(row, 0, self.high+60)[::-1], 2)
        for _ in range(30):
            self.upper.append(x)
            x ^= x >> 1 | x >> 2

    def window(self, t: int, j: int, size: int = 1) -> str:
        if j < -self.width or size < 1 or j+size > self.high:
            raise ValueError("outside the replay strip")
        if j < 0:
            if t % P or j+size > 1:
                raise ValueError("expected a lower band at a strobe")
            while len(self.lower) <= t // P:
                self.lower.append(_advance(self.lower[-1], self.width, P))
            x = self.lower[t // P] >> (self.width+j)
        else:
            x = self.upper[t % 30] >> j
        out = bits(x & ((1 << size)-1), size)
        self.samples[t, j, size] = out
        return out

    def gate(self, t: int, i: int) -> bool:
        j = mark_ray(i)
        raw = self.window(t, j, 3)
        held = raw[0] == self.window(t+1, j)
        if held != (raw[1:] == "00"):
            raise AssertionError((t, i, "hold mismatch"))
        return held

    def issue(self, t: int) -> Output:
        stop, zero, one = (int(self.window(t, j)) for j in (12, 14, 202))
        if stop+zero+one != 1:
            raise AssertionError(("invalid launch", t))
        marker = self.gate(t, 0)
        data = ""
        i = fresh = suffix = 0
        while self.gate(t, 1+5*i):
            fresh |= self.gate(t, 2+5*i) << i
            suffix |= self.gate(t, 3+5*i) << i
            present = self.gate(t, 4+5*i)
            value = self.gate(t, 5+5*i)
            if present:
                data += str(int(value))
            i += 1
        return Output("" if stop else str(one), marker, data, fresh, suffix)

    def band(self, t: int, j: int) -> str:
        d = distance(5*j)
        return self.window(t, 1-d, d-2)

    def wait(self, t: int, j: int, target: str | None = None) -> int:
        if target is None:
            target = "0"*(distance(5*j)-3)+"1"
        while True:
            t += P
            if self.band(t, j) == target:
                return t

    def address(self, t: int) -> int:
        j = 0
        while self.window(t, -distance(5*j)) == "0":
            j += 1
        if self.band(t, j) != "0"*(distance(5*j)-3)+"1":
            raise AssertionError(("invalid address", t, j))
        return j

    def observe(self) -> Event:
        t = self.tick
        cmd = self.issue(t)
        j = self.address(t)
        if not cmd.head:
            return Event(t, j, cmd, t, None, None, 0, t)
        start = end = self.wait(t, j+1)
        slot = terminal = None
        n = 0
        if cmd.fresh:
            if self.window(start, 12) == "1":
                slot, n = self.address(start), cmd.fresh
            else:
                slot = j+1
                while True:
                    terminal = self.wait(start, slot+1)
                    if self.window(terminal, 12) == "1":
                        break
                    slot += 1
                n = cmd.suffix
            saved = self.band(start, slot)
            for _ in range(n):
                end = self.wait(end, slot, saved)
            if terminal is not None and terminal > end:
                raise AssertionError("terminal hit too late")
        self.tick = end
        return Event(t, j, cmd, start, slot, terminal, n, end)

    def verify(self, backend: str = "auto", chunk: int = 16384) -> str:
        """Replay all taps and holds using complete physical light cones."""
        if not self.samples or chunk < 1:
            raise ValueError("record samples and supply a positive chunk size")
        row, t, i = self.row, 0, 0
        keys = sorted(self.samples)
        while i < len(keys):
            stop = min(t+chunk, keys[-1][0])
            batch = []
            start = i
            while i < len(keys) and keys[i][0] <= stop:
                u, j, size = keys[i]
                batch.append((u-t, u-t+j, size))
                i += 1
            batch.append((stop-t, stop-t-self.width, self.width+self.high+450))
            used, raw = sample(row, batch, backend)
            for key, data in zip(keys[start:i], raw[:-1], strict=True):
                if self.samples[key] != data:
                    raise AssertionError(("physical sample mismatch", key))
            row = Row(raw[-1][:-450], -self.width, "0", raw[-1][-450:])
            t = stop
        return used


def replay(program: Program, word: str, mark: int = 0, steps: int = 1,
           backend: str = "auto") -> tuple[str, list[Event]]:
    if steps < 1:
        raise ValueError("need at least one event")
    reader = Reader(encode(program, word, mark, backend))
    events = []
    initial = launch(0, word)
    for j, (phase, data) in enumerate(program.states(word, steps-1)):
        event = reader.observe()
        picked = program.rules[phase] if data.startswith("1") else ""
        expected = Output(data[:1], phase == mark and data.startswith("1"),
                          picked, *counts(picked))
        if (event.address, event.output) != (j, expected):
            raise AssertionError(("program mismatch", j, event, expected))
        if event.tick != P*(launch(j, data)-initial):
            raise AssertionError(("wrong launch", event))
        if data:
            pop = P*(launch(j+1, data[1:])-initial)
            end = P*(launch(j+1, data[1:]+picked)-initial)
            if (event.popped, event.end) != (pop, end):
                raise AssertionError(("wrong transition", event, pop, end))
        events.append(event)
    return reader.verify(backend), events


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,,,", help="four comma-separated binary words")
    parser.add_argument("--word", default="1")
    parser.add_argument("--mark", default=0, type=int)
    parser.add_argument("--steps", default=3, type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, trace = replay(Program(tuple(args.rules.split(","))), args.word, args.mark,
                         args.steps, args.backend)
    print(name)
    for e in trace:
        print(e)
