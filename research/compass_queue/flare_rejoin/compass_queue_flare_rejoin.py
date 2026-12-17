"""First generated words 10 and 00 after two ordinary Queue writes.

The raw table is (1,0,0,empty), mark 3. Each input uses a programmed
inverse strip. The two full rows are compared at different elapsed
times, at the same absolute location. Only the four sites -2..1 are
used by the alarm. Optional single-cell edits are diagnostics.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, launch
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quad.lamp.quad_lamp import inverse
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("1", "0", "0", ""))
ORIGIN = 0x1C4680F
KEY = f"{9937:017b}"[::-1]
INPUT = ("011", "101")


@dataclass(frozen=True)
class Layout:
    opening: int
    pin: int
    start: int
    top: int
    positive_alarm: int

    @property
    def addr(self):
        return self.pin-17


def layout(word, extra=0):
    binary(word)
    if extra < 0:
        raise ValueError("negative extra distance")
    age = launch(0, word)
    steps = 512-launch(0, word[:3])
    if len(word) >= 3:
        written = "".join(s for s, b in zip(PROGRAM.rules, word[:3]) if b == "1")
        steps += body(written) << (3*len(word))
    t = 2*steps
    station = 26061+extra+2*max(0, t-39090)
    pin = 29+13*station
    start = 2-(37+(2-(pin-17))-39*t-47) % 143
    return Layout(t, pin, start, evolve(ORIGIN, 2*(age % 2048)),
                  t+3+26*(station+2))


def lower(g, start):
    """Moving-frame destination with no use of the sampled bit."""
    return "".join(bit(37+i-g.addr) for i in range(start, g.addr))+KEY


def encode(g):
    high = g.top
    pairs = []
    for _ in range(g.opening):
        pairs.append(high & 3)
        high = evolve(high, 1)
    data = inverse(lower(g, g.start+g.opening), g.opening, pairs)
    return Row(data+f"{g.top:025b}"[::-1], g.start, LEFT)


def contact(b):
    return (0x1C4682E+b) << 17 | 9937


def check_clocks():
    """Verify the complete retained rays and both modified continuations."""
    zero, one = (contact(b) for b in range(2))
    if evolve(zero >> 3, 2048) != one >> 3:
        raise AssertionError("the two parse bands disagree")
    for b in range(2):
        w = INPUT[b]
        g = layout(w)
        if evolve(g.top, g.opening) != contact(b) >> 17:
            raise AssertionError("incorrect physical ray")
        if evolve(g.top, 1) >> 24 != 1 or evolve(g.top, 2048) != g.top ^ 1:
            raise AssertionError("raw header or address 10 missing")
        y = contact(b) >> 2
        if evolve(y, 2 << 18) != y ^ 1:
            raise AssertionError("address 18 missing")
        for a in range(2):
            ref = layout(INPUT[a])
            dt = 2*(launch(9, str(b)+"0")-launch(0, INPUT[a]))
            for tick in (0, 2*(1536-1024*b), 2*(13824-1024*b)):
                if evolve(g.top, g.opening+tick) != evolve(ref.top, dt+tick):
                    raise AssertionError("continuation mismatch")
    if evolve(zero >> 3, 3072) != evolve(one >> 3, 1024):
        raise AssertionError("incorrect rejoin")


@dataclass(frozen=True)
class Result:
    backend: str
    word: str
    opening: int
    pin: int
    generated: str
    diagnostic: bool
    first: int | None


def replay(b, *, extra=0, backend="auto", diagnostic=False):
    word = INPUT[b]
    g = layout(word, extra)
    row = encode(g)
    t = g.opening
    stairs = list(PROGRAM.states(word, 5))
    commands = [2*(launch(3*i, v)-launch(0, word)) for i, (_, v) in enumerate(stairs)]
    if commands[3] != t or stairs[3] != (3, str(b)+"0"):
        raise AssertionError("incorrect source steps")
    first_site = g.start-t
    width = g.pin+25-first_site
    checks = [(u, g.pin-t+u, 25) for u in commands[:3]]
    checks.append((t, first_site, width))
    active = b ^ diagnostic
    after = 2*(1536-1024*active)
    checks.extend((t+u, g.pin-14+u, 39) for u in (after, after+24576))
    flip = (t, g.pin) if diagnostic else None
    _, values = sample(row, checks, backend, flip=flip)
    for i, u in enumerate(commands[:3]):
        if int(values[i][::-1], 2) != evolve(g.top, u):
            raise AssertionError("earlier ray mismatch")
    expected = lower(g, first_site)+f"{contact(b) >> 17:025b}"[::-1]
    if values[3] != expected:
        raise AssertionError("incorrect arrival row")
    for u, s in zip((after, after+24576), values[4:], strict=True):
        if int(s[::-1], 2) != evolve(contact(active) >> 3, u):
            raise AssertionError("incorrect generated continuation")
    horizon = g.positive_alarm+1
    mode, data = sample(row, ((u, -2, 4) for u in range(horizon)), backend, flip=flip)
    first = data.index("0011") if "0011" in data else None
    if first != (g.positive_alarm if active else None):
        raise AssertionError(("incorrect alarm", first))
    return Result(mode, word, t, g.pin, stairs[3][1], diagnostic, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    check_clocks()
    for edit in range(1+int(args.diagnostic)):
        for b in range(2):
            print(replay(b, backend=args.backend, diagnostic=bool(edit)), flush=True)
