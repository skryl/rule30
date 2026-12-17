"""Replay the free-input Flare entrance on exact Rule 30 cones.

Two live input cells and two cells in the left wall are tested on
every tick. The output detector observes only sites -2 through 1.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from math import lcm

from research.compass_queue.flare.compass_queue_flare import bit, site
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass_queue.flare_switch.compass_queue_flare_switch import PROGRAM, encode, layout, tape
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def install(suffix="", n=0, right="0"):
    """All bits from site(n)+9 on are arbitrary."""
    return Row("000111100"+binary(suffix), site(n), LEFT, right)


def pin_row(pair, suffix="", n=0, right="0"):
    """A separate run from a tenth-tick NOR with arbitrary upper bits."""
    if len(binary(pair)) != 2:
        raise ValueError("expected two pins")
    left = "".join(bit(444-i) for i in range(143))
    return Row(pair+binary(suffix), site(n)+8, left, right)


def advance(states, t, width=16):
    """Both values of the exterior high bit on each ordinary step."""
    edge = int(bit(46+39*t))
    return {(((x << 1) | edge) ^ (x | (x >> 1))) % (1 << width)
            for v in states for x in (v, v+(1 << width))}


def invariant():
    """Reconstruct the width-16 induction independent of the Lean table."""
    words = set(range(120, 1 << 16, 512))
    while True:
        nxt = words
        for t in range(11):
            nxt = advance(nxt, t)
        new = {x for x in nxt if x % 512 != 376}
        if new <= words:
            break
        words |= new
    phases = [words]
    for t in range(11):
        phases.append(advance(phases[-1], t))
    return phases


@dataclass(frozen=True)
class Reading:
    backend: str
    blocked: int
    single_lows: int
    first_pulse: int | None
    first_request: int | None
    first_alarm: int | None


def scan(row, ticks, n=0, backend="auto"):
    """Validate the first contacts visible through the inclusive horizon."""
    if ticks < 0:
        raise ValueError("negative replay duration")
    a = site(n)
    start = min(0, row.start-a)-lcm(143, len(row.left))
    if any(row[a+i] != int(bit(47+i)) for i in range(start, 9)):
        raise ValueError("expected a resting entrance")
    windows = [(t, j, w) for t in range(ticks+1) for j, w in ((-2, 4), (a-6, 17))]
    mode, values = sample(row, windows, backend)
    first = request = alarm = None
    pin_prefix = "".join(bit(47+i+39*10) for i in range(8))
    initial = sum(row[a+i] << i for i in range(16))
    blocked = singles = 0
    for u, (light, word) in enumerate(zip(values[::2], values[1::2], strict=True)):
        if alarm is None and light == "0011":
            alarm = u
        if request is None and u % 11 == 0:
            if word[13:15] == "01":
                request = u
            elif word[13] != word[14]:
                raise AssertionError(("mismatched guard", u, word))
        if first is None:
            if u % 11 == 10 and (u > 10 or initial not in (0x7078, 0xB078, 0xF078)):
                if word[6:14] != pin_prefix or word[14:16] == "00":
                    raise AssertionError(("missed NOR", u, word))
            armed = word[0] == word[3] == "0"
            both = word[15:17] == "00"
            if armed != (u % 11 == 9):
                raise AssertionError(("unexpected phase", u, word))
            if both and armed:
                first = u
            elif both:
                blocked += 1
            elif armed and word[15] != word[16]:
                singles += 1
    expected = tuple(first+d if first is not None and first+d <= ticks else None
                     for d in (2, 31+26*n))
    if (request, alarm) != expected:
        raise AssertionError(("response", first, request, alarm, expected))
    return Reading(mode, blocked, singles, first, request, alarm)


def replay(word, backend="auto"):
    """Check source and first response on the supported Switch inputs."""
    word = binary(word)
    t, wait, n, _ = layout(word)
    m = t//3-1
    if t and (m < 0 or word != tape(m, int(word[0]))):
        raise ValueError("expected length at most one or a Relay input")
    hit = t+wait+3+26*(n+2)
    reading = scan(encode(word), hit+11, backend=backend)
    states = list(PROGRAM.states(word, t+5))
    mark = next((i for i, (p, w) in enumerate(states) if p == 1 and w.startswith("1")), None)
    if mark is None and t and states[t] != states[t+3]:
        raise AssertionError("missing negative cycle")
    if reading.first_alarm != (None if mark is None else hit):
        raise AssertionError(("incorrect verdict", word, mark, reading))
    return reading


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in ("", "0", "1", tape(args.count, 0), tape(args.count, 1)):
        print(repr(word), replay(word, args.backend))
