"""Repeated three-way Rule 30 tests with a physically reused carry.

Each block is data/predicate. For example 11/001 10/001 asks twice for
a sum of at least two. The second block adds its data to the first answer.
Only lengths and truth tables determine the hardware and sample sites.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_guard import GUARDS
from research.bobbin.relay.bobbin_relay_rail_twin_race import MINUS, PLUS, PULSE, _Compiler
from research.general.grid_revisit.grid_revisit_clock_rail_restart import KEEP
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade import CLOCK, PLATE, _trit
from research.watch_head.feed.watch_head_feed import _inverse


@dataclass(frozen=True)
class Stage:
    start: int
    ray: int
    entered: int
    port: int
    end: int
    stop: int

    @property
    def pin(self):
        """Absolute time and site of the generated wire before polarity selection."""
        return self.entered+103, self.entered+103-self.port-136

    def probes(self):
        j, p = self.entered, self.port
        return [(j, j-p+1, 1), (j+97, j+97-p-127, 2), (*self.pin, 1),
                (j+603, j+603-p-869, 1), (self.end, self.end-self.stop+1, 1)]


def _spacers(t):
    return (t+119)//120+1


def schedule(lengths):
    t, n = 4, 22
    for m in lengths:
        if m < 0:
            raise ValueError("negative block length")
        j, p = t+495*m, n+713*m
        r = _spacers(j+737)
        end, stop = j+737+495*r, p+1064+713*r
        yield Stage(t, n, j, p, end, stop)
        t, n = end, stop


@lru_cache(maxsize=30)
def _tile(phase, b):
    c = _Compiler()
    c.append(0, 0, PULSE[:phase])
    c.append(PLUS if b == "1" else MINUS, 713, "")
    return f"{c.word:0713b}"


@lru_cache(maxsize=16)
def _bundle(j, f):
    invert = f.count("1") >= 2
    op = next((k+1 for k, b in enumerate(f) if int(b) != invert), 0)
    c = _Compiler()
    c.append(0, 0, PULSE*(j//15)+PULSE[:j % 15])
    c.append(PLATE[0], 89, CLOCK[::-1]*4)
    c.append(0x4EB3A96D38, 39, "2202021201212212121212121222212001212"[::-1])
    c.append(181+op, 9, "121222"[::-1])
    c.append(0x6DEE0 if invert else KEEP, 19, PULSE[:4])
    c.append(MINUS, 713, PULSE*33)
    c.append(GUARDS[0], 195, PULSE*9)
    assert (c.width, c.depth) == (1064, j+737)
    # _Compiler stores the reverse history, early times in high bits.
    # preload_fast wants chronological pairs with the near ray in bit 0.
    opened, hot = (f"{v:0{c.depth}b}" for v in c.planes)
    drive = tuple(1 if b == "1" else 2*int(a) for a, b in zip(opened, hot))
    pad = _inverse(f"{MINUS:0713b}"*_spacers(c.depth), c.depth, drive)
    return pad+f"{c.word:01064b}"


def install(code):
    """Return a single finite initial patch and a data-independent schedule."""
    code = tuple(code)
    stages = tuple(schedule(len(w) for w, _ in code))
    parts = [f"{KEEP:019b}000"]
    for (w, f), h in zip(code, stages):
        if len(f) != 3 or set(w+f)-set("01"):
            raise ValueError("expected binary data and three truth-table bits")
        parts.extend(_tile(h.start % 15, b) for b in w)
        parts.append(_bundle(h.entered, f))
    data = "".join(reversed(parts))
    assert len(data) == (stages[-1].stop if stages else 22)
    return Row(data, 1-len(data), "0", "0"), stages


@dataclass(frozen=True)
class Reading:
    nonzero: int
    trit: int
    pin: int
    negative: int
    carry: int


def replay(code, backend="auto", flip=None):
    """The optional stage index toggles one generated bit after sampling it."""
    row, stages = install(code)
    edit = None
    if flip is not None:
        if not 0 <= flip < len(stages):
            raise ValueError("unknown stage to edit")
        edit = stages[flip].pin
    probes = [(4, 4-21, 1)]
    for h in stages:
        probes.extend(h.probes())
    engine, cells = sample(row, probes, backend, flip=edit)
    readings = []
    for k in range(1, len(cells), 5):
        z, pair, pin, neg, carry = cells[k:k+5]
        readings.append(Reading(int(z), int(_trit(pair)), int(pin), int(neg), int(carry)))
    return engine, tuple(readings), int(cells[-1])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("blocks", nargs="*", metavar="DATA/TABLE")
    p.add_argument("--flip", type=int, help="toggle the generated pin of this stage (zero-based)")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    code = [tuple(b.split("/")) for b in args.blocks]
    if any(len(b) != 2 for b in code):
        p.error("use DATA/TABLE")
    engine, readings, answer = replay(code, args.backend, args.flip)
    for i, (s, z) in enumerate(zip(schedule(len(w) for w, _ in code), readings)):
        print(i, "pin at", s.pin, "carry at", (s.end, s.end-s.stop+1), z)
    print(engine, "answer", answer, "edited stage", args.flip)


if __name__ == "__main__":
    main()
