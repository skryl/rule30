"""Replay the regenerated admission in the final 19 ticks of a Wheel turn."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom.intake.forward_loom_intake import (
    COMMANDS, DEFAULT_TAIL, PACKETS, ROUTED, _dense, _under, _word,
)
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

GUIDE = 0x38B5A
WORDS = (0xB06BC, 0x3F06BC)
PORT = 16856
ARRIVAL = 8
PERIOD = 206750


@lru_cache(maxsize=16)
def western(tail, backend):
    """Independent of both live bits. The next ten commands are the Ivy entry."""
    tape = _dense(COMMANDS, binary(tail), backend)
    bars = tuple((0x3998EC >> (2*t)) & 3 for t in range(11))
    lead = tuple(_evolve(GUIDE, t) & 3 for t in range(8))
    ready = _under(tape, 11, bars, backend)
    return _under(ready, ARRIVAL, lead, backend), ready, tape


def install(old, item, extension="00", tail=DEFAULT_TAIL, backend="auto"):
    if old not in (0, 1) or item not in (0, 1) or len(binary(extension)) < 2:
        raise ValueError("expected two data bits and at least two extension bits")
    lower = western(tail, backend)[0]
    encoded = PACKETS[(2*old+item) ^ 2]
    return Row(lower+_word(GUIDE, 30)+_word(encoded, 8)+extension, PORT-19-len(lower))


@dataclass(frozen=True)
class Result:
    backend: str
    old: int
    active_low: int
    stored: str
    routed: str
    if_changed: str | None


def replay(old, item, backend="auto", *, extension="00", tail=DEFAULT_TAIL, controls=False):
    x = install(old, item, extension, tail, backend)
    _, ready, tape = western(tail, backend)
    windows = [
        (ARRIVAL, PORT-11-len(ready), len(ready)+24),
        (19, PORT-len(tape), len(tape)+8),
        (149, PORT-60-len(tail), len(tail)+8),
    ]
    name, (gate, packet, routed) = sample(x, windows, backend)
    assert gate == ready+_word(WORDS[old], 23)+str(item ^ 1)

    def check(bit, word, after):
        slot = 2*old+bit
        assert word == tape+_word(PACKETS[slot], 8)
        assert after == tail+_word(ROUTED[slot], 8)
        return word[-4]+word[-1]

    stored = check(item, packet, routed)
    changed = None
    if controls:
        _, (alternate, result) = sample(x, windows[1:], backend, flip=(ARRIVAL, PORT+12))
        changed = check(item ^ 1, alternate, result)
    return Result(name, int(gate[-6]), int(gate[-1]), stored, routed[-8:], changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--tail", default=DEFAULT_TAIL)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--extension", default="00")
    args = parser.parse_args()
    for q in (0, 1):
        for b in (0, 1):
            print("Old", q, "item", b, replay(q, b, args.backend, tail=args.tail,
                  controls=args.controls, extension=args.extension))
