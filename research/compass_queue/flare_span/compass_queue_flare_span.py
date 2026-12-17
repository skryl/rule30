"""A 28-cell Queue patch returns a generated mark over a periodic wall."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.forward_loom.switch import forward_loom_switch as switch
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, Row

PROGRAM = Program(("1", "", ""))
CONTACT = 786
PACKET = 7633
SHIFT = 143*206*9
DEADLINE = PACKET+26*206*99


def fuel(b):
    if b not in (0, 1):
        raise ValueError("expected one bit")
    return 0xD936C78 ^ (int(b) << 21)


def encode(n, b):
    if n < 0:
        raise ValueError("expected a nonnegative station index")
    return Row(f"{fuel(b):028b}"[::-1], 9+13*n, LEFT)


def launches(b):
    fuel(b)
    word = str(int(b))+"1"
    return tuple((2*(launch(3*i, u)-launch(0, word)), u)
                 for i, (_, u) in enumerate(PROGRAM.states(word, 2)))


def intervention(a, b, edit):
    if edit and not b:
        raise ValueError("the generated head is present only on input 11")
    return (CONTACT, a+796) if edit else None


@dataclass(frozen=True)
class Replay:
    word: str
    commands: tuple
    pin: int | None
    edited: bool
    through: int
    first: int | None
    backend: str


def replay(n, b, *, edit=False, backend="auto"):
    x = encode(n, b)
    a = x.start
    z = fuel(b)
    if (x[a+21] != b or evolve(z, 1) >> 27 != 1 or
            (evolve(z, 2) ^ z) >> 26 or (evolve(z, 4) ^ z) >> 21 != 1):
        raise AssertionError("clock, program or original input")
    times = launches(b)
    if b:
        _, (head,) = sample(x, [(CONTACT, a+796, 1)], backend)
        if (times[-1] != (CONTACT, "1") or head != "0" or
                (evolve(z, 256) ^ z) >> 10 != 1):
            raise AssertionError("missing generated symbol")
    through = 9710+26*n
    mode, hit = first(x, "0011", through, backend, site=-2,
                      flip=intervention(a, b, edit))
    expected = (9709 if edit else 7597)+26*n if b else None
    if hit != expected:
        raise AssertionError(("arrival", hit, expected))
    return Replay(times[0][1], times, a+796 if b else None, edit, through, hit, mode)


def packet(b, *, edit=False, backend="auto"):
    """The three ordinary or diagnostic arrivals at the common receiver."""
    x = encode(2, b)
    _, (raw,) = sample(x, [(PACKET, 8, 10)], backend, flip=intervention(x.start, b, edit))
    value = int(raw[::-1], 2)
    if value != (49 if b and not edit else 429):
        raise AssertionError(("bad receiver packet", value))
    return value


@lru_cache(maxsize=1)
def strip(extra):
    """Prepare the part of the optional common receiver in the detector cone."""
    if extra < 16:
        raise ValueError("include the positive arrival")
    coast = 206*99
    raw = switch.invert(switch.plate(124-39*coast, 39*coast), PACKET)
    raw += switch.plate(124-40*PACKET, PACKET)
    if len(raw) != DEADLINE+SHIFT:
        raise AssertionError("incorrect alignment")
    return switch.west(DEADLINE, 10+extra)+raw


def prepared(b, *, edit=False, backend="auto", extra=48):
    """Bounded replay of the optional prepared receiver with no register operations."""
    x = encode(2, b)
    flip = intervention(x.start+SHIFT, b, edit)
    lower = strip(extra)
    start = 8+SHIFT-len(lower)
    phase = 116-39*DEADLINE+start
    raw = lower+f"{0x1CDCCA4:027b}"[::-1]+x.data
    row = Row(raw, start, switch.plate(phase-143, 143)[::-1])
    mode, hit = first(row, "0011", DEADLINE+extra, backend, site=-2, flip=flip)
    expected = DEADLINE+16 if b and not edit else None
    if hit != expected:
        raise AssertionError(("receiver", hit, expected))
    return mode, hit


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--station", type=int, default=0)
    p.add_argument("--backend", default="auto")
    p.add_argument("--prepared", action="store_true")
    args = p.parse_args()
    for value, change in ((0, False), (1, False), (1, True)):
        opts = {"edit": change, "backend": args.backend}
        print(replay(args.station, value, **opts), "packet", packet(value, **opts), flush=True)
        if args.prepared:
            print("receiver", prepared(value, **opts), flush=True)
