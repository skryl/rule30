"""Detect a second generated symbol with an eight-cell Rule 30 window."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import body, launch
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quad.lamp.quad_lamp import inverse
from research.general.rule30.rule30 import Program, Row

MARK = "10100001"
HIGH = 0x17B9583
LOW = 6


def program(k):
    if k < 0:
        raise ValueError("expected a nonnegative number of zeros")
    return Program(("1", "1", "0"*k, ""))


def ticks(k):
    return 7058+8192*body(program(k).rules[2])


def rays(b=0):
    z = HIGH ^ (int(b) << 11)
    for _ in range(4096):
        yield z & 3
        z ^= (z >> 1) | (z >> 2)
    if z != HIGH ^ (int(b) << 11):
        raise AssertionError("lost the upper ray period")


@lru_cache(maxsize=2)
def western(k, ray=0):
    """The direct installation always takes the first ray."""
    t = ticks(k)
    start = LOW-32*t-((18-71*t-47) % 143)
    raw = "".join(bit(18+i-LOW) for i in range(start+t, LOW))
    return start, inverse(raw, t, tuple(rays(ray)))


def encode(k, b):
    if b not in (0, 1):
        raise ValueError("expected a single bit")
    start, prefix = western(k)
    data = prefix+f"{HIGH ^ (int(b) << 11):025b}"[::-1]
    return Row(data, start, LEFT)


@dataclass(frozen=True)
class Replay:
    word: str
    commands: tuple
    opening: int
    marker: str
    first: int | None
    backend: str


def launches(k, b):
    p = program(k)
    w = "1"+str(int(b))
    tape = list(p.states(w, 3))
    if tape[-1] != (3, "1"*int(b)+"0"*k):
        raise AssertionError("second generated symbol in the wrong position")
    return tuple((2*(launch(3*i, u)-launch(0, w)), u) for i, (_, u) in enumerate(tape))


def replay(k, b, backend="auto", extra=64):
    if extra < 0:
        raise ValueError("negative extra time")
    row = encode(k, b)
    t = ticks(k)
    z = HIGH ^ (int(b) << 11)
    if row[LOW-t+11] != b or evolve(z, 32) >> 11 != ((z >> 11) ^ 1):
        raise AssertionError("incorrect original tap")
    if evolve(z, 2048) != z ^ 1:
        raise AssertionError("incorrect generated tap")
    commands = launches(k, b)
    if (commands[-1][0] == t) != bool(b):
        raise AssertionError("incorrect comparison schedule")
    windows = ((s, LOW, len(MARK)) for s in range(t+extra+1))
    mode, data = sample(row, windows, backend)
    first = data.index(MARK) if MARK in data else None
    if data[t] != str(int(b))+MARK[1:] or first != (t if b else None):
        raise AssertionError("incorrect alarm trace")
    return Replay("1"+str(int(b)), commands, t, data[t], first, mode)


def early_edit(k, backend="auto"):
    """Change tap 10 at the third command, before the final appendant."""
    t = ticks(k)
    row = encode(k, 1)
    intervention = 6930
    site = LOW-t+intervention
    windows = ((s, LOW, len(MARK)) for s in range(intervention, t+1))
    _, data = sample(row, windows, backend, flip=(intervention, site))
    if MARK in data or data[-1] != "0"+MARK[1:]:
        raise AssertionError("edit failed to veto the immediate detector")
    return intervention, site, data[-1]


def west(k, b, m=0):
    """Prepare an input-dependent strip so both arrivals have the same lower wall."""
    if m < 0 or b not in (0, 1):
        raise ValueError("expected a nonnegative distance and a single bit")
    t = ticks(k)
    n = 3*t+m+1
    start, prefix = western(k, int(b))
    data = prefix+f"{HIGH ^ (int(b) << 11):025b}"[::-1]
    return Row(data, start+13*n, LEFT), LOW+13*n, t+15+26*n


def relay(k, b, m=0, *, diagnostic=False, backend="auto"):
    row, pin, end = west(k, b, m)
    t = ticks(k)
    edit = (t, pin) if diagnostic else None
    windows = ((s, -2, 4) for s in range(end+65))
    mode, data = sample(row, windows, backend, flip=edit)
    first = data.index("0011") if "0011" in data else None
    if first != (end if bool(b) ^ diagnostic else None):
        raise AssertionError("incorrect westward return")
    return mode, b, diagnostic, t, pin, first


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--west", action="store_true")
    args = parser.parse_args()
    for b in (0, 1):
        print(replay(args.k, b, args.backend))
        if args.west:
            for diagnostic in (False, True):
                print(relay(args.k, b, diagnostic=diagnostic, backend=args.backend))
    print("edited", early_edit(args.k, args.backend))


if __name__ == "__main__":
    main()
