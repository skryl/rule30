"""A stationary Rule 30 alarm compares the populations of two binary fields."""
from argparse import ArgumentParser
from functools import lru_cache
from subprocess import run
from typing import NamedTuple

from research.compass_bell_seven_sound.rivet_pin.compass_bell_aperture_seven_sound_rivet_pin import (
    WEST, WORD, base, first, shift,
)
from research.hidden_tile.overview.hidden_tile import _BACK
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK, HEADER, PIN
from research.general.orbits.orbits import cone, first as detect
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS

# Each Balance block consists of ten identical 828-ray packets.
PACKETS = tuple(x[:828] for x in BLOCKS)
BEAD = "100000"
GAP = "001000"
STOP = "000010"
PAD = "000000"
PROGRAM = Program(("", "", GAP, "", "0", "", BEAD, "", GAP, "", STOP, ""))


def source(u, v):
    def field(word):
        return "".join(PAD + (BEAD if d == "1" else PAD) for d in binary(word))
    return field(u) + PAD + GAP + field(v) + PAD + STOP


def stages(u, v):
    """Pass boundaries of the ordinary 12-phase program, independent of Rule 30."""
    q = source(u, v)
    index = phase = 0
    for _ in range(len(u) + len(v) + 4):
        yield index, phase, q
        if not q:
            return
        for _ in range(len(q)):
            q = q[1:] + (PROGRAM.rules[phase] if q[0] == "1" else "")
            phase = (phase + 1) % 12
            index += 1


def inputs(u, v, *, grid=False):
    """No preliminary population count. In linear mode require ones(u) >= ones(v)."""
    binary(u)
    binary(v)
    if grid:
        def cross(a, b):
            return "".join(str(int(x == y == "1")) for x in a for y in b)
        mixed = "".join("1" if d == "0" else "0" for d in cross(u, v))
        return cross(u, u) + 2*mixed + cross(v, v), 2*len(u)*len(v)
    return u + "".join("1" if d == "0" else "0" for d in v), len(v)


def due(length, k):
    if not 0 <= k <= length:
        raise ValueError("threshold out of range")
    return 77 + 714*length + 17*k


def origin(length, k, n):
    t = due(length, k)
    return base(t, n) + 34 - t


def _fit(ticks, clock, target, native=True):
    """Invert a fixed terminal strip. The helper also emits an unused lower tail."""
    if native and PIN.is_file():
        text = f"{ticks} {''.join(map(str, clock))} {target}\n"
        out = run([PIN, "--load"], input=text, text=True, capture_output=True,
                  check=True).stdout.strip()
        if len(binary(out)) != len(target) + 3*ticks:
            raise RuntimeError("truncated inverse")
        return out[-len(target):]
    cells = bytearray(int(target, 2).to_bytes((len(target) + 7)//8, "little"))
    for t in reversed(range(ticks)):
        pair = clock[t % len(clock)]
        for i, byte in enumerate(cells):
            cells[i], pair = _BACK[pair][byte]
    return f"{int.from_bytes(cells, 'little'):0{len(target)}b}"[-len(target):]


@lru_cache(maxsize=8)
def panel(ticks, native=True):
    """Pin's common lower panel before attaching any count section."""
    width = 40*ticks + 1363
    tail = "".join(str(x >> 6 & 1) for x in COLUMNS)
    target = (tail*((width + 532)//533))[:width-1][::-1] + "0"
    z = WORD
    clock = []
    for _ in range(32):
        clock.append(z & 3)
        z = shift(z)
    return _fit(32, clock, target, native) + f"{WORD:064b}"[::-1]


@lru_cache(maxsize=8)
def lower(ticks, native=True):
    return _fit(ticks, tuple(x & 3 for x in CLOCK), panel(ticks, native), native)


def seed(word, k, n=0):
    """One fixed literal packet per symbol, regardless of its neighbors."""
    t = due(len(binary(word)), k)
    if n < 0:
        raise ValueError("negative separation")
    data = "".join(PACKETS[int(d)] for d in reversed(word))
    return Row(lower(t) + data + HEADER, 533*(n+1) + 1, WEST, "0")


class Probe(NamedTuple):
    tick: int
    site: int
    bit: int


class Pulse(NamedTuple):
    probes: tuple[Probe, ...]
    departure: int
    submission: int
    flip: tuple[int, int] | None


def trace(row, length, k, n=0, *, clear=None):
    """Run the moving reads on raw cells. Only earlier reads set the next time."""
    if clear is not None and not 0 <= clear < length:
        raise ValueError("tap index outside word")
    j = origin(length, k, n)
    deadline = due(length, k)
    last = due(length, length)
    # Frame ray 0 is physical site j+t at tick t.
    z = int(cone(row, j, j + 2*last + 2)[::-1], 2)
    taps = []
    departure = submission = flip = None
    tick = 683
    for t in range(last + 1):
        if t == deadline:
            submission = z & 1
        if departure is None and (z ^ CLOCK[t % 17]) & 1:
            departure = t
        i = len(taps)
        if i < length and t == tick:
            ray = 828*(length - i) - 705
            b = z >> ray & 1
            taps.append(Probe(t, j + ray + t, b))
            if i == clear:
                if b != 1:
                    raise ValueError("only a reached high can be cleared")
                flip = t, j + ray + t
                z ^= 1 << ray
                b = 0
            tick += 714 + 17*b
        z = shift(z)
    if len(taps) != length or departure is None or submission is None:
        raise RuntimeError("incomplete pulse")
    return Pulse(tuple(taps), departure, submission, flip)


def alarms(row, length, k, n=0, *, flip=None, backend="auto"):
    """Actual stationary detectors through 19 ticks past possible first contact."""
    through = first(due(length, k), n) + 19
    h = detect(row, "0010", through, backend, site=-3, flip=flip)[1]
    v = detect(row, "00100", through, backend, site=-11, vertical=True, flip=flip)[1]
    return h, v


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("u")
    parser.add_argument("v")
    parser.add_argument("--distance", type=int, default=0)
    parser.add_argument("--grid", action="store_true",
                        help="all input orders, using an AND/NAND grid")
    parser.add_argument("--clear", type=int, help="clear a high data tap after reading it")
    parser.add_argument("--pulse-only", action="store_true")
    args = parser.parse_args()
    n = args.distance
    word, k = inputs(args.u, args.v, grid=args.grid)
    row = seed(word, k, n)
    out = trace(row, len(word), k, n, clear=args.clear)
    for index, phase, tape in stages(args.u, args.v):
        print("pass", index, "phase", phase, "tape", tape or "empty")
    for probe in out.probes:
        print("tap", *probe)
    print("pulse first difference", out.departure)
    print("submission", due(len(word), k), "value", out.submission)
    if out.departure < due(len(word), k):
        print("outside the promise for this trajectory")
    if not args.pulse_only:
        h, v = alarms(row, len(word), k, n, flip=out.flip)
        print("first 0010", h, "first 00100 ends", v)


if __name__ == "__main__":
    main()
