"""Replay the phase-four 01 program on the TrackGraft layouts.

Only the initial row is constructed. Source comparisons consume observations
of the ordinary orbit. Flips are separate diagnostic experiments.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.track.brake.track_brake import clock, depth
from research.track.signal.track_signal import encode, table


PROGRAM = Program(table("01"))
START = -131
TARGET = f"{0x175c8b828937ba2178f3898000426f41d701d4e2f5717ec6ab4:0201b}"[::-1]
LEFT = "11000110110011110001011001011101000011001101111000010100101111010110100101010001110101011100110101001"
FIRST = ((0, 0), (1, 0), *((4, i) for i in range(6)),
         (2, 0), (3, 0), *((4, i) for i in range(6, 12)))


def seed(n):
    """The payload-independent terminal condition on the western exterior."""
    if n >= 213:
        return int(LEFT[(n - 213) % 101])
    if n >= 200:
        return (4525 >> (212 - n)) & 1
    return int(n == 15)


def prepare(t, width, profile):
    """Compute TrackBrake.prior with all inverse times packed into one int.

    For each western distance n, bit k is prior(profile,k,n). Its low bit
    is always the profile itself. Higher bits follow the inverse recurrence.
    """
    mask = (2 << t) - 2
    a, b = 0, 0
    cells = bytearray(width)
    for j in range(width):
        c = (((a << 1) ^ (a | b)) & mask) | profile(j)
        cells[width - j - 1] = 48 + (c >> t)
        a, b = b, c
    return cells.decode("ascii")


def horizon(D):
    return clock(2*D + 2)


def pitch(D):
    return 2*horizon(D) + 155


def order(D, r):
    """Swap the first physical lane with the half-group's last low lane."""
    last = 5*((1 << max(D-1, 0)) - 1) + 2
    return last if r == 0 else 0 if r == last else r


def site(D, i, r, mounted=True):
    shift = horizon(D) if mounted else 2*horizon(D) + 16
    return pitch(D)*order(D, 5*i + r) + shift


@lru_cache(maxsize=128)
def west(D, h):
    return prepare(clock(2*h + 1), 2*horizon(D) + 16, lambda n: int(n == 15))


@lru_cache(maxsize=32)
def exterior(D):
    T = horizon(D) - 84
    seam = 213 + 118*T
    extent = seam + 101 - ((seam + 90 + 9*T) % 101)
    raw = prepare(T, extent, seed)
    # The overlap through the leftmost lane must agree exactly.
    overlap = 2*horizon(D) + 16
    return raw[:-overlap], raw[-overlap:]


def finite(z, D):
    """TrackGraft.load, a finite array for any literal sequence of pairs."""
    if D < 0 or len(binary(z)) % 2:
        raise ValueError("expected complete pairs and nonnegative layout depth")
    H = horizon(D)
    slots = ["0"*pitch(D)] * max(order(D, 0) + 1, 5*(len(z)//2))
    for i, (a, b) in enumerate(zip(z[::2], z[1::2], strict=True)):
        for r, value in enumerate(("1" if a == "0" else "0", a,
                                   "1" if b == "0" else "0", b)):
            if r < 3:
                left = west(D, 1 + depth(i+1, D) if r == 2 else 0)
            else:
                left = "0"*(2*H + 16)
            slots[order(D, 5*i+r)] = left + value + "0"*138
    return Row("".join(slots))


def install(z):
    """Literal pair packing and the common western extension.

    No test for a common odd letter or a source halt is performed here.
    """
    if len(binary(z)) < 2 or len(z) % 2:
        raise ValueError("expected one or more complete pairs")
    D = (len(z)//2).bit_length()
    H = horizon(D)
    x = finite(z, D)
    left, overlap = exterior(D)
    if not x.data.startswith(overlap):
        raise AssertionError("western overlap")
    return Row(left + x.data, -H-16-len(left), LEFT)


def ports(y, j):
    high = j in (1, 4)
    front = 2 if y else int(high)
    length = (20 if high else 12) if y else 8
    lead = ((0, 3), (1, 3), (3, 138 if y else 46), (2, 3), (3, 3 if y else 0))
    extra = (1, 39) if j == 1 else (3, 0)
    return tuple(lead[j] if n == front else extra if y and high and n == 11
                 else (4, 20*j + n) for n in range(length))


def pick(raw, pins):
    return "".join(raw[r][offset] for r, offset in pins)


def occupied(raw, y):
    records = (pick(raw, ports(y, j)) for j in range(5))
    return "".join(record for record in records if "1" in record)


def member(z, mixed=None):
    """The mounted theorem uses exactly one half group of size 2^d.

    The finite theorem admits any concatenation of complete groups.
    """
    n = len(binary(z))//2
    if not n or len(z) % 2:
        return False
    if mixed is None:
        return n & (n-1) == 0 and len(set(z[1::2])) == 1
    if mixed < 0:
        return False
    width = 2 << mixed
    return len(z) % width == 0 and all(
        len(set(z[i+1:i+width:2])) == 1 for i in range(0, len(z), width))


def source(z, passes):
    """Reference execution, one source command per Program.states step."""
    phase, tape, pops = 4, encode(z), 0
    yield pops, phase, tape
    for _ in range(passes):
        n = len(tape)
        for phase, tape in PROGRAM.states(tape, n, phase=phase):
            pass
        pops += n
        yield pops, phase, tape


def reports(x, through, backend="auto", *, flip=None):
    windows = [(t, START, len(TARGET)) for t in range(through+1)]
    _, samples = sample(x, windows, backend, flip=flip)
    return tuple(t for t, raw in enumerate(samples) if raw == TARGET)


@dataclass(frozen=True)
class Visit:
    tick: int
    pops: int
    phase: int
    tape: str
    pieces: tuple[str, ...]


@dataclass(frozen=True)
class Replay:
    backend: str
    visits: tuple[Visit, ...]
    alarms: tuple[int, ...] | None


def replay(z, *, mixed=None, extra=1010, backend="auto"):
    if not member(z, mixed) or extra < 0:
        raise ValueError("word outside the requested family or invalid extra time")
    n = len(z)//2
    D = n.bit_length() if mixed is None else mixed
    x = install(z) if mixed is None else finite(z, D)
    ticks = [0] + [clock(j) for j in range(2*D + 3)]
    windows = [(t, site(D, i, r, mixed is None)-t, 139)
               for t in ticks for i in range(n) for r in range(5)]
    name, rows = sample(x, windows, backend)
    # The comparison starts only after all physical samples have been taken.
    measured = []
    for k, t in enumerate(ticks):
        read = [rows[5*(n*k+i):5*(n*k+i+1)] for i in range(n)]
        if k == 0:
            entry = "".join(pick(raw, FIRST) for raw in read)
            if entry != encode(z):
                raise AssertionError(("input", entry))
        else:
            measured.append(tuple(occupied(raw, k % 2 == 0) for raw in read))
    visits = []
    for t, segments, expected in zip(ticks[1:], measured, source(z, len(ticks)-2),
                                     strict=True):
        pops, phase, tape = expected
        if "".join(segments) != tape:
            raise AssertionError(("generation", t, segments, tape))
        if visits:
            q = visits[-1].phase
            for i, (parent, child) in enumerate(zip(visits[-1].pieces, segments, strict=True)):
                writes = "".join(PROGRAM.rules[(q+j) % 8] for j, bit in enumerate(parent)
                                 if bit == "1")
                if writes != child:
                    raise AssertionError(("pair", t, i, q, writes, child))
                q = (q + len(parent)) % 8
            if q != phase:
                raise AssertionError(("phase", q, phase))
        visits.append(Visit(t, pops, phase, tape, segments))
    alarms = None
    if mixed is None:
        alarms = reports(x, horizon(D)+extra, backend)
        if alarms != (() if visits[-1].tape else (horizon(D),)):
            raise AssertionError(("detector", alarms))
    return Replay(name, tuple(visits), alarms)


def cut(z, j, *, extra=1010, backend="auto"):
    """Interrupt one high on the positive lane after sampling its tick."""
    if not member(z) or z[-1] != "0" or extra < 0:
        raise ValueError("expected a mounted low group and nonnegative extra time")
    D = (len(z)//2).bit_length()
    if not 0 <= j <= 2*D+1:
        raise ValueError("no live high on that boundary")
    x = install(z)
    H = horizon(D)
    windows = [(clock(k), H+3-clock(k), 1) for k in range(j, 2*D+2)]
    flip = windows[0][:2]
    _, natural = sample(x, windows, backend)
    _, edited = sample(x, windows, backend, flip=flip)
    a, b = "".join(natural), "".join(edited)
    if a != "1"*len(a) or b != "1"+"0"*(len(a)-1) or reports(x, H+extra, backend, flip=flip):
        raise AssertionError(("interruption", j, a, b))
    return flip, a, b


def links(z, i, k, *, backend="auto"):
    """Check each parent and child on the regenerated 01 branch."""
    if not member(z) or z[-1] != "1" or not 0 <= i < len(z)//2:
        raise ValueError("expected a mounted high pair")
    D = (len(z)//2).bit_length()
    if not 0 <= k <= D:
        raise ValueError("turn outside the horizon")
    a = site(D, i, 3)
    x = install(z)
    tick = clock(2*k)
    result = []
    for t, p, outputs in ((tick, 0, (0, 3)), (tick+84, 0, (0,)), (tick+84, 3, (46,)),
                          *(([(tick, 46, (138,))] if k else []))):
        slots = [(t, a+p-t, 1)] + [(t+84, a+q-t-84, 1) for q in outputs]
        _, natural = sample(x, slots, backend)
        _, edited = sample(x, slots, backend, flip=slots[0][:2])
        if natural != ["1"]*len(slots) or edited != ["1"]+["0"]*len(outputs):
            raise AssertionError(("link", t, p, natural, edited))
        result.append((slots[0][:2], tuple(s[1] for s in slots[1:])))
    return tuple(result)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--mixed", type=int, metavar="DEPTH")
    parser.add_argument("--extra", type=int, default=1010)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--cut", type=int, metavar="GENERATION")
    parser.add_argument("--links", type=int, nargs=2, metavar=("PAIR", "TURN"))
    args = parser.parse_args()
    if args.mixed is not None and (args.cut is not None or args.links):
        parser.error("use the mounted word for --cut and --links")
    result = replay(args.word, mixed=args.mixed, extra=args.extra, backend=args.backend)
    print("tick pops phase bits pairs")
    for v in result.visits:
        print(v.tick, v.pops, v.phase, len(v.tape), *(len(s) for s in v.pieces))
    if result.alarms is not None:
        print("alarm ticks", result.alarms)
    if args.cut is not None:
        print("cut, natural, edited", *cut(args.word, args.cut, extra=args.extra,
                                           backend=args.backend))
    if args.links is not None:
        print("transfer tests", links(args.word, *args.links, backend=args.backend))


if __name__ == "__main__":
    main()
