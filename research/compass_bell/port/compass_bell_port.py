"""A continuous contact on a re-encoded Bell cyclic tag system.

The caller supplies a replay horizon only for the native light cone. The
external cursor computes each trip from physical cells at its opening.
Its address and the bank of calibrated taps are still unbounded.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.overview.compass_bell import Target, encode_program
from research.compass_bell.bridge.compass_bell_bridge import SEED
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.pilot.watch_head_pilot import TAIL


TWO = Target(Program(("1", "")), 1)
GUARD = "0"*12+"1"


def tag(p, word):
    data = "".join("1"+b for b in binary(word))+"0"
    return data+bin(encode_program(p)+1)[3:][::-1]


def unpack(data):
    """Parse the occupied slots, leaving extra observations alone."""
    bits = iter(binary(data))

    def field():
        out = []
        while next(bits) == "1":
            out.append(next(bits))
        return "".join(out)

    def unary():
        n = 0
        while next(bits) == "0":
            n += 1
        return n

    try:
        word = field()
        size, mark, width = unary(), unary(), unary()
        table = []
        for _ in range(size):
            table.append(field())
        return Target(Program(tuple(table)), mark, width), word
    except StopIteration as e:
        raise ValueError("truncated program record") from e


@lru_cache(maxsize=1)
def header():
    """A finite clock dictionary. All 416 thirteen-cell words differ."""
    row = int(cone(SEED, -12, 2*416+1)[::-1], 2)
    first = second = 0
    phases = {}
    for t in range(416):
        first |= (row & 1) << t
        second |= ((row >> 1) & 1) << t
        phases[row & 8191] = t
        row ^= row >> 1 | row >> 2
    if len(phases) != 416 or phases.get(4096) != 0:
        raise AssertionError("header collision")
    return first, second, phases


def extend(a, b, period):
    """Integrate the next temporal column for initial value zero."""
    mask = (1 << period)-1
    v, shift = a | b, 1
    while shift < period:
        v ^= (v << shift) & mask
        shift *= 2
    zero = (v << 1) & mask
    if v >> (period-1):
        return zero | ((zero ^ mask) << period), a | (a << period), True
    return zero, a, False


@dataclass(frozen=True)
class Board:
    seed: Row
    slots: tuple[int, ...]
    taps: tuple[int, ...]
    period: int
    low: int


def build(data, last, *, ceiling=1 << 26):
    """Assign each permanent bit to the first ray which does not flip.

    last is the largest tap index requested. The ceiling is a memory
    limit for the numerical replay, not a bound in the construction.
    """
    if last < 0:
        raise ValueError("negative tap")
    data = binary(data)+"1"
    slots, taps, patch = [], [], []
    a, b, _ = header()
    period, j = 416, -12
    while len(slots) < len(data) or len(taps) <= last:
        if period > ceiling:
            raise ValueError("temporal columns exceed the replay memory limit")
        j -= 1
        a, b, flip = extend(a, b, period)
        writing = len(slots) < len(data)
        bit = "0"
        if flip:
            period *= 2
            taps.append(j)
        elif writing:
            bit = data[len(slots)]
            slots.append(j)
            if bit == "1":
                a ^= (1 << period)-1
        if writing:
            patch.append(bit)
    payload = "".join(reversed(patch))+"0"*12+SEED.data
    return Board(Row(payload, slots[-1], "0", SEED.right), tuple(slots), tuple(taps),
                 period, j)


def decode(strip, low):
    """A snapshot inverse, independent of the supplied command times.

    The strip spans rays low through 11. At a tap an unexpected bit
    selects the second half of the period. At a stable ray it is the
    physical record bit. This is a finite alternative to waiting for
    the next zero phase as in the Lean decoder.
    """
    if low >= -12 or len(binary(strip)) != 12-low:
        raise ValueError("need a lower strip through ray 11")
    a, b, phases = header()
    residue = phases.get(int(strip[-12-low:1-low][::-1], 2))
    if residue is None:
        raise ValueError("unknown header phase")
    period, bits = 416, []
    for j in range(-13, low-1, -1):
        if period > 1 << 26:
            raise ValueError("temporal columns exceed the decoder memory limit")
        a, b, flip = extend(a, b, period)
        mismatch = (a >> residue & 1) ^ int(strip[j-low])
        if flip:
            residue += mismatch*period
            period *= 2
        else:
            bits.append(str(mismatch))
            if mismatch:
                a ^= (1 << period)-1
    p, original = unpack("".join(bits))
    return p, original, residue, period


def kind(p, j, bit):
    if bit == "1":
        return 0 if p.armed(j) else 2
    return 3 if p.armed(j) else 1


def price(p, j, data):
    if not data:
        raise ValueError("no current symbol")
    a = kind(p, j, data[0])
    return (13-2*kind(p, j+1, data[1]) if len(data) > 1 else 11)-2*a


def date(p, j, word):
    if j < 0:
        raise ValueError("negative address")
    q = 2
    for i in reversed(range(len(binary(word)))):
        q = 64*q-price(p, j+i, word[i:i+2])
    return q << (5+6*j)


def read(age):
    """Invert a launch, including the even empty quotient."""
    if age <= 0 or age % 32:
        raise ValueError("not a strobe")
    j = ((age & -age).bit_length()-6)//6
    q = age >> (5+6*j)
    data = []
    while q > 2:
        r = q % 26
        if r not in (13, 15, 17, 19):
            raise ValueError("invalid digit")
        data.append("1" if r in (13, 17) else "0")
        q = (q-1)//64+1
    if q != 2:
        raise ValueError("invalid terminal")
    return j, "".join(data)


@dataclass(frozen=True)
class Trip:
    start: int
    stop: int
    head: int
    last: int

    def position(self, i):
        return min(self.last, self.head+max(0, i+2-self.start),
                   self.head+1+max(0, self.stop-i))


def observe(strip, low, support):
    p, original, age, period = decode(strip, low)
    if 2*period <= support:
        raise ValueError("clock strip does not cover the support bound")
    j, word = read(age)
    if date(p, j, word) != age:
        raise AssertionError("age did not round trip")
    bit = strip[11-low]
    if bit != (word[:1] or "0"):
        raise AssertionError("wrong physical head bit")
    if word:
        pending = word[1:]
        if bit == "1":
            pending += p.program.rules[j % p.size]
        start = price(p, j, word) << (5+6*j)
    else:
        pending, start = "", 2
    trip = Trip(start, date(p, j+1, pending)-age, j, j+1+len(pending))
    return p, original, word, trip


def install(board, age, backend="auto"):
    stop = 150+(33*(96+age)) % 143
    lo = board.seed.start-2*age
    _, (patch,) = sample(board.seed, [(age, age+lo, stop-lo)], backend)
    return Row(patch, lo, "0", TAIL)


@dataclass(frozen=True)
class Report:
    backend: str
    patch: int
    ticks: int
    rays: int
    openings: tuple[tuple[int, int, str], ...]
    contacts: tuple[int, ...]
    first_ungated: int | None


def replay(p=TWO, word="1", commands=2, *, backend="auto", budget=500_000):
    """Check every tick on one unedited light cone, endpoints included."""
    if commands < 1:
        raise ValueError("need a positive number of commands")
    if 6*commands+6 >= budget.bit_length():
        raise ValueError("too many slots for this numerical budget")
    oracle = list(p.program.states(binary(word), commands))
    oracle.extend([oracle[-1]]*(commands+1-len(oracle)))
    origin = date(p, 0, word)
    final = date(p, commands, oracle[-1][1])
    if final > budget:
        raise ValueError("choose a shorter direct replay or raise the numerical budget")

    # Include the return motion at the old end and at least one more
    # doubling than the largest age to invert a snapshot without wrap.
    top = max(i+len(data) for i, (_, data) in enumerate(oracle))
    board = build(tag(p, word), max(6*top, (final//416).bit_length()))
    x = install(board, origin, backend)
    low = board.low
    indices = [a-low for a in board.taps]
    begin = [indices[6*j]+1 for j in range(top+1)]
    profile = [cone(board.seed, low+i, 1) for i in begin]
    windows = ((t, t+low, 12-low) for t in range(final-origin+1))
    name, rows = sample(x, windows, backend)

    openings, alarm, want = [], [], []
    previous = first = None
    next_start = 0
    for t, row in enumerate(rows):
        if t == next_start:
            source, original, data, trip = observe(row, low, -x.start+2*t)
            slot = len(openings)
            if (source, original, trip.head, data) != (p, word, slot, oracle[slot][1]):
                raise AssertionError(("decoder", t, source, original, trip, data))
            if p.armed(slot) and data.startswith("1"):
                want.append(t)
            openings.append((t, slot, data))
            start, next_start = t, t+trip.stop

        address = trip.position(t-start)
        if previous is not None and abs(address-previous) > 1:
            raise AssertionError(("motion", t, address, previous))
        previous = address
        phase = row[-12-low:1-low] == GUARD
        if phase and first is None:
            first = t
        hit = phase and all(row[i] == "0" for i in indices[:6*address])
        if hit != (row[begin[address]:1-low] == profile[address]):
            raise AssertionError(("record mismatch", t, address))
        if hit:
            alarm.append(t)

    if len(openings) != commands+1 or openings[-1][0] != len(rows)-1 or alarm != want:
        raise AssertionError(("alarm", openings, alarm, want))
    return Report(name, len(x.data), len(rows), 12-low, tuple(openings), tuple(alarm), first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--word", default="1")
    parser.add_argument("--commands", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--budget", type=int, default=500_000)
    args = parser.parse_args()
    target = Target(Program(tuple(args.rules.split(","))), args.mark)
    print(replay(target, args.word, args.commands, backend=args.backend, budget=args.budget))
