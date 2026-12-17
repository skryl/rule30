"""Physical guarded binary subtraction and repeated sign feedback in Rule 30."""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL
from research.two.five_maps.two_five_maps import codes, compile_map
from research.watch_head.fork.watch_head_fork import undo


RECEIVER = (207442, 278445, 140453, 140453, 140453)
POSITIVE = 1 << 4
FINAL = tuple(codes((4,))) + SEAL + (280326,)*41


def _bits(x, n):
    return f"{x:0{n}b}"[::-1]


def _step(x):
    return x ^ (x >> 1 | x >> 2)


def _evolve(x, t):
    for _ in range(t):
        x = _step(x)
    return x


@lru_cache(maxsize=64)
def _border(word, ticks):
    edge = []
    for _ in range(ticks):
        edge.append(str(word & 3))
        word = _step(word)
    return "".join(edge)


def word(digit):
    if not isinstance(digit, int) or not 0 <= digit < 4:
        raise ValueError("expected a signed two-bit digit")
    return 1941737 + 16*(digit//2) + 512*(digit % 2)


def _back(data, ticks, edge, backend):
    if not data:
        return ""
    if backend == "auto" and len(data) < 4096:
        backend = "python"
    return undo(ticks, data, edge, backend)


def _digit(d, data, backend):
    w = word(d)
    # Any choice of incoming command gives this same boundary. The last
    # two pairs are 2,1 for all digits and both command values.
    return _back(data, 13, _border(w | (1 << 23), 13), backend) + _bits(w, 22)


def _dense(commands, data, backend):
    for opcode in reversed(commands):
        data = _back(data, 13, _border(opcode, 13), backend) + _bits(opcode, 19)
    return data


def _drive(mask, data, backend):
    dest = tuple(0 if mask >> s & 1 else 2 for s in range(5))
    commands = tuple(codes(compile_map(dest)))
    return _dense(commands, _back(data, 2, "21", backend), backend)


def _binary(amount, width, data, backend):
    for i in reversed(range(width)):
        data = _digit(amount >> i & 1, data, backend)
    return data


@dataclass(frozen=True)
class Batch:
    amount: int
    width: int
    mask: int = POSITIVE

    def __post_init__(self):
        if (not isinstance(self.amount, int) or self.amount < 0 or
                not isinstance(self.width, int) or self.width < self.amount.bit_length()):
            raise ValueError("amount does not fit in bank")
        if not isinstance(self.mask, int) or not 0 <= self.mask < 32:
            raise ValueError("expected a five-bit mask")


class Payment(NamedTuple):
    tick: int
    site: int
    enable: int
    before: int
    after: int
    borrow: int
    packet: int


class Station(NamedTuple):
    row: Row
    site: int
    date: int


class Result(NamedTuple):
    payments: tuple
    hits: tuple
    date: int


def _batch(b, data, backend):
    data = _dense(RECEIVER, data, backend)
    # Eleven one-tick neutral shifts keep the packet on a 13-tick clock.
    data = _back(data, 11, "0"*11, backend) + "0"*22
    return _drive(b.mask, _binary(b.amount, b.width, data, backend), backend)


def _clear(data, turns, site):
    t = 13*turns
    z = int(data[len(data)-site-64-t:len(data)-site+t][::-1], 2)
    for j in range(t, -1, -1):
        if z >> j & ((1 << 64)-1) == 0xAAAAAAAAAAAAAAAA:
            return False
        z = _step(z)
    return True


@lru_cache(maxsize=16)
def _strip(batches, backend):
    turns = sum(16+b.width for b in batches)
    drift = sum(3*(b.width+1) for b in batches)
    span = len(FINAL)+turns
    delay = 8*((7*span+47)//48)
    for d in (delay, 2048*span):
        target = ("1" if turns % 2 else "") + "01"*(53*turns//2)
        target += fast(FINAL, d, 1, backend)
        for b in reversed(batches):
            target = _batch(b, target, backend)
        size = span+d
        site = 6*size+drift
        if len(target) != 72*size+drift:
            raise AssertionError("inconsistent installation width")
        if _clear(target, span, site):
            return target, size, site
    raise AssertionError("guard check failed")


def install(batches, state, backend="auto"):
    """Load all independent operands. Only the last eight cells use state."""
    if not isinstance(state, int) or state not in range(5):
        raise ValueError("expected a packet number 0 through 4")
    data, size, site = _strip(tuple(batches), backend)
    return Station(Row(data+_bits(PACKETS[state], 8), -66*size, "10"), site, 13*size+4)


def _number(raw, i, width=1):
    if i < 0:
        raise ValueError("observation is outside the compiled cone")
    return raw >> i & ((1 << width)-1)


def _observe(raw, j, width):
    """Read staggered openings and closings of a single signed bank."""
    enabled = _number(raw, j)
    before = after = 0
    for i in range(width):
        pos = j-22*(i+1)
        digit = 2*_number(raw, pos+4) + _number(raw, pos+9)
        before |= digit << i
        q = _number(raw, pos+22)
        if not _number(raw, pos+23) or _number(raw, pos, 22) != word(digit):
            raise AssertionError(("invalid opening", i))
        raw = _evolve(raw, 11)
        signed = 2*_number(raw, pos+4)+_number(raw, pos+9)
        if signed != (digit-q) % 4:
            raise AssertionError(("invalid subtraction", i))
        after |= (signed & 1) << i
        raw = _evolve(raw, 2)
        if _number(raw, pos, 2) != 2+signed//2:
            raise AssertionError(("sign was not reused", i))
    borrow = _number(raw, j-22*width)
    if after+enabled != before+(borrow << width):
        raise AssertionError("incorrect binary transfer")
    return raw, enabled, before, after, borrow


def replay(batches, state=4, backend="auto"):
    """Check every written sign, packet and stationary detector tick."""
    batches = tuple(batches)
    row, origin, date = install(batches, state, backend)
    end = date+23
    lo = -64-end
    raw = int(cone(row, lo, max(origin+8, end+73))[::-1], 2)
    t = 0
    j = origin-lo
    hits = []
    payments = []

    def evolve(n):
        nonlocal t, raw
        for _ in range(n):
            if raw >> (-64-lo-t) & ((1 << 137)-1) == DETECTOR:
                hits.append(t)
            raw = _step(raw)
            t += 1

    for b in batches:
        q = b.mask >> state & 1
        evolve(130)
        j -= 190
        if _number(raw, j, 8) != PACKETS[0 if q else 2]:
            raise AssertionError("incorrect output packet")
        evolve(2)
        tick, site = t, j+lo+t
        _, cmd, before, after, borrow = _observe(raw, j, b.width)
        if cmd != q or before != b.amount or not _number(raw, j+1):
            raise AssertionError("incorrect handoff")
        evolve(13*b.width+11+65)
        j -= 22*b.width+22+95
        state = PACKETS.index(_number(raw, j, 8))
        if state != 4*borrow:
            raise AssertionError("incorrect receiver")
        payments.append(Payment(tick, site, cmd, before, after, borrow, state))
    evolve(end-t+1)
    return Result(tuple(payments), tuple(hits), date)


def profile(widths, backend="auto"):
    """A prefix of the infinite motor tape, independent of its first state."""
    data = ""
    for k in reversed(tuple(widths)):
        if not isinstance(k, int) or k < 0:
            raise ValueError("expected nonnegative widths")
        data = _drive(POSITIVE, data, backend)
        data = _dense(RECEIVER, data, backend)
        data = _digit(2, _binary(0, k, data, backend), backend)
    return data


class Pass(NamedTuple):
    tick: int
    site: int
    incoming: int
    written: int
    high: int
    after: int
    packet: int
    next_bit: int


def repeat(widths, q, *, edit=None, backend="auto"):
    """Read one cone. An optional edit flips the written high bit at tick +11."""
    widths = tuple(widths)
    if q not in (0, 1) or (edit is not None and edit not in range(len(widths))):
        raise ValueError("invalid bit or edit index")
    data = profile(widths, backend)
    raw = int((data+str(int(q))+"1")[::-1], 2)
    j, t = len(data), 0
    out = []
    for i, k in enumerate(widths):
        tick, site = t, t+j-len(data)
        incoming = _number(raw, j)
        if _number(raw, j+1) != 1 or _number(raw, j-22, 22) != word(2):
            raise AssertionError(("invalid signed input", i))
        j -= 22
        raw = _evolve(raw, 11)
        written = 2*_number(raw, j+4)+_number(raw, j+9)
        if written != 2-incoming:
            raise AssertionError(("incorrect signed write", i))
        if i == edit:
            raw ^= 1 << (j+4)
        high = _number(raw, j+4)
        raw = _evolve(raw, 2)
        raw, cmd, before, after, borrow = _observe(raw, j, k)
        if before or cmd != high or borrow != high:
            raise AssertionError(("incorrect wide transfer", i))
        j -= 22*k+95
        raw = _evolve(raw, 65)
        packet = PACKETS.index(_number(raw, j, 8))
        j -= 190
        raw = _evolve(raw, 130)
        if packet != 4*high or _number(raw, j, 8) != PACKETS[0 if high else 2]:
            raise AssertionError(("missing packet", i))
        raw = _evolve(raw, 2)
        if _number(raw, j, 2) != 2+high:
            raise AssertionError(("missing next command", i))
        out.append(Pass(tick, site, incoming, written, high, after, packet, _number(raw, j)))
        t += 210+13*k
    return tuple(out)


def digit_period(d):
    """Find a repeated 26-ray window for the single-digit constant stream."""
    x = word(d) | (1 << 23)
    seen = {}
    while x not in seen:
        seen[x] = len(seen)
        cell = (_evolve(x << 1, 13) ^ (x >> 21)) & 1
        x = ((x << 1) | cell) & ((1 << 26)-1)
    return seen[x], len(seen)-seen[x]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values", type=int, nargs="+")
    parser.add_argument("--repeat", action="store_true", help="interpret values as motor widths")
    parser.add_argument("--edit", type=int, metavar="PASS")
    parser.add_argument("--off", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        if args.repeat:
            for item in repeat(args.values, int(not args.off), edit=args.edit, backend=args.backend):
                print(item)
        else:
            if args.edit is not None:
                parser.error("--edit requires --repeat")
            r = replay([Batch(v, max(1, v.bit_length())) for v in args.values],
                       3 if args.off else 4, args.backend)
            for item in r.payments:
                print(item)
            print("Detector date", r.date, "hits", r.hits)
    except ValueError as exc:
        parser.error(str(exc))
