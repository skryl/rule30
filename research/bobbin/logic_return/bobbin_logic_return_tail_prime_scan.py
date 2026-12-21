"""Nonmonotone counter schedules with passive timing correction.

Each schedule is one immutable sensor. The slot selects the incoming
count only. All later raw cells are compiled from the same program
and the chosen continuation, through the appropriate clock history.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_pilot as pilot
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_trigger as trigger
from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.general.complexity.three import Segments
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


FRONT = "10410210"*2 + "1041022" + "0331433224022"*121
POST = "112211" + prime.X*3
Q = prime.Q


@dataclass(frozen=True)
class Schedule:
    bodies: int
    pivot: int
    common: int
    first: int
    shift: int
    u: int
    v: int
    positions: tuple

    @property
    def balance(self):
        return ("2110010010" + "010010"*self.u + "10211010010" +
                "010010"*self.v + "04010000")

    @property
    def base(self):
        return 30+5*(self.u+self.v)

    @property
    def width(self):
        return 61094 + (28+48*self.bodies) + 2218 + (554+96*(self.u+self.v))

    @property
    def ticks(self):
        return 12*(3421+self.common+130+self.base)

    def expected(self, slot):
        if not 0 <= slot < len(self.positions):
            raise ValueError("position index out of range")
        if slot == 0:
            return self.first, 1
        return self.positions[slot-1]+self.shift, 0


SHORT = Schedule(226, 939, 715, 8, 35, 35, 137, (
    0, 27, 14, 37, 52, 73, 90, 113, 143, 172, 211, 238, 268, 295, 337,
    221, 253, 280, 319, 365, 422, 483, 394, 448, 495, 533, 447, 491, 407,
    453, 504, 550, 606, 543, 594, 528, 576, 510, 555, 486, 535, 587, 638,
    582, 689, 642, 698, 654, 715, 676, 626, 679, 630, 683, 745, 878, 871, 939,
))
LONG = Schedule(442, 1855, 1415, 5, 27, 3, 298, (
    0, 14, 32, 49, 56, 81, 111, 139, 162, 178, 237, 292, 363, 386, 485, 528,
    582, 359, 447, 559, 333, 425, 461, 560, 604, 736, 541, 586, 619, 664, 727,
    886, 947, 789, 609, 748, 543, 653, 432, 533, 588, 648, 703, 752, 812, 629,
    770, 578, 632, 694, 749, 802, 623, 764, 571, 700, 747, 905, 740, 912, 754,
    923, 1130, 1202, 1100, 971, 1044, 1127, 1012, 1238, 1499, 1459, 1553, 1527,
))


@cache
def active(s):
    """Prewind a fixed phase-eight field. No count goes into this calculation."""
    raw = pilot.pivot("ABBA"*s.bodies)
    history = Q*s.pivot+Q[:8]
    builder = pilot._Compiler()
    builder.append(0, 0, history[::-1])
    builder.append(int(raw[::-1], 2), len(raw), "")
    out, final = prime._feed(len(raw), builder.word, tuple(map(int, history)))
    if final != int(raw[::-1], 2):
        raise ValueError("reference reconstruction")
    return builder.word, len(raw), "".join(map(str, out[:12*s.common]))


@cache
def _input():
    cost, marker = trigger._pass(FRONT, trigger.REGISTER[0])
    if cost != 3421 or len(marker) != 2333:
        raise ValueError("incoming pulse or marker length")
    return marker


def _image(raw, widths, trace):
    """Exact open-edge check with time represented by two bit planes.

    Within each ray the new bit changes precisely when the incoming
    trit is nonzero, so its temporal word is an exclusive prefix XOR.
    At the end of each section we extend the known prefix using all
    legal continuations of the last four *incoming* trits.
    """
    n = len(trace)
    opened, high = masks(trace)
    for width in widths:
        prior = tuple(((opened >> t) & 1)+((high >> t) & 1) for t in range(n-4, n))
        final, mask = 0, (1 << n)-1
        for j in range(width):
            bit = raw & 1
            raw >>= 1
            x, k = opened ^ bit, 1
            while k < n:
                x ^= x << k
                k <<= 1
            final |= ((x >> (n-1)) & 1) << j
            high, opened = ((x << 1) | bit) & mask, high
            opened |= high
        for c in prime._open(width, final, prior):
            opened |= (c > 0) << n
            high |= (c == 2) << n
            n += 1
    return "".join(str((a == "1")+(b == "1"))
                   for a, b in zip(f"{opened:0{n}b}"[::-1], f"{high:0{n}b}"[::-1]))


@cache
def _correct(s, label):
    k, w = trigger._pass(s.balance, prime.PATTERNS[label])
    if not w.startswith(trigger.REGISTER[int(label == 2)]):
        raise ValueError(("unrecognized carry", label, w))
    return k-s.base, int(label == 2)


def local(s, slot):
    """Return the label and both counts, checking every intermediate response."""
    expected = s.expected(slot)
    raw, _, prelude = active(s)
    signal = _image(raw, [14, 14]+[14, 10, 10, 14]*s.bodies,
                    Q*s.positions[slot]+_input())
    if not signal.startswith(prelude):
        raise ValueError(("common prelude", slot))
    delay = 0
    while signal.startswith(Q, len(prelude)+delay*12):
        delay += 1
    start = len(prelude)+delay*12
    charge, tail = trigger._pass(POST, signal[start:start+36])
    label = next((i for i, word in enumerate(prime.PATTERNS) if tail.startswith(word)), None)
    prior = delay+charge-130
    if label not in (1, 2, 3, 4) or prior < 0:
        raise ValueError(("missing label or negative count", slot, label, prior))
    extra, bit = _correct(s, label)
    actual = prior+extra
    if (actual, bit) != expected:
        raise ValueError((slot, (actual, bit), expected))
    return label, prior, actual, bit


def append_sensor(builder, s):
    trigger.append_fields(builder, FRONT, 3421)
    raw, width, prelude = active(s)
    builder.append(raw, width, prelude[::-1])
    trigger.append_fields(builder, POST, 130)
    trigger.append_fields(builder, s.balance, s.base)


def replay(s, slot, suffix="", backend="auto"):
    """Read one output and its untouched continuation on a forward Rule 30 orbit."""
    s.expected(slot)
    if set(suffix)-set("01"):
        raise ValueError("binary suffix required")
    i = s.positions[slot]
    b = Segments()
    b.append(trigger.HEAD[0], 16, "")
    trigger.append_fields(b, "0000"*i, 2*i)
    append_sensor(b, s)
    if suffix:
        b.append(int(suffix[::-1], 2), len(suffix), "")
    data = b.build(backend)
    tick, ray = 24*i+s.ticks, 16+56*i+s.width
    if len(data) != ray+len(suffix):
        raise ValueError(("raw width", len(data), ray+len(suffix)))
    duration = 12*(max(s.positions)+s.shift+1)
    windows = [(tick+t, tick+t-ray+1, 2) for t in range(duration)]
    if suffix:
        windows.insert(0, (tick, tick-ray-len(suffix)+1, len(suffix)))
    engine, raw = sample(Row(data, 1-len(data)), windows, backend)
    trace = "".join("2" if x == "1" else y for x, y in raw[-duration:])
    count = 0
    while trace.startswith(Q, 12*count):
        count += 1
    carry = next((b for b, w in enumerate(trigger.REGISTER) if trace.startswith(w, 12*count)), None)
    return engine, count, carry, raw[0][::-1] if suffix else ""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--long", action="store_true", help="use the 74-position schedule")
    parser.add_argument("--all", action="store_true", help="check every position")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    s = LONG if args.long else SHORT
    cases = range(len(s.positions)) if args.all else (0, 1, 2, len(s.positions)-1)
    suffix = "101100011010110"
    for slot in cases:
        label, before, after, bit = local(s, slot)
        engine, count, carry, rest = replay(s, slot, suffix, args.backend)
        if (count, carry, rest) != (after, bit, suffix):
            raise RuntimeError((slot, count, carry, rest))
        print(engine, slot, s.positions[slot], label, before, after, bit, flush=True)


if __name__ == "__main__":
    main()
