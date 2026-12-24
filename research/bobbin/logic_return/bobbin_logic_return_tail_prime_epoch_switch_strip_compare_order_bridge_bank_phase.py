"""The same finite one-pin pair sends recurring copies to increasing ranks."""

from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_rail as rail


bank = rail.bank
# Candidate ray and a convenient time to test its full prefix for return.
CANDIDATES = {1: (118, 160), 2: (214124, 435000)}


def row(q):
    if q not in (0, 1):
        raise ValueError("one binary pin")
    return bank.Row(f"{0x22a0a2 | (q << 29):030b}"[::-1], 1, left=bank.WEST)


@dataclass(frozen=True)
class Record:
    engine: str
    target: int
    visit: int
    old: int
    sign: int
    pin: int
    flight: rail.Flight
    hops: tuple


def prefix(q, n, backend):
    """Check one full period and the first mismatch at the half-period."""
    j, s = CANDIDATES[n]
    h = 4 << n
    windows = [(t, 1-t, j) for t in (s, s+h, s+2*h)]
    windows += [(t, j-t-2, 3) for t in range(s, s+2*h)]
    name, samples = bank.sample(row(q), sorted(windows), backend)
    frames = [p for p in samples if len(p) == j]
    contact = [tuple(map(int, p)) for p in samples if len(p) == 3]
    a, b, c = frames
    if a != c or a[:-1] != b[:-1] or a[-1] == b[-1]:
        raise AssertionError(("prefix return", n, s))
    # Every ray at or below zero is the period-four background. Agreement
    # therefore extends through the full left half-line and lasts forever.
    for k, (pulse, guard, old) in enumerate(contact):
        if guard or old == contact[(k+h) % (2*h)][2]:
            raise AssertionError(("clock", s+k))
        if old ^ pulse != contact[(k+1) % (2*h)][2]:
            raise AssertionError(("write", s+k))
    return name, lambda t: contact[(t-s) % (2*h)]


def play(n, previous=0, *, backend="auto"):
    """Inspect both inputs on the zero-input schedule, with no flips.

    A prefix return permits a long flight to be checked at an earlier
    congruent launch. Every sampled path cell is at or west of the target.
    The native run always starts at the actual tick-zero row.
    """
    if n not in CANDIDATES or previous < 0:
        raise ValueError("a known rank and nonnegative previous time are required")
    j, s = CANDIDATES[n]
    h = 4 << n
    d = (j-32)//2
    start = max(20+(j-1)*h, previous)+j
    name, read = prefix(0, n, backend)
    v = next(t for t in range(start, start+h)
             if read(t)[2] == read(t+4)[2] and read(t+1)[2] != read(t+5)[2])
    sign, _, old = read(v)
    result = []
    for q in (0, 1):
        actual = read if not q else prefix(1, n, backend)[1]
        if any(actual(t) != read(t+4*q) for t in range(v, v+2*h)):
            raise AssertionError("whole trace shift")
        for r in (0, 1):
            t = v + h*(old != r)
            u = t-d
            if (actual(t), actual(t+1)[2]) != ((q ^ sign, 0, r), q ^ sign ^ r):
                raise AssertionError(("shared contact", n, q, r))
            launch = s + (u-s) % (2*h)
            if launch > u:
                raise AssertionError("flight starts before the known prefix")
            windows = rail.path(30, j, launch+d)
            _, data = bank.sample(row(q), windows, backend)
            f = rail.read(30, j, launch+d, data)
            if (f.received, f.old, f.new) != (q ^ sign, r, q ^ sign ^ r):
                raise AssertionError(("flight", q, r))
            hops = (f,)
            if n == 2:
                # The very same diagonal writes ray 118 at offset 44.
                # Its new value is the immediate next departure.
                first = rail.read(30, 118, launch+43, data[:44]+[data[44][0]])
                second = rail.read(118, j, launch+d, data[44:])
                if (first.old, first.mask, first.new) != (1, 1, q):
                    raise AssertionError("intermediate write")
                if (second.sent, second.mask, second.new) != (q, 0, f.new):
                    raise AssertionError("intermediate departure")
                hops = (first, second)
            result.append(Record(name, j, t, r, sign, q, f, hops))
    if len({z.flight.mask for z in result}) != 1:
        raise AssertionError("flight masks disagree")
    return result


if __name__ == "__main__":
    previous = 0
    for n in CANDIDATES:
        for z in play(n, previous):
            f = z.flight
            print(f"{z.engine} pin {z.pin} to ray {z.target}, contact {z.visit}, "
                  f"replay {f.launch}..{f.contact}: {f.sent} XOR {f.mask}={f.received}, "
                  f"write {f.old}->{f.new}", flush=True)
            if len(z.hops) == 2:
                a, b = z.hops
                print(f"  Ray 118 receives {a.received}, changes {a.old}->{a.new} "
                      f"and launches {b.sent} at {b.launch}", flush=True)
            if z.old == z.sign:
                previous = z.visit+1
        print(f"Rank {n} has a raw copy at {previous}", flush=True)
