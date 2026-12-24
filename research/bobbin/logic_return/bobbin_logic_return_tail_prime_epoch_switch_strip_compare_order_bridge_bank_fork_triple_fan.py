"""Replay the 96-cell truth traces and an eight-way remote write."""

from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork as fork


bank = fork.bank
rail = fork.rail
INPUTS = ((0, 0), (1, 0), (0, 1), (1, 1))
TARGET = 87867
SETTLE = 176768
LAG = (TARGET-402)//2


def row(r, s, extra=0):
    """Initial state in moving coordinates, on blank backgrounds."""
    if (r, s, extra) not in fork.TRIPLES:
        raise ValueError("binary operands required")
    value = 0x2473
    for _ in range(4*r+8*s+16*extra):
        value = (value << 2) ^ (value | (value << 1))
    return bank.Row(f"{value:b}"[::-1])


def grid(*, backend="auto"):
    """Recover every time offset directly from four ordinary runs."""
    windows = [(t, -t, 592) for t in range(752, 752+111)]
    data = []
    for r, s in INPUTS:
        engine, raw = bank.sample(row(r, s), windows, backend)
        if raw[:-16] != raw[16:]:
            raise AssertionError("lower prefix return")
        data.append(raw)
    picks = {}
    for start in (400, 401):
        for shift in range(16):
            times = {}
            for d in range(96):
                # Order 00, 10, 01, 11 from the least significant bit.
                word = sum(int(raw[shift+d][start+2*d]) << i for i, raw in enumerate(data))
                times.setdefault(word, d)
            if len(times) != 16:
                raise AssertionError(("incomplete truth table", start, shift))
            picks[start, shift] = tuple(times[k] for k in range(16))
    return engine, picks


def first(r, s, extra=0, *, backend="auto"):
    windows = rail.path(32, 400, 522)
    engine, raw = bank.sample(row(r, s, extra), windows, backend)
    a = rail.read(32, 400, 522, raw)
    if (a.sent, a.mask, a.old, a.new) != (r, 0, s, r ^ s):
        raise AssertionError("first flight")
    return engine, a


@dataclass(frozen=True)
class Plan:
    launch: int
    contact: int
    adjustments: tuple


def plan(*, backend="auto"):
    """Find the earliest nonlinear operation on the reference orbit."""
    windows = []
    for t in range(SETTLE, SETTLE+33):
        if t in (SETTLE, SETTLE+16, SETTLE+32):
            windows.append((t, -t, TARGET+1))
        if t < SETTLE+32:
            windows.extend([(t, 400-t, 1), (t, TARGET-2-t, 3)])
    engine, raw = bank.sample(row(0, 0), windows, backend)
    a, b, c = raw[0], raw[33], raw[66]
    if a != c or fork.first(a, b) != TARGET:
        raise AssertionError("first complement and prefix return")
    frames = raw[1:33]+raw[34:66]
    send = tuple(map(int, frames[::2]))
    pulse, guard, old = zip(*(map(int, text) for text in frames[1::2]))
    if any(guard) or any(old[t] ^ pulse[t] != old[(t+1) % 32] for t in range(32)):
        raise AssertionError("receiver dynamics")
    origin = 16*(TARGET-1)
    at = next(u for u in range(origin, origin+16)
              if send[u % 32] != send[(u+4) % 32] and
              sum(pulse[(u+LAG+4*k) % 32] for k in range(4)) % 2)
    v = at+LAG
    base = tuple(old[(v+4*k) % 32] for k in range(4))
    return engine, Plan(at, v, base)


def play(p, r, s, c, *, backend="auto"):
    """Record the two consecutive launches at 403 and 405 and every mask."""
    if (r, s, c) not in fork.TRIPLES:
        raise ValueError("binary operands required")
    extra = p.adjustments[r+2*s] ^ c
    shift = 32*((p.launch-1-SETTLE)//32)
    u, v = p.launch-shift, p.contact-shift
    # Actual trajectory up to a verified prefix period, starting at t=0.
    prior = [(t, 400-t, 4) for t in (u-1, u)]
    flight = rail.path(403, TARGET, v)
    repeat = [(v+16, TARGET-2-v-16, 3), (v+17, TARGET-v-17, 1)]
    engine, raw = bank.sample(row(r, s, extra), prior+flight+repeat, backend)
    leg = raw[len(prior):-len(repeat)]
    a = rail.read(403, TARGET, v, leg)
    b = rail.read(405, TARGET, v, leg[1:])
    value = r & (1-s)
    control = 1-value
    if (int(raw[0][0]), int(raw[0][3]), int(raw[1][0]), int(raw[1][3])) != (
            1-s, r ^ s, r ^ s, (1-r) & (1-s)):
        raise AssertionError("active latch operands")
    if (a.sent, a.mask, b.sent, b.mask) != (value, 1, control, 0):
        raise AssertionError("nonlinear launch")
    if (b.received, b.old, b.new) != (control, c, c ^ control):
        raise AssertionError("eight-way write")
    if raw[-2:] != [f"{control}0{1-c}", str(1-b.new)]:
        raise AssertionError("complementary target")
    return engine, extra, a, b


if __name__ == "__main__":
    name, table = grid()
    print(name, "complete truth traces", len(table), "offsets", 16*len(table), flush=True)
    name, schedule = plan()
    print(name, schedule, flush=True)
    for x, y, z in fork.TRIPLES:
        name, bit, left, right = play(schedule, x, y, z)
        first(x, y, bit)
        print(name, x, y, z, "extra phase", bit, left, right, flush=True)
