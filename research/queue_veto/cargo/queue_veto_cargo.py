"""Check source accounting, a retained moving strip and the local alarm.

The enormous scheduled flight is a Lean theorem. The moving strip can
be checked for the least member by exhausting its period, and the
receiver separately by replaying a short return on its true suffix.
"""
from itertools import product
from math import prod

from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.wire.queue_veto_wire import age, body
from research.general.rule30.rule30 import Program, Row, binary


PROGRAM = Program(("0", "1", "", "0001"))


def make(data, flag, s, t):
    if flag not in (0, 1):
        raise ValueError("expected a terminal bit")
    payload = "".join("00"+b+"0" for b in binary(data))+"000"+str(int(flag))
    cells = "".join(("10" if b == "0" else "01")+str(int(f))+"0"
                    for b, f in zip(payload, (s, t)+(0,)*(len(payload)-2)))
    return cells, payload, age(len(cells), payload)-age(0, cells)


def pair(data):
    """Choose a common inert trim that works on both branches."""
    for s, t in ((0, 0), (1, 0), (0, 1)):
        branches = tuple(make(data, b, s, t) for b in range(2))
        if all(u % 13 for _, _, u in branches):
            return branches
    raise AssertionError("no usable trim")


def schedule(data, flag):
    """Replay ordinary CTS commands through drain or a complete return."""
    if flag not in (0, 1):
        raise ValueError("expected a terminal bit")
    cells, payload, bill = pair(data)[int(flag)]
    k, r = len(cells), len(cells)+len(payload)
    states = list(PROGRAM.states(cells, r+4))
    if states[k] != (0, payload) or k != 4*len(payload):
        raise AssertionError("wrong generated tape")
    if flag:
        if any(states[j] != (0, "0001") for j in (r-4, r, r+4)):
            raise AssertionError("lost return")
    elif len(states) != r+1 or states[-1] != (0, ""):
        raise AssertionError("wrong drain")
    spent = 0
    writes = []
    for i, (phase, tape) in enumerate(states[:-1]):
        high = tape[0] == "1"
        emit = PROGRAM.rules[phase] if high else ""
        if emit and i < k:
            writes.append(emit)
        spent += ((1 if high else 3) << i) + (body(emit) << (i+1+len(tape)))
        if spent != age(i+1, states[i+1][1])-age(0, cells):
            raise AssertionError("wrong duration")
        if i+1 == k and (writes != list(payload) or spent != bill):
            raise AssertionError("wrong writes or cost")
    if not flag and spent > 5*bill:
        raise AssertionError("late drain")
    if not (1 << r <= bill <= 5 << r and bill % 2 and bill % 13):
        raise AssertionError("wrong price range or residue")
    return cells, payload, bill


def appointments(n):
    """A physical date and the exact stride for each member of a width."""
    if n < 0:
        raise ValueError("negative width")
    bills = {("".join(flags), b): schedule("".join(flags), b)[2]
             for flags in product("01", repeat=n) for b in range(2)}
    scale = prod(bills.values())
    strides = {p: 32*(scale//u) for p, u in bills.items()}
    for p, u in bills.items():
        if strides[p] % 64 != 32 or not strides[p] % 13 or strides[p]*u != 32*scale:
            raise AssertionError("unsynchronized")
    return 32*scale, strides


def strip(rank, base_age, scale):
    """Exhaust one closed moving strip, with site -122 as the low bit.

    Break points are in units of 32 ticks. Clip *only* on the west.
    No exterior values to the west participate in this update.
    """
    half = 1 << rank
    period = 2*half
    z = base_age % period
    ages = (z, (z+half) % period)
    loads = tuple((t-scale) % period for t in ages)
    origin = (0x22 << 122) | int(wall(0)[:122], 2)
    x, t, samples = origin, 0, {}
    for end in sorted({0, 1, half, period, *ages, *loads}):
        for _ in range(32*(end-t)):
            x ^= (x >> 1) | (x >> 2)
        samples[end] = x
        t = end
    shift = (samples[half] ^ origin).bit_length()-1
    if not 0 <= shift < 122 or (x ^ origin) >> shift:
        raise AssertionError("bad rank or insufficient strip")
    if any(row >> 122 != 0x22 for row in samples.values()):
        raise AssertionError("unstable header")
    if any((samples[u] ^ samples[v]) >> shift != 1 for u, v in (ages, loads)):
        raise AssertionError("expected a single differing tap above the cut")
    lift = (samples[z] >> shift) & 1
    high = samples[ages[lift]] >> shift
    if high & 1 or samples[ages[1-lift]] >> shift != high+1:
        raise AssertionError("terminal polarity")
    return shift-122, f"{high >> 1:0{127-shift}b}"[::-1]


def respond(suffix, flag, backend="auto", *, veto=False):
    """Replay the actual suffix with two return hops instead of date+1."""
    if flag not in (0, 1) or (flag and veto):
        raise ValueError("bad contact")
    patch = f"{STOCK | int(flag) << 30:031b}"[::-1]+binary(suffix)
    row = Row(patch, 83, wall(PHASE), "0")
    due = 72+2*129
    mode, out = sample(row, [(t, 0, 2) for t in range(due+16)], backend,
                       flip=(0, 113) if veto else None)
    alarm = next((i for i, bits in enumerate(out) if bits == "01"), None)
    miss = next((t for t in range(13, len(out)) if out[t][0] != out[t-13][0]), None)
    expected = (None, None) if flag or veto else (due, due+1)
    if (alarm, miss) != expected:
        raise AssertionError((alarm, miss))
    return mode, alarm, miss


if __name__ == "__main__":
    date, strides = appointments(0)
    cells, payload, _ = schedule("", 0)
    tap, suffix = strip(len(cells)+len(payload), age(len(cells), payload), date//32)
    print("date", date, "strides", strides, "tap", tap, "suffix", suffix)
    for bit, edit in ((0, False), (1, False), (0, True)):
        print(bit, edit, *respond(suffix, bit, veto=edit))
