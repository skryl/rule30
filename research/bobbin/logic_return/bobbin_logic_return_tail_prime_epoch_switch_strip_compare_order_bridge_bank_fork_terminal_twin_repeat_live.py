"""A computed bit survives repeated complements and chooses the physical operation."""

from functools import lru_cache
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_fork_terminal_twin_repeat as repeat
from research.general.orbits.orbits import rewind_moving
from research.general.rule30.rule30 import Row


P, H = repeat.PORT, repeat.H
NEAR, FAR = repeat.D, repeat.FAR
TOGGLES = (58258, 58259, 58260, 58261, 58262, 58263, 58264, 58265, 58266, 58268, 58270, 58271)


@lru_cache(maxsize=1)
def complement():
    bits = repeat.LOCAL
    for j in TOGGLES:
        bits ^= 1 << (j-(P-64))
    ports = []
    for _ in range(32):
        ports.append(((bits >> 64) & 1, (bits >> 65) & 1))
        bits = (bits << 2) ^ ((bits << 1) | bits)
    return tuple("".join(str(pair[j]) for pair in ports) for j in (0, 1))


def waveform(slots):
    """The same idle/complement sequence for all initial data."""
    if not slots or any(s < 32 or s % 32 for s in slots):
        raise ValueError("each interval must be a positive multiple of 32")
    idle = repeat.pulse(".")
    return tuple("".join(
        (complement() if n % 2 else idle)[j]+idle[j]*(s//32-1)
        for n, s in enumerate(slots)
    ) for j in (0, 1))


def initial(west, c, d, suffix=""):
    body = list(repeat.RESTORED+"0")
    body[58285-(P+2)], body[58284-(P+2)] = str(c), str(d)
    return Row(west+"".join(body)+suffix, P+2-len(west))


def controller(c, d, count=8, backend="auto"):
    """Shortened adjacent pulses. Return the raw memory trace from tick three."""
    histories = waveform([32]*count)
    row = initial(repeat.inverse(*histories), c, d)
    if (row[58285], row[58284]) != (c, d):
        raise AssertionError("literal gate")
    windows = [(t, H-t, 1) for t in range(3, 32*count+1)]
    windows += [(t, P+2-t, 15) for t in range(32, 32*count+1, 32)]
    _, cells = repeat.check(row, windows, backend)
    q = 1-(c | d)
    if cells[0] != str(q):
        raise AssertionError("NOR")
    for n, word in enumerate(cells[-count:]):
        q ^= n % 2
        if word != repeat.RESTORED+str(q):
            raise AssertionError(("reload", n, word, q))
    return "".join(cells[:-count])


def compiled(slots, backend):
    west, east = waveform(slots)
    return rewind_moving(west, east, "0", 2*len(west)-1, backend)+east[0]


def replay(z, c, d, slot=360000, backend="auto"):
    """Two numerical visits, a short hold, then the second outgoing contact."""
    row = initial(z, c, d)
    q = 1-(c | d)
    windows = [(3, H-3, 1)]
    for k in range(2):
        end = (k+1)*slot
        j = FAR if q ^ k else NEAR
        windows += [(t, H-t, j-H+1) for t in (end-16, end)]
    # Both possible write times are determined without observing either run.
    for start in (slot, 2*slot+32):
        windows += [(start, NEAR-start, 1), (start, FAR-start, 1)]
        windows += [(start+32, H-start-32, 1), (start+14798, NEAR-start-14798, 1)]
        windows += [(start+85533, FAR-2-start-85533, 2), (start+85534, FAR-start-85534, 1)]
    name, readings = repeat.check(row, windows, backend)
    if readings[0] != str(q):
        raise AssertionError(("gate", q))
    result = []
    for k in range(2):
        bit = q ^ k
        x, y = readings[2*k+1:2*k+3]
        if y[0] != str(bit) or x[:-1] != y[:-1] or x[-1] == y[-1]:
            raise AssertionError(("address", k, bit))
        old, far, newq, near, pair, newfar = readings[5+6*k:11+6*k]
        if int(newq) != 1-bit:
            raise AssertionError(("turn", k))
        if not bit:
            if old != y[-1] or near == old:
                raise AssertionError(("short", old, near))
            result.append((NEAR, int(old), int(near)))
        else:
            if far != y[-1] or pair[1] != "1" or pair[0] == newfar:
                raise AssertionError(("far", far, pair, newfar))
            result.append((FAR, int(far), int(newfar)))
    return name, result


if __name__ == "__main__":
    for a, b in product(range(2), repeat=2):
        print((a, b), "eight compressed contacts", controller(a, b)[:32], flush=True)
    width = 360000
    source = compiled((width, width, 32, 85536), "auto")
    for a, b in product(range(2), repeat=2):
        print((a, b), replay(source, a, b, width), flush=True)
