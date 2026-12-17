"""Check Dial Train's source, timing and one-cell Canal response.

The rank-580+ installer is symbolic. The native replay exercises the
stationary reference in all thirteen residue classes. Assigning a high
to the passing low is a diagnostic, not an ordinary Queue write.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.queue_dial.overview.queue_dial import TABLE
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET
from research.watch_head_canal.needle.watch_head_canal_needle import age


def tape(xs, short):
    if any(b not in "01" for b in xs):
        raise ValueError("nonbinary input")
    return "".join(b+"0" for b in xs)+("1" if short else "10")


def step(k, w):
    if not w:
        return ""
    return w[1:]+(TABLE[k % 2] if w[0] == "1" else "")


@dataclass(frozen=True)
class Timing:
    rank: int
    written: int
    contact: int
    pin: int
    report: int


def schedule(xs):
    """Closed form for the selected contact. No physical row is allocated."""
    w = tape(xs, True)
    issued = xs.count("1")+1
    t = 2*(age(len(w), "10"*issued)-age(0, w))
    return Timing(len(w)+1, issued, t, 41*(t+7)+6, t+32+129*(t+7))


def check_source(xs):
    d = schedule(xs)
    k = d.rank-1
    train = "10"*d.written
    if d.contact < (16 << k):
        raise AssertionError("age bound")
    for short in (False, True):
        w = tape(xs, short)
        initial = age(0, w)
        written = 0
        previous = -1
        for i in range(k):
            if not w or (i % 2 and w[0] == "1"):
                raise AssertionError("earlier mark or exhaustion")
            stamp = 2*(age(i, w)-initial)
            if stamp <= previous:
                raise AssertionError("launch order")
            previous = stamp
            written += w[0] == "1"
            w = step(i, w)
        if written != d.written or w != ("" if short else "0")+train:
            raise AssertionError("generated tape")
        t = 2*(age(k, w)-initial)
        if short:
            if t != d.contact:
                raise AssertionError("wrong contact")
            for i in range(k, k+len(train)):
                if not w:
                    raise AssertionError("early drain")
                w = step(i, w)
            if w:
                raise AssertionError("did not drain")
        else:
            if t <= d.contact or step(k+1, step(k, w)) != w:
                raise AssertionError("late miss or live cycle")
            if initial+d.contact//2 != age(k, "01"+train[2:]):
                raise AssertionError("raw parse")
    return d


def geometry(offset):
    """The coordinate is minus the reference tap. Taps need not be evaluated."""
    if offset < 568:
        raise ValueError("insufficient depth")
    m = 2+(offset+6) % 13
    t = offset+6-41*m
    if (8+t+m) % 13 != 6:
        raise AssertionError("phase")
    return t, 6-41*m, 31+129*(14-m)


def phase(t):
    return "".join(str((z >> (t % 13)) & 1) for z in COLUMNS)


def replay(offset, backend="auto"):
    """Turn a natural zero into a one on a diagnostic reference copy."""
    t, pin, delay = geometry(offset)
    edge = Row(f"{23992:b}"[::-1], 1, phase(8))
    end = t+delay
    windows = [(i, -574, 17) for i in range(end+2)]
    _, bit = sample(edge, [(t, pin, 1)], backend)
    if bit != ["0"]:
        raise AssertionError("natural cell")
    for flip in (None, (t, pin)):
        name, rows = sample(edge, windows, backend, flip=flip)
        first = next((i for i, row in enumerate(rows) if row.startswith("01")), None)
        bits = "".join(row[0] for row in rows)
        if flip:
            if first != end or bits.find("000") != end-1 or int(rows[end][1:][::-1], 2) != PACKET:
                raise AssertionError("packet")
        elif first is not None or "000" in bits:
            raise AssertionError("reference")
    return name


def gate(block, backend="auto"):
    """Isolate the trigger with a completely new eastern suffix after 47 bits."""
    if any(x not in "01" for x in block):
        raise ValueError("nonbinary suffix")
    medium = phase(6)
    data = medium[::-1][:47]
    data = data[:5]+"1"+data[6:]
    row = Row(data+block, 1, medium)
    name, traces = sample(row, [(t, 0, 17) for t in range(32)], backend)
    if any(s.startswith("01") for s in traces[:-1]) or int(traces[-1][::-1], 2) != 2*PACKET:
        raise AssertionError("local launch")
    return name


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--digits", default="101"*97)
    args = parser.parse_args()
    d = check_source(args.digits)
    for i in range(13):
        runner = replay(568+i, args.backend)
    gate("01101"*128, args.backend)
    print(f"source rank {d.rank}, {d.written} writes, contact tick has "
          f"{d.contact.bit_length()} binary digits")
    print(f"{runner} checked all 13 diagnostic phase classes")
