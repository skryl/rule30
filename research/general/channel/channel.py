"""Check transitions with variable register and packet widths on A/B wires."""
from research.general.packets.relay import evolve, expand, loss, packed
from research.general.rule30.rule30 import Row
from research.general.counted.wire import A, B

SEAMS = ((A+A)[-24:], (A+B)[-24:], (B+B)[-24:], (B+A)[-24:])


def certify(word, source, target, ticks):
    """Every 12 ticks the incoming packets must still see a valid seam.

    Track the guaranteed prefix in three-tick steps. The lookup in loss()
    quantifies over all 64 assignments immediately to the right of it.
    """
    assert ticks >= 0 and ticks % 12 == 0
    packet = expand(word)
    for seam in SEAMS:
        wire = seam+packet
        assert wire[-24:] in SEAMS
        assert (evolve(packed(wire), 12) ^ packed(wire)) & ((1 << len(packet))-1) == 0
        n, x = len(wire+source), packed(wire+source)
        for t in range(3, ticks+1, 3):
            assert n >= 6
            n -= loss(x >> (n-6) & 63)
            x = evolve(x, 3)
            if t % 12 == 0:
                assert n >= 24 and x & ((1 << 24)-1) == packed(seam)
        out = seam+target
        assert n >= len(out) and x & ((1 << len(out))-1) == packed(out)


def encode(source, packets, site=0, right="0", repeat=False):
    """Follow the packet order in time. Encode each packet in site order."""
    text = expand("".join(reversed(packets)))
    if repeat:
        return Row(source, site, text[::-1], right)
    return Row(text+source, site-len(text), B[::-1], right)


def observe(row, windows, flip=None, *, flips=()):
    """Read the exact orbit. All changes apply after samples at their tick."""
    windows = list(windows)
    changes = sorted([*flips] + ([] if flip is None else [flip]), reverse=True)
    points = windows + [(t, j, 1) for t, j in changes]
    if not points:
        return
    left = min(site-t for t, site, _ in points)
    stop = max(site+w+t for t, site, w in points)
    x = packed("".join(str(row[i]) for i in range(left, stop)))
    clock = 0
    for t, site, width in windows:
        if t < clock:
            raise ValueError("sample ticks must be nondecreasing")
        while changes and changes[-1][0] < t:
            tick, j = changes.pop()
            x = evolve(x, tick-clock) ^ (1 << (j-left-tick))
            clock = tick
        x = evolve(x, t-clock)
        start = site-left-t
        yield f"{(x >> start) & ((1 << width)-1):0{width}b}"[::-1]
        clock = t
