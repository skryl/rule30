"""Independent finite replays of the two-cell Canal aperture.

The reduced runs start at departure and use only the short patch for
the channel. The input clock and the all-time claims are proved in Lean.
"""
from functools import lru_cache
from itertools import product

from research.coupler.overview.coupler import PHASE, STOCK, WALL
from research.general.orbits.orbits import cone, sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET


@lru_cache(maxsize=64)
def approach(span):
    """Invert the desired contact, with a high on the inverter ray."""
    if span < 2:
        raise ValueError("flight must allow at least one intermediate tick")
    hub = 41*(span+1)
    plate = Row(f"{STOCK | (1 << 30):031b}"[::-1], hub+1, WALL)
    bits = list(map(int, cone(plate, span-532, hub+32)))
    for _ in range(span):
        b = c = 0
        for i in reversed(range(len(bits))):
            b, c = bits[i] ^ (b | c), b
            bits[i] = b
    # At launch the inverter is one followed eastward by a blank strip.
    if bits[-1] != 1 or "".join(map(str, bits[:533])) != wall(PHASE+1)[::-1]:
        raise AssertionError("bad inverse strip")
    return "".join(map(str, bits[533:]))+"0"*(2*span-2)


def install(span, bit, suffix=""):
    if bit not in (0, 1):
        raise ValueError("expected a bit")
    return Row(approach(span)+str(int(bit))+"0"+suffix, 1, wall(PHASE+1))


def replay(span, bit, *, at=None, pair=None, suffix="", backend="auto"):
    """Check both columns each tick. Edits occur just after sampling."""
    row = install(span, bit, suffix)
    links = span+1
    hub = 41*links
    lead = hub+30+span
    due = span+72+129*links
    changes = []
    accepted = bool(bit)
    if at is not None:
        if not 0 <= at < span or pair not in ("00", "01", "10", "11"):
            raise ValueError("expected two cells and a tick in the corridor")
        original = str(int(bit))+str(int(bit and at > 0))
        changes = [(at, lead-at+i) for i in range(2) if original[i] != pair[i]]
        accepted = "1" in pair
    elif pair is not None:
        raise ValueError("missing replacement tick")
    windows = [(t, 0, 2) for t in range(due+15)]
    windows.extend((t, lead-t, 2) for t in range(span))
    windows.extend([(span, hub+1, 31), (due, 1, 16)])
    windows.sort()
    mode, data = sample(row, windows, backend, flips=changes)
    seen = dict(zip(windows, data))
    for t in range(span):
        bits = str(int(bit))+str(int(bit and t > 0))
        if at is not None and t > at:
            bits = pair[0]+str(int(accepted))
        if seen[t, lead-t, 2] != bits:
            raise AssertionError(("front", t))
    expected = STOCK | (int(not accepted) << 30)
    if int(seen[span, hub+1, 31][::-1], 2) != expected:
        raise AssertionError("contact")
    trace = [seen[t, 0, 2] for t in range(due+15)]
    first = next((t for t, w in enumerate(trace) if w == "01"), None)
    miss = next((t for t in range(13, len(trace)) if trace[t][0] != trace[t-13][0]), None)
    if (first, miss) != ((due, due+1) if accepted else (None, None)):
        raise AssertionError("wrong report")
    if accepted and int(seen[due, 1, 16][::-1], 2) != PACKET:
        raise AssertionError("packet")
    return mode, first


if __name__ == "__main__":
    for span in (2, 7, 19, 33):
        count = 0
        for bit, suffix in product(range(2), ("", "1011101")):
            engine, _ = replay(span, bit, suffix=suffix)
            count += 1
            for at, pair in product(range(span), ("00", "01", "10", "11")):
                replay(span, bit, at=at, pair=pair, suffix=suffix)
                count += 1
        print(engine, "flight", span, "replays", count, flush=True)
