"""Two small independent ordinary shifts on a live compiled Track branch."""
from collections import deque
from itertools import product

from research.general.orbits.orbits import first, sample
from research.queue_dial.herald.queue_dial_herald import labels
from research.queue_dial.portal.queue_dial_portal import prepare
from research.track.signal.track_signal import body, encode, table
from research.watch_head_canal.solo.watch_head_canal_solo import geometry, install, walk


def lag(ray):
    """The first descending edge following sample zero, skipping the first tick."""
    i = 2 if ray[1] else 3 if not ray[3] else 4 if not ray[4] else 5
    if not ray[0] or not ray[i-1] or ray[i]:
        raise AssertionError("invalid leading pattern")
    return i


def source(b, c, x, v="1", payload="01"):
    raw, _, k = prepare(labels(str(b)+str(c), x), v, payload)
    rules = table(payload)
    q = deque(encode(raw))
    width = len(q)
    header = len("".join(rules))
    scale = 2*((1 << (width+8+k*(header-1)))+2+4*len(x))
    for i in range(k):
        if q.popleft() == "1":
            q.extend(rules[i % 8])
    tape = "".join(q)
    if q.popleft() == "1":
        q.extend(rules[k % 8])
    # Times in units of the half-turn, including the initial ordinary offset.
    early = body(tape)+4+2*scale*k
    gate = 1+2*scale*(k+1)
    end = 1+2*body("".join(q))+5+4*scale*(k+1)
    if int(tape[0]) != (b ^ c) or early % 2 != 1-int(tape[0]):
        raise AssertionError("bad head contact")
    if not early < gate < end-1:
        raise AssertionError("bad capture timing")
    return k, width+header, early, gate


def batch(n):
    keys = set()
    for b, c in product((0, 1), repeat=2):
        dates = set()
        for x in product("01", repeat=n):
            k, level, early, gate = source(b, c, "".join(x))
            keys.add((k, level, gate))
            dates.add(early)
        if len(dates) != 1 << n:
            raise AssertionError("lost a live date")
    if len(keys) != 1:
        raise AssertionError("changed clock parameters")
    return k, level, len(dates), gate.bit_length()+level+k+1


def fixture(rank=6, backend="auto"):
    """Actual period-one rail and receiver. This reduced case omits the Track header."""
    half = 1 << rank
    origin = 1 << (2*half)
    tap = (walk(origin, half) ^ origin).bit_length()-1
    ref = origin >> tap
    edge = (2*half-tap+1)//2
    if edge < 8:
        raise ValueError("need an old edge")
    delay = lag([walk(ref, edge+j) & 1 for j in range(6)])
    tick = 3*half+7
    site, end = geometry(tick, 0)
    for b, c in product((0, 1), repeat=2):
        offset = edge-8+b+delay*c
        x = install(walk(ref, offset), tick)
        high = b ^ c
        early = (1+high)*half-offset
        probe = site-tick+early
        times = [*range(8), early, tick]
        mode, values = sample(x, [(t, site-tick+t, 1) for t in times], backend)
        rise = values.index("1")
        if rise != 8-b-delay*c or values[7] != str(high) or values[-2:] != [str(1-high)]*2:
            raise AssertionError("bad switch waveform")
        late = sample(x, [(tick, site, 1)], backend, flip=(early, probe))[1][0]
        if late == values[-1]:
            raise AssertionError("early edit failed")
        reports = tuple(first(x, "00000", end, backend, site=73, vertical=True, flip=edit)[1]
                        for edit in (None, (tick, site)))
        if reports != ((end-252, None) if high else (None, end-252)):
            raise AssertionError("wrong receiver verdict")
        yield mode, b, c, delay, rise, early, tick, reports


if __name__ == "__main__":
    print("Track", *batch(3))
    for result in fixture():
        print("reduced", *result)
