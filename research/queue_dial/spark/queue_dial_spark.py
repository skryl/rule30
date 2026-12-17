"""One ordinary tick per high switch on an arbitrarily wide compiled Track branch."""
from collections import deque
from itertools import product

from research.general.orbits.orbits import first, sample
from research.queue_dial.portal.queue_dial_portal import prepare
from research.track.signal.track_signal import body, encode, table
from research.watch_head_canal.solo.watch_head_canal_solo import geometry, install, walk


def source(w, v="1", payload="01"):
    raw, _, k = prepare(w, v, payload)
    rules = table(payload)
    q = deque(encode(raw))
    width = len(q)
    header = len("".join(rules))
    scale = 2*((1 << (width+8+k*(header-1)))+len(w))
    for i in range(k):
        if q.popleft() == "1":
            q.extend(rules[i % 8])
    tape = "".join(q)
    if q.popleft() == "1":
        q.extend(rules[k % 8])
    half = 1 << (width+header+k+1)
    early = (body(tape)+4+2*scale*k)*half
    gate = (1+2*scale*(k+1))*half+w.count("1")
    end = (1+2*body("".join(q))+5+4*scale*(k+1))*half
    if int(tape[0]) != w.count("1") % 2 or early//half % 2 != 1-int(tape[0]):
        raise AssertionError("bad head contact")
    if not early < gate < end:
        raise AssertionError("bad capture timing")
    return k, width+header, early, gate


def batch(n):
    """Every label word of a given even width."""
    keys = set()
    dates = set()
    for word in product("01", repeat=n):
        w = "".join(word)
        k, level, early, gate = source(w)
        keys.add((k, level, gate-w.count("1")))
        dates.add(early)
    if len(keys) != 1:
        raise AssertionError("changed clock parameters")
    return k, level, len(dates), gate.bit_length()


def tune(rank, suffix=1):
    """Reduced crystal with a finite eastern suffix and a conservative base period."""
    if rank < 3 or suffix <= 0 or suffix % 2 == 0:
        raise ValueError("need rank ≥3 and a suffix starting with one")
    half = 1 << (rank+suffix.bit_length()-1)
    origin = suffix << (2*half)
    tap = (walk(origin, half) ^ origin).bit_length()-1
    ref = origin >> tap
    if ref & 7:
        raise AssertionError("tap too close")
    near, far, both = (ref ^ i for i in (2, 4, 6))
    if walk(far, half) & 2:
        mask, y = 1, far >> 1
    elif walk(near, half) & 1:
        mask, y = 2, near
    elif walk(far, half) & 1:
        mask, y = 3, far
    else:
        mask, y = 4, both
    if walk(y, half) != (y ^ 1) or y & 1 or not y & 6:
        raise AssertionError("bad half-turn")
    return mask, y


def fixture(rank=7, backend="auto"):
    """The actual receiver on a reduced rail. No Track header in these small rows."""
    half = 1 << rank
    _, rail = tune(rank)
    for weight in range((rank-3)//2+1):
        tick = 3*half+weight
        site, end = geometry(tick, 0)
        x = install(rail, tick)
        high = weight % 2
        early = (1+high)*half
        probe = site-tick+early
        times = [*range(weight+1), early, tick]
        mode, values = sample(x, [(t, site-tick+t, 1) for t in times], backend)
        if values != [str(t % 2) for t in times[:-2]]+[str(1-high)]*2:
            raise AssertionError("bad switch waveform")
        late = sample(x, [(tick, site, 1)], backend, flip=(early, probe))[1][0]
        if late == values[-1]:
            raise AssertionError("early edit failed")
        reports = tuple(first(x, "00000", end, backend, site=73, vertical=True, flip=edit)[1]
                        for edit in (None, (tick, site)))
        if reports != ((end-252, None) if high else (None, end-252)):
            raise AssertionError("wrong receiver verdict")
        yield mode, weight, early, tick, reports


if __name__ == "__main__":
    print("Track", *batch(4))
    for result in fixture():
        print("reduced", *result)
