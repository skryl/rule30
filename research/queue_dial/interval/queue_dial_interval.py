"""One-period switch on a generated Track branch. Full source and reduced physical replay."""
from collections import deque
from itertools import product

from research.general.orbits.orbits import first, sample
from research.queue_dial.depth.queue_dial_depth import age
from research.queue_dial.herald.queue_dial_herald import labels
from research.queue_dial.portal.queue_dial_portal import prepare
from research.track.signal.track_signal import encode, table
from research.watch_head_canal.solo.watch_head_canal_solo import geometry, install, walk


def bracket(f, rank, lo):
    """The endpoints differ. Intermediate values need not be monotone."""
    if f(lo) or not f(lo+(1 << rank)):
        raise ValueError("bad bracket")
    for j in reversed(range(rank)):
        mid = lo+(1 << j)
        if not f(mid):
            lo = mid
    return lo


def calibrate(read, rank):
    """Find 110 in any waveform with half-period 2^rank, rank positive."""
    if rank < 1:
        raise ValueError("need even half-period")
    half = 1 << rank

    def change(i):
        return read(i) ^ (i & 1)

    def missing(i):
        return not (read(i) and read(i+1))

    mid = bracket(change, rank, half if change(0) else 0)
    start = bracket(missing, rank, mid if read(mid) else mid+half)
    if [read(start+i) for i in range(3)] != [1, 1, 0]:
        raise AssertionError("missing 110")
    return start


def replay(word, v="1", payload="01"):
    if not word:
        raise ValueError("need a leading label")
    raw, _, k = prepare(word, v, payload)
    rules = table(payload)
    q = deque(encode(raw))
    width = len(q)
    header = len("".join(rules))
    scale = 2*((1 << (width+8+k*(header-1)))+len(word))
    weight = word[1:].count("1")
    base = weight << (k+1)
    for i in range(k):
        if q.popleft() == "1":
            q.extend(rules[i % 8])
    tape = "".join(q)
    if q.popleft() == "1":
        q.extend(rules[k % 8])
    begin = base+age(k, tape)+((scale*k) << (k+2))
    early = begin+(1 << k)
    capture = ((scale*(k+1)) << (k+2))+1
    end = base+age(k+1, "".join(q))+((scale*(k+1)) << (k+3))
    if not begin < early < capture < end:
        raise AssertionError("wrong active command")
    if (base+early) % (4 << k) != int(tape[0]) << (k+1):
        raise AssertionError("wrong live phase")
    if int(tape[0]) != (weight+int(word[0])) % 2:
        raise AssertionError("missed parity")
    return k, width+header, early, capture, int(tape[0])


def batch(n):
    early = set()
    common = set()
    for b in "01":
        for x in product("01", repeat=n):
            k, level, date, capture, high = replay(labels(b+"0", "".join(x)))
            if high != int(b):
                raise AssertionError("wrong switch")
            common.add((k, level, capture))
            early.add(date)
    if len(early) != 2 << n or len(common) != 1:
        raise AssertionError("collision")
    return k, level, len(early), capture.bit_length()+level


def fixture(rank=4, backend="auto"):
    """Small real period-one reference, same calibration and Canal gate, no Track header."""
    seed = 3 << (1 << rank)
    tap = (walk(seed, 1 << rank) ^ seed).bit_length()-1
    ref = seed >> tap
    phase = calibrate(lambda t: walk(ref, t) & 1, rank)
    tick = (3 << (rank+1))+1
    site, end = geometry(tick, 0)
    for bit, tail in product((0, 1), repeat=2):
        initial = walk(ref, phase+(tail << rank)+bit)
        x = install(initial, tick)
        high = bit ^ tail
        date = (2 << rank) if bit == 0 else (1 << rank)
        point = site-tick+date
        windows = [(0, site-tick, 1), (date, point, 1), (tick, site, 1)]
        mode, values = sample(x, windows, backend)
        if values != [str(1-tail), str(1-high), str(1-high)]:
            raise AssertionError("wrong moving voltage")
        late = sample(x, windows, backend, flip=(date, point))[1][-1]
        if late == values[-1]:
            raise AssertionError("early edit failed")
        reports = tuple(first(x, "00000", end, backend, site=73, vertical=True, flip=edit)[1]
                        for edit in (None, (tick, site)))
        if reports != ((end-252, None) if high else (None, end-252)):
            raise AssertionError("wrong receiver verdict")
        yield mode, bit, tail, date, tick, reports


if __name__ == "__main__":
    print("Track", *batch(3))
    for result in fixture():
        print("reduced", *result)
