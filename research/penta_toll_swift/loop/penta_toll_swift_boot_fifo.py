"""Repeated stationary pickup, three holds and one or three outgoing lamps per sweep."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import bits
from research.penta_toll.eye_latch.penta_toll_eye_latch import STATES
from research.penta_toll.station.penta_toll_station import PACKETS
from research.penta_toll_swift.boot.penta_toll_swift_boot import GROUP, LENGTH, prefix, western, windows
from research.penta_toll_swift.loop.penta_toll_swift_boot_loop import capture
from research.penta_toll_swift.ring.penta_toll_swift_ring import WARMUP, word
from research.general.rule30.rule30 import Row, binary


@lru_cache(maxsize=4)
def west(trip, sweeps, backend):
    """Only the bounded cone is needed, with the same three slots on every sweep."""
    cards = prefix("triple" if trip else "oneLow")*sweeps
    left = capture(western(cards, (None,)*(sweeps+1), backend), backend)
    assert 208-len(left) == -WARMUP-sweeps*GROUP
    return left


def tail(sites):
    """Cell 220 is the first bit. An optional fixed word begins at 221."""
    if any(i < 221 for i in sites):
        raise ValueError("the tail starts at 221")
    east = bytearray(b"0"*(max(sites, default=220)-220))
    for i in sites:
        east[i-221] = 49
    return east.decode()


class Result(NamedTuple):
    pickups: str
    sent: str
    returned: str
    matched: int


def replay(bit, east="", *, sweeps=3, depth=2, trip=False, backend="auto"):
    """Run a single untouched orbit. Include the final pickup after the last emitted group."""
    if sweeps < 1 or not 1 <= depth <= sweeps+1 or bit not in (0, 1):
        raise ValueError("expected a bit, positive sweep count and depth within the pickup word")
    binary(east)
    left = west(trip, sweeps, backend)
    x = Row(left+word(bit, 0)+east, 208-len(left))
    # The 564 cells immediately before the pickup must be identical on every sweep.
    points = [(j*GROUP, -WARMUP, WARMUP+220) for j in range(sweeps+1)]
    points.append((0, 220, 1))
    points.append((WARMUP, 0, 8))
    points.extend((WARMUP+j*LENGTH, 4, 1) for j in range(3*sweeps+1))
    points.extend((WARMUP+j*GROUP+t, i, n) for j in range(sweeps) for t, i, n in windows())
    assert min(i-t for t, i, _ in points) == x.start
    points.sort()
    _, data = sample(x, points, backend)
    raw = dict(zip(points, data, strict=True))
    reads = "".join(raw[j*GROUP, 220, 1] for j in range(sweeps+1))
    assert reads[0] == str(bit)
    sent = ""
    for j, b in enumerate(reads):
        assert raw[j*GROUP, -WARMUP, WARMUP+220] == raw[0, -WARMUP, WARMUP+220]
        t0 = WARMUP+j*GROUP
        assert raw[t0, 0, 8] == bits(PACKETS[STATES[int(b)]], 8)
        assert raw[t0, 4, 1] == b
        if j < sweeps:
            assert raw[t0+LENGTH, 4, 1] == raw[t0+2*LENGTH, 4, 1] == b
            lamps = "".join(raw[t0+t, i, n] for t, i, n in windows()[:9])
            assert lamps == (b*3 if trip else "00"+b)+"0"*6
            sent += lamps[:3] if trip else lamps[2]
    returned = reads[depth:]
    matched = next((k for k, v in enumerate(returned) if v != sent[k]), len(returned))
    return Result(reads, sent, returned, matched)


def markers(stop, backend="auto"):
    """Scan blank east and each single high through stop. Check both initial operands."""
    if stop < 220:
        raise ValueError("expected a site at or east of 220")
    first = {"0": [], "1": []}
    second = {"0": [], "1": []}
    copies = []
    for site in [None, *range(221, stop+1)]:
        east = tail([] if site is None else [site])
        low = replay(0, east, sweeps=2, backend=backend)
        if low.matched < 1:
            continue
        high = replay(1, east, sweeps=2, backend=backend)
        if (low.pickups, high.pickups) == ("000", "111"):
            copies.append(site)
        if high.matched < 1 or low.pickups[1] != high.pickups[1]:
            continue
        b = low.pickups[1]
        first[b].append(site)
        if all(replay(a, east, sweeps=3, backend=backend).matched == 2 for a in range(2)):
            second[b].append(site)
    return copies, first, second


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sites", type=int, nargs="*", help="common high sites east of site 220")
    parser.add_argument("--sweeps", type=int, default=3)
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--triple", action="store_true")
    parser.add_argument("--markers", type=int, help="scan single high sites through this site")
    args = parser.parse_args()
    if args.markers is not None:
        print(markers(args.markers))
        raise SystemExit
    for b in range(2):
        print(replay(b, tail(args.sites), sweeps=args.sweeps, depth=args.depth, trip=args.triple),
              flush=True)
