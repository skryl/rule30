"""Replay all leading halving rounds on an ordinary finite Rule 30 row."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.track.kiln.track_kiln import source
from research.track.signal.track_signal import encode


def clock(k):
    return 51 + 84*k


def depth(i, bound):
    return min((i & -i).bit_length()-1, bound) if i else bound


def pitch(d):
    return 2*clock(2*d+2)+56


def place(d, i, r):
    return pitch(d)*(12*i+r+1)-40


def preload(t, width, command=1 << 15):
    """Initial western cells in increasing spatial order.

    In the westbound frame, bit n on this half-line is at -1-n.
    Work back t ticks from a fixed word, using zero boundary bits.
    No letter or simulated tag command is used here.
    """
    data = bytearray((command >> i) & 1 for i in range(width))
    for _ in range(t):
        prev = bytearray(width)
        for j in range(2, width):
            prev[j] = data[j-2] ^ (prev[j-1] | prev[j-2])
        data = prev
    return "".join(map(str, reversed(data)))


@lru_cache(maxsize=256)
def west(d, h):
    return preload(clock(2*h+1), pitch(d)-40)


def board(w, d):
    """The finite layout used by TrackBrake.load, with both tails zero."""
    if d < 0:
        raise ValueError("negative depth")
    lanes = []
    for i, a in enumerate(binary(w)):
        command = west(d, depth(i, d+1))
        for r in range(12):
            lanes.append(command + str(int(r == 2+int(a))) + "0"*39)
    return Row("".join(lanes))


def decode(windows):
    """Collect both banks without using a sweep number or predicted subset."""
    if len(windows) % 12:
        raise ValueError("incomplete slot")
    results = []
    for i in range(0, len(windows), 12):
        z = windows[i:i+12]
        carrier = "".join(s[0] for s in z)
        x = "".join(s[28] for s in z[2:10])
        y = "".join(s[36] for s in z)
        if sorted([carrier, "0"*12]) != sorted(["00"+x+"00", y]):
            raise AssertionError(("two banks", carrier, x, y))
        results.append("".join(word for word in (x, y) if "1" in word))
    return tuple(results)


@dataclass(frozen=True)
class Visit:
    tick: int
    pops: int
    cursor: int
    tape: str
    slots: tuple[str, ...]


def replay(w, d, *, payload="01", backend="auto"):
    """The independent source execution is consulted only after sampling."""
    if d < 0 or len(w) % (1 << d):
        raise ValueError("the input length must be a multiple of 2^d")
    x = board(w, d)
    ticks = [clock(k) for k in range(2*d+3)]
    inlet = "".join(str(x[place(d, i, r)]) for i in range(len(w)) for r in range(2, 10))
    if inlet != encode(w):
        raise AssertionError(("inlet", inlet))
    width = 12*len(w)
    windows = [(t, place(d, i, r)+3-t, 37) for t in ticks
               for i in range(len(w)) for r in range(12)]
    _, raw = sample(x, windows, backend) if windows else (backend, [])
    measured = [decode(raw[k*width:(k+1)*width]) for k, _ in enumerate(ticks)]
    visits = []
    for t, slots, expected in zip(ticks, measured, source(w, 2*d+2, payload), strict=True):
        pops, cursor, tape = expected
        if "".join(slots) != tape:
            raise AssertionError(("source mismatch", t, slots, tape))
        visits.append(Visit(t, pops, cursor, tape, slots))
    return tuple(visits)


def intervention(w, d, i, k, *, backend="auto"):
    """Diagnose a live transfer. The unedited row is replayed separately."""
    if not 0 <= i < len(w) or not 0 <= k < 2*d+2 or k >= 2*depth(i, d+1)+1:
        raise ValueError("a surviving letter and a live transfer are required")
    x = board(w, d)
    z = place(d, i, 2+int(w[i]))
    sites = [(t, z+3-t, 37) for t in (clock(k), clock(k+1))]
    def watch(flip):
        _, readings = sample(x, sites, backend, flip=flip)
        return tuple(s[0]+s[28]+s[36] for s in readings)
    normal = watch(None)
    test = watch(sites[0][:2])
    if set(normal) != {"110", "101"} or test != (normal[0], "000"):
        raise AssertionError((normal, test))
    return normal, test


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("w")
    ap.add_argument("d", type=int)
    ap.add_argument("--payload", default="01")
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--cut", type=int, nargs=2, metavar=("LETTER", "SWEEP"))
    args = ap.parse_args()
    rows = replay(args.w, args.d, payload=args.payload, backend=args.backend)
    print("tick  pops  cursor  tape-length  occupied-slots")
    for row in rows:
        print(row.tick, row.pops, row.cursor, len(row.tape), sum(map(bool, row.slots)))
    if args.cut is not None:
        print("ordinary and diagnostic", *intervention(args.w, args.d, *args.cut,
                                                       backend=args.backend))
