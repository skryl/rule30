"""Replay the halving rounds, the first variable append and its read."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.track.brake.track_brake import (
    Visit, clock, depth, pitch, place, preload, west,
)
from research.track.kiln.track_kiln import source
from research.track.signal.track_signal import encode


# Indexed by enable and retain. Bit zero is at site -80 in the travelling frame.
MASKS = (
    (0x306CCCC4E8, 0),
    (0x27D1B6809B57E1F9, 0x27D1B6BA8E746FF5),
)


def switch(d):
    return clock(2*d+2)


@lru_cache(maxsize=256)
def station(d, enable, retain):
    stamp = int(f"{MASKS[enable][retain]:080b}"[::-1], 2)
    return preload(switch(d), pitch(d+1)-40, stamp)


def board(w, d, payload="11"):
    if payload not in ("1", "11") or d < 0:
        raise ValueError("payload 1 or 11 and nonnegative depth required")
    lanes = []
    for i, a in enumerate(binary(w)):
        h = depth(i, d+1)
        for r in range(12):
            if h <= d:
                lead = west(d+1, h)
            else:
                lead = station(d, r == 3 and payload == "11", (i >> (d+1)) & 1)
            lanes.append(lead + str(int(r == 2+int(a))) + "0"*39)
    return Row("".join(lanes))


def pins(window):
    # Carrier, first X, first Y, second Y, second X.
    return "".join(window[j] for j in (0, 28, 36, 8, 29))


def trim(word):
    return word if "1" in word else ""


def pack(readings):
    if len(readings) != 12:
        raise ValueError("twelve lanes required")
    carrier, x, y, y2, x2 = ("".join(s) for s in zip(*readings, strict=True))
    if carrier != y and carrier != x:
        raise AssertionError(("bad carrier", carrier, x, y))
    return trim(x[2:10]) + trim(x2[2:10]) + trim(y[:8]+trim(y2[:8])+y[8:])


def replay(w, d, *, payload="11", backend="auto"):
    """All lanes are sampled every time, even those that were erased."""
    if d < 0 or len(w) % (2 << d) != (1 << d):
        raise ValueError("the length must equal 2^d times an odd number")
    x = board(w, d, payload)
    ticks = [clock(k) for k in range(2*d+3)] + [switch(d)+20, switch(d)+40]
    inlet = "".join(str(x[place(d+1, i, r)]) for i in range(len(w)) for r in range(2, 10))
    if inlet != encode(w):
        raise AssertionError(("inlet", inlet))
    windows = [(t, place(d+1, i, r)+3-t, 37) for t in ticks
               for i in range(len(w)) for r in range(12)]
    _, frames = sample(x, windows, backend)
    measured = [pins(window) for window in frames]
    slots = [pack(measured[j:j+12]) for j in range(0, len(measured), 12)]
    snapshots = [tuple(slots[i:i+len(w)]) for i in range(0, len(slots), len(w))]
    visits = []
    for t, row, (pops, cursor, tape) in zip(ticks, snapshots, source(w, 2*d+4, payload),
                                           strict=True):
        if "".join(row) != tape:
            raise AssertionError(("source mismatch", t, row, tape))
        visits.append(Visit(t, pops, cursor, tape, row))
    return tuple(visits)


def probes(w, d, i, *, backend="auto"):
    """Probe an extended retained slot on separate copies of one physical row."""
    if d < 0 or i < 0 or not i % 2 or binary(w)[i << (d+1):][:1] != "1":
        raise ValueError("need odd i and a one at input index 2^(d+1) i")
    x = board(w, d, "11")
    z = place(d+1, i << (d+1), 3)
    t = switch(d)
    windows = [(s, z+3-s, 37) for s in [t, t+20, t+40]]
    def run(changes):
        _, rows = sample(x, windows, backend, flips=changes)
        return tuple(pins(r) for r in rows)
    ordinary = run([])
    if ordinary != ("11000", "10110", "11001"):
        raise AssertionError(("normal path", ordinary))
    early = run([(t, z+3-t)])
    if early[1] != "00000":
        raise AssertionError(("carrier", early))
    pairs = {}
    for c, f in product("01", repeat=2):
        changes = [(t+20, z+j-(t+20)) for j, b in ((3, c), (11, f)) if b == "0"]
        final = run(changes)[-1]
        if final != c+c+"00"+f:
            raise AssertionError(("pair", c, f, final))
        pairs[c+f] = final
    return ordinary, early[1], pairs


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w")
    parser.add_argument("d", type=int)
    parser.add_argument("--payload", default="11", choices=("1", "11"))
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--probe", type=int, help="test a retained slot on the 11 program")
    args = parser.parse_args()
    rows = replay(args.w, args.d, payload=args.payload, backend=args.backend)
    print("tick  pops  cursor  tape-length  occupied-slots")
    for row in rows:
        print(row.tick, row.pops, row.cursor, len(row.tape), sum(map(bool, row.slots)))
    print("last tape", rows[-1].tape)
    if args.probe is not None:
        print("11 program diagnostics", *probes(args.w, args.d, args.probe, backend=args.backend))
