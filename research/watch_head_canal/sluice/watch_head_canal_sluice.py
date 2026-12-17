"""Check Sluice source histories, common geometry and local Rule 30 transport.

The terminal dates come from the Lean proof. Even the shortest full installation
exceeds 10**24 ticks. This script does not allocate or replay that whole row.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program, binary


TABLE = Program(("0000", "1", "01010", ""))
PERIOD = 1 << len("".join(TABLE.rules))


@dataclass(frozen=True)
class Placement:
    index: int
    tick: int
    mouth: int
    travel: int
    release: int
    pin: int
    report: int


def raw(prefix, last):
    if last not in ("0", "1"):
        raise ValueError("last must be a single bit")
    return "".join(x+"000" for x in binary(prefix))+"00"+last


def place(prefix):
    """Use only the prefix, including its length and population."""
    m = len(prefix)
    k = 4*(m+prefix.count("1"))+15
    t = PERIOD*(launch(3*k, "101")-launch(0, raw(prefix, "1")))
    release = 1 << (24*m+65)
    travel = release-t
    pin = 26185+49464*release
    report = 83426+164530*release
    if not 0 < t < release < report:
        raise AssertionError("flight window")
    return Placement(k, t, pin+travel, travel, release, pin, report)


def source(prefix, last):
    """Replay every source command and compare raw launch ranks."""
    p = place(prefix)
    w = raw(prefix, last)
    states = list(TABLE.states(w, p.index))
    marks = [j for j, (phase, tape) in enumerate(states)
             if phase == 3 and tape.startswith("1")]
    if last == "1":
        if marks != [p.index] or states[-1] != (3, "101"):
            raise AssertionError("first marked tape")
        if states[p.index-9] != (2, "100000") or states[p.index-8] != (3, "0000001010"):
            raise AssertionError("second-generation write")
        if PERIOD*(launch(3*p.index, states[-1][1])-launch(0, w)) != p.tick:
            raise AssertionError("launch tick")
    else:
        if marks or len(states) != p.index-11 or states[-1] != (3, ""):
            raise AssertionError("negative exhaustion")
        k = 12*len(prefix)+7
        age = launch(0, w)+p.tick//PERIOD
        if (age >> k) & 63 != 63 or age % (1 << k) != 0:
            raise AssertionError("negative residue")
    return len(states)-1, states[-1]


def moving_band():
    """Verify the 30-site Rule 30 calculation fixing the receiver polarity."""
    bits = "1"+"".join(TABLE.rules)+"1"
    z = int(bits[::-1], 2) << 18
    rows = []
    for t in range(2*PERIOD+1):
        z ^= (z >> 1) | (z >> 2)
        if t % PERIOD == 0:
            rows.append(z)
    if rows != [0x35670000, 0x35670003, 0x35670001]:
        raise AssertionError("moving tap at -18")
    return tuple(rows)


def flight(bit, distance, suffixes):
    """Evolve the full light cone of one port, with a fresh suffix each tick."""
    if bit not in (0, 1) or distance < 0:
        raise ValueError("expected bit and nonnegative distance")
    x = bit << (2*distance)
    tails = iter(suffixes)
    for u in range(distance):
        front = 2*distance-u
        high = next(tails)
        if high < 0:
            raise ValueError("negative suffix")
        x = (x & ((1 << (front+1))-1)) | high << (front+1)
        x = (x << 1) ^ (x | (x >> 1))
    return (x >> distance) & 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prefix", help='binary prefix, e.g. "10" or ""')
    args = parser.parse_args()
    site = place(args.prefix)
    print(site)
    for c in ("0", "1"):
        count, end = source(args.prefix, c)
        print(raw(args.prefix, c), "commands", count, "final", end)
    print("Header band", [hex(x) for x in moving_band()])
    print("Local 256-tick flights", [flight(c, 256, range(256)) for c in (0, 1)])
