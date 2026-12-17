"""A moving clock that keeps reading after the eight-rule source empties.

The replay uses the physical Rule 30 orbit of the adjacent pair. Bits
are sampled from real moving rays, independently of the comparison queue.
Only the first 128 rays are retained, an exact closed region in this frame.
"""

from dataclasses import dataclass

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.general.rule30.rule30 import binary
from research.track.beacon.track_beacon import distance, walk


def number(tape):
    return int(binary(tape)[::-1] or "0", 2)


def age(k, tape):
    return (3 + 2*number(tape)) << k


def width(left):
    """Read the width of an X word from the installed patch boundary."""
    n = ((-1-left)//2 - 3)//2
    return 8*((n.bit_length()+7)//8)


@dataclass(frozen=True)
class Reading:
    command: int
    tick: int
    site: int
    high: bool
    snapshot: int
    probes: str


def read(tape, rules, count, *, start=0, loss=lambda k: 0, retry=lambda k: 0):
    """Replay in the moving frame, from a known opening at raw phase start.

    Each sample is evolved at its literal time, without period reduction.
    The snapshot dates describe a second reading of this same orbit.
    The initial extent may be supplied for non-X terminal fixtures.
    """
    if count < 0 or count > 8 or not rules:
        raise ValueError("this literal replay handles zero to eight commands")
    initial = age(0, tape)
    row = walk(3, initial)
    elapsed = missed = 0
    extent = len(tape)
    last = 0
    for k in range(count):
        lost, attempt = loss(k), retry(k)
        if min(lost, attempt) < 0:
            raise ValueError("missed samples and retry indices must be nonnegative")
        missed += lost
        tick = elapsed + (1 << k) + (missed << (k+2))
        if tick <= last:
            raise AssertionError("noncausal retry")
        last = tick
        head = walk(row, tick)
        high = bool((head >> distance(k+1)) & 1)
        day = elapsed + (16381 << k) + (attempt << (k+14))
        parallel = walk(row, day)
        probes = "".join(str((parallel >> distance(k+i+1)) & 1) for i in range(13))
        yield Reading(k, tick, tick-distance(k+1), high, day, probes)
        written = rules[(start+k) % len(rules)] if high else ""
        elapsed += ((1 if high else 3) << k) + (number(written) << (extent+1))
        extent += len(written)


def verify(tape, rules, count, **options):
    """Compare actual moving contacts to an ordinary CTS with sticky empty."""
    records = list(read(tape, rules, count, **options))
    heads = []
    for j in range(count+12):
        heads.append(tape[:1] == "1")
        if tape:
            tail = rules[(j+options.get("start", 0)) % len(rules)] if heads[-1] else ""
            tape = tape[1:]+tail
    for r in records:
        if (r.high != heads[r.command] or
                ("1" in r.probes) != any(heads[r.command:r.command+13])):
            raise AssertionError((r, heads))
    return records


def main():
    rules = track("00100").program.rules
    for name, tape, start in [("initial X0", encode("0"), 0),
                              ("terminal pulse", "1"+"0"*9, 6),
                              ("exhausted", "", 0)]:
        print(name)
        for result in verify(tape, rules, 3, start=start, loss=lambda k: k+1):
            print(result)


if __name__ == "__main__":
    main()
