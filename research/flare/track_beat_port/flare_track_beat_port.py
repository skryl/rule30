"""Replay one physical two-counter Beat interface on a stationary Flare port.

The preselected patch realizes one three-pass schedule. The timing encoder
below runs on a sweep phase stream. No general orbit serializer is implied.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


SEED = 0x38FC6
PACKET = "0111101"


def stream(h, phases):
    """Online marks. 'phases' starts at sweep zero, without a sentinel."""
    if h < 0:
        raise ValueError("expected a nonnegative height")
    clock, parity = 4, 0
    fee = 11-5*(h//2+2) % 11
    for b in phases:
        if b == "1":
            clock += fee
            parity = 0
            yield clock
        elif b == "0":
            clock += 5 if parity == h % 2 else 11
            parity ^= 1
        else:
            raise ValueError("expected binary phases")


def install(m=0):
    if m < 0:
        raise ValueError("expected a nonnegative shift")
    return Row(f"{SEED:b}"[::-1], 94+143*m, "".join(str(bit(131-i)) for i in range(143)))


def zero_branch():
    """Two labels. Decrement X, jump to halt on zero. Start with X=Y=0."""
    h = (3*(312*2)+2).bit_length()
    # Start, check with a present zero flag, then halt.
    phases = "".join("0"*(k+1)+"1" for k in (h+2, h+3, h))
    return tuple(stream(h, phases))


@dataclass(frozen=True)
class Reading:
    station: int
    packets: tuple
    first_00_end: int
    spatial: int
    backend: str


def replay(m=0, *, backend="auto"):
    x = install(m)
    dates = zero_branch()
    until = dates[-1]
    end = until+184+286*m
    windows = [(t, -2, 5) for t in range(end+1)]
    windows += [(t, x.start, 7) for t in range(until+1)]
    name, raw = sample(x, sorted(windows), backend)
    n = 2*(until+1)
    west, east = raw[:n:2]+raw[n:], raw[1:n:2]
    packets = tuple(i for i, word in enumerate(east) if word == PACKET)
    if packets != dates:
        raise AssertionError(("schedule", packets, dates))
    for i, word in enumerate(east[:-1]):
        if (i % 11 == 5 and word[0] != "0") or (i % 11 == 10 and word[0] != "1"):
            raise AssertionError(("early exposure", i))
    trace = "".join(word[4] for word in west)
    first = first_end(trace, "00")
    spatial = next((i for i, word in enumerate(west) if word.startswith("0011")), None)
    if first != end-1 or first_break(trace) != first or spatial != end:
        raise AssertionError(("alarm", first, spatial))
    return Reading(x.start, packets, first, spatial, name)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--shift", type=int, default=0)
    args = parser.parse_args()
    reading = replay(args.shift)
    print("Station", reading.station, "backend", reading.backend)
    for t in reading.packets:
        print("Packet", PACKET, "at", t, "phase", t % 11)
    print("Site 2 first missing high", reading.first_00_end)
    print("Spatial 0011 at sites -2 through 1", reading.spatial)
