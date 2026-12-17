"""Replay one bit of storage per western site on the Pitch wire.

The input is the sequence of source samples, or a diagnostic word of
such samples. The clock and all storage here are auxiliary.
"""
from argparse import ArgumentParser
from typing import NamedTuple


class Marker(NamedTuple):
    position: int
    phase: int
    lead: bool


class Replay(NamedTuple):
    outputs: str
    launches: list
    accepted: list
    maximum: int


def paint(period, lo, hi):
    """Initialize the finite part of the periodic clock needed in a cone."""
    q0 = (39*lo//18)//period-2
    q1 = (39*hi//18)//period+3
    pulses = []
    for q in range(q0, q1):
        k = (-8-period*q)//39
        u = -8-period*q-39*k
        x = -18*k-1-min(u, 18)
        if lo <= x <= hi:
            pulses.append(Marker(x, u, q == 0))
    return pulses


def tick(pulses):
    """Marker transitions have no dependence on time, N or D."""
    return [Marker(x-(u < 18), (u+1) % 39, lead) for x, u, lead in pulses]


def replay(D, N, bits, mask="1", *, extra=2):
    """Run the marker and moving high cells without reading their due dates.

    Input k is presented on the entire column of that pin for this
    isolated test. Only the leading marker reads it. All other inputs
    are low. The horizon covers the last possible arriving column.
    """
    if D < 3 or N < 1 or not mask or set(bits+mask)-{"0", "1"} or extra < 0:
        raise ValueError("D >= 3, N >= 1, binary samples and a nonempty binary mask required")
    limit = D*(N+len(bits))+extra
    end = 39*limit
    delay = 21*D*N-8
    markers = paint(21*D, -18*len(bits)-1, end)
    tape = {-18*k-1 for k, bit in enumerate(bits) if bit == mask[k % len(mask)] == "1"}
    east, west = set(), set()
    outputs, launches, accepted = [], [], []
    maximum = 0
    for t in range(end+1):
        if t % 39 == 0:
            m = t//39
            outputs.append("1" if -18*m in west else "0")
            if -18*m in west:
                accepted.append((t, -18*m-1))
        release, source = set(), set()
        for x, phase, leading in markers:
            if phase == 0:
                release.add(x)
                if leading and x in tape:
                    source.add(x)
                    launches.append((t, x))
        if source & east:
            raise AssertionError("two positive inputs would overlap")
        high = east | source
        new, held = set(), set()
        back = {n-1 for n in west}
        for x in high:
            if (x+1) % 18 == 0 and x not in release:
                held.add(x)
            elif x < -1:
                new.add(x+1)
            else:
                back.add(delay-1)
        if new & held:
            raise AssertionError("overwritten packet")
        east, west = new | held, back
        maximum = max(maximum, len(east))
        markers = tick(markers)
    return Replay("".join(outputs), launches, accepted, maximum)


def unfolded(D, N, bits, mask="1", *, extra=2):
    """Independent integer shift from Wire.wire, retaining each delay cell."""
    a = 21*D-39
    delay = 21*D*N-8
    active = set()
    observations = []
    for m in range(D*(N+len(bits))+extra+1):
        observations.append("1" if -18*m in active else "0")
        active = {n-8 for n in active}
        if m < len(bits) and bits[m] == mask[m % len(mask)] == "1":
            active.add(delay+a*m)
        active = {n-31 for n in active}
    return "".join(observations)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("D", type=int)
    parser.add_argument("N", type=int)
    parser.add_argument("bits")
    parser.add_argument("--mask", default="1")
    args = parser.parse_args()
    data = replay(args.D, args.N, args.bits, args.mask)
    if data.outputs != unfolded(args.D, args.N, args.bits, args.mask):
        raise AssertionError("stationary and unfolded wires diverged")
    print("injected (tick, site)", data.launches)
    print("admitted (tick, site)", data.accepted)
    print("peak eastbound bits", data.maximum)
