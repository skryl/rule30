"""One stationary, simultaneous two-cell test on the Pitch return arm."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.penta.pitch.penta_pitch import raw
from research.penta.pitch_wire.penta_pitch_wire import paint, tick


class Trace(NamedTuple):
    admitted: list
    first: list
    second: list
    chimes: list


def location(D, N, n):
    """Map any back arm index to its physical site and one of four lanes."""
    high = 21*D*N-9
    lower = high-105*D
    if not 1 <= lower < high or n > high:
        raise ValueError("invalid arm geometry")
    if n > lower:
        return min(high-n, n-lower), int(high-n > n-lower)
    return min(lower-n, n-1), 2+int(lower-n > n-1)


def replay(D, initial, bits, mask="1", *, through=None):
    """Shift a preloaded arm and scan both site-zero channels each tick.

    bits supplies the measured values of the tested source cells.
    It may also be an artificial diagnostic pattern. Missing samples
    and mask-disabled samples stay low on the wire.
    """
    N = len(initial)
    if D < 3 or N < 6 or not mask or set(initial+bits+mask)-{"0", "1"}:
        raise ValueError("need D >= 3, N >= 6, and binary data with a nonempty mask")
    period = 21*D
    high = period*N-9
    lower = high-105*D
    if location(D, N, high) != (0, 0) or location(D, N, lower) != (0, 2):
        raise AssertionError("incorrect coil position")
    if through is None:
        through = 39*D*(N+len(bits))
    if through < 0:
        raise ValueError("negative horizon")
    lo = -18*len(bits)-1
    pulse = paint(period, lo, 18*(through//39+2))
    pins = {-18*k-1 for k, b in enumerate(bits) if b == mask[k % len(mask)] == "1"}
    east = set()
    back = {period*j for j, b in enumerate(initial) if b == "1"}
    admitted, first, second, chimes = [], [], [], []
    for t in range(through+1):
        if high in back:
            first.append(t)
        if lower in back:
            second.append(t)
        if lower in back and high in back:
            chimes.append(t)
        if t % 39 == 0 and -18*(t//39) in back:
            admitted.append(t//39)
        release, fresh = set(), set()
        for x, u, flag in pulse:
            if not u:
                release.add(x)
                if flag and x in pins:
                    fresh.add(x)
        if fresh & east:
            raise AssertionError("occupied input")
        y = {n-1 for n in back}
        z = set()
        for x in east | fresh:
            if (x+1) % 18 == 0 and x not in release:
                z.add(x)
            elif x == -1:
                y.add(high)
            else:
                z.add(x+1)
        if len(z)+len(y) != len(east)+len(back)+len(fresh):
            raise AssertionError("overlap on the wire")
        east, back = z, y
        pulse = [p for p in tick(pulse) if p.position >= lo]
    return Trace(admitted, first, second, chimes)



def example():
    """Sample a real R=6 marked slot, enabled at its first, second, fourth highs."""
    _, signal, _ = raw(6, 0, 1, False)
    return replay(120, "100000", signal[:20], "00001000010000000001")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--diagnostic", nargs=3, metavar=("D", "INITIAL", "SAMPLES"))
    parser.add_argument("--mask", default="1")
    args = parser.parse_args()
    if args.diagnostic:
        d, stock, samples = args.diagnostic
        data = replay(int(d), stock, samples, args.mask)
    else:
        data = example()
    print("positive contact blocks", data.admitted)
    print("site zero, first lane", data.first)
    print("site zero, delayed lane", data.second)
    print("simultaneous", data.chimes)
