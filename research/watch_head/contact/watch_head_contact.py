"""Nested nearest-one scans, writes and literal rereads on a Rule 30 orbit."""

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Source:
    data: str = "1"
    period: int = 1

    def __post_init__(self):
        if "1" not in binary(self.data) or self.period <= 0:
            raise ValueError("need a nonempty source and a positive return period")

    @property
    def site(self):
        return self.data.index("1")

    @property
    def header(self):
        return self.data[self.site:]

    def distances(self, width):
        """Independent clipped calculation, with no data from the native replay.

        Bit zero of the packed word is the farthest left retained ray.
        All updates on the retained rays are exact since earlier rays are
        never used and the omitted right exterior is blank.
        """
        if width < 1:
            raise ValueError("need at least one address")
        head = int(self.header[::-1], 2)
        depth = 16
        while True:
            marks = []
            word = head << depth
            mask = (1 << depth)-1
            for n in range(1, (1 << (width-1))+1):
                for _ in range(self.period):
                    word ^= (word >> 1) | (word >> 2)
                if word >> depth != head:
                    raise ValueError("the proposed source does not return")
                if n & (n-1) == 0:
                    d = depth+1-(word & mask).bit_length()
                    if d > depth:
                        break
                    if d >= 2*n*self.period or marks and d <= marks[-1]:
                        raise AssertionError(("distance", n, d))
                    marks.append(d)
            else:
                return tuple(marks)
            depth *= 2


def four(key=0x4111, state_bits=8):
    from research.compass.four.compass_four import TICKS, state
    return Source(state(key, state_bits), TICKS*16)


@dataclass(frozen=True)
class Visit:
    launch: int
    address: int
    ray: int
    read_tick: int
    write_tick: int
    old: int
    new: int

    @property
    def read_site(self):
        return self.read_tick+self.ray

    @property
    def write_site(self):
        return self.write_tick+self.ray


def _visit(source, n, i, d, old):
    tick = source.period*n
    return Visit(n, i, source.site-d, tick+d//2, tick+(d+1)//2, old, old ^ 1)


def _crossing(checks, source, visit):
    """Check launch cell, both-rail test polarity and actual crossing write."""
    d = source.site-visit.ray
    tick = source.period*visit.launch
    checks.extend([(tick, tick+visit.ray, str(visit.old)),
                   (visit.read_tick, visit.read_site, str(visit.old ^ (1-d%2))),
                   (visit.write_tick, visit.write_site, str(visit.new))])


def _pulse(checks, source, n, d, bit):
    """Check all tests through distance d, including every traversed blank."""
    t = source.period*n
    s = source.site+t
    checks.append((t, s-d, str(bit)+"0"*(d-1)+source.header))
    for u in range(d//2):
        checks.append((t+u, s-u-1, "01"))
    if d % 2:
        checks.append((t+d//2, s-d//2-1, str(bit)+"1"))
    else:
        checks.append((t+d//2, s-d//2, str(1-bit)))


def _check(row, checks, backend):
    checks.sort()
    used, cells = sample(row, [(t, j, len(bits)) for t, j, bits in checks], backend)
    for (t, j, bits), raw in zip(checks, cells):
        if raw != bits:
            raise AssertionError(("mismatch", t, j, bits, raw))
    return used


def replay(source, launches=64, backend="auto"):
    """Check all pulses on one orbit, including overlapping read/write windows."""
    if launches <= 0:
        raise ValueError("need positive launch count")
    distances = source.distances(launches.bit_length())
    checks = []
    visits = []
    previous = {}
    for n in range(1, launches+1):
        stop = (n & -n).bit_length()-1
        _pulse(checks, source, n, distances[stop], 1)
        for i in range(stop+1):
            old = 1 ^ ((n-1) >> i & 1)
            v = _visit(source, n, i, distances[i], old)
            if v.new != 1 ^ (n >> i & 1):
                raise AssertionError(("digit", v))
            if i in previous:
                u = previous[i]
                if u.new != v.old or u.launch+(1 << i) != n or u.write_tick > n*source.period:
                    raise AssertionError(("reuse", u, v))
            previous[i] = v
            _crossing(checks, source, v)
            visits.append(v)
    return _check(Row(source.data), checks, backend), visits


def armed(source, index, bit, payload, cycles, *, left="0", backend="auto"):
    """Choose arbitrary initial data at and behind one tap, then check each visit."""
    if bit not in (0, 1) or cycles < 1:
        raise ValueError("need a bit and positive visit count")
    d = source.distances(index+1)[-1]
    data = binary(payload)+str(bit)+"0"*(d-1)+source.header
    row = Row(data, source.site-d-len(payload), left)
    checks = []
    visits = []
    for m in range(cycles):
        n = m << index
        v = _visit(source, n, index, d, bit ^ (m & 1))
        _pulse(checks, source, n, d, v.old)
        _crossing(checks, source, v)
        visits.append(v)
    return _check(row, checks, backend), visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--four", type=lambda x: int(x, 0), help="use a 15-bit program key")
    parser.add_argument("--state", type=int, default=8, help="initial DBAC, as a number")
    parser.add_argument("--launches", type=int, default=16)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "avx512", "avx2", "scalar", "python"))
    args = parser.parse_args()
    src = Source() if args.four is None else four(args.four, args.state)
    used, trace = replay(src, args.launches, args.backend)
    print(used, len(trace), "visits")
    print("launch   tap   ray   read(t,x)   write(t,x)   old new")
    for v in trace:
        print(f"{v.launch:6d} {v.address:5d} {v.ray:5d} "
              f"{v.read_tick:6d},{v.read_site:<6d} {v.write_tick:6d},{v.write_site:<6d} "
              f"{v.old:2d}  {v.new:2d}")
