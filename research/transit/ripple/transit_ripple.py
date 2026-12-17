"""Recurring conditional suffix increments on the 128-tick Rule 30 controller."""

import argparse
from dataclasses import dataclass
from functools import cache
from subprocess import run

from research.transit.instruction.transit_instruction import ROOT
from research.transit.sense.transit_sense import advance
from research.transit.west.transit_west import Query, bits, check


@dataclass(frozen=True)
class Low:
    a: int
    b: int
    d: int
    e: int
    h: int

    def pack(self) -> int:
        c = self.h ^ (self.e & (1-self.a) & (self.b ^ self.d))
        return (0x42fe00 + 24*self.a + 4*self.b + self.d)*4 + 2*self.e + c

    @classmethod
    def observe(cls, x: int):
        """Read the header whose first bit is ray 13."""
        a, b, d, e, c = (x >> j & 1 for j in (6, 4, 2, 1, 0))
        q = cls(a, b, d, e, c ^ (e & (1-a) & (b ^ d)))
        if q.pack() != x:
            raise ValueError("invalid controller")
        return q

    @property
    def low(self) -> int:
        return 3-self.e-2*self.h

    def step(self):
        a, b, d, e, h = self.a, self.b, self.d, self.e, self.h
        return Low(1-a, b ^ (1-a), d ^ ((1-a) | b), e ^ d, h ^ (d & (1-e)))

    def origin(self):
        q = self
        for n in range(8):
            if q.d and q.low == 3:
                return q, 8-n
            q = q.step()
        raise ValueError("no active phase")


ROOTS = tuple(Low(a, b, 1, 0, 0) for a in (0, 1) for b in (0, 1))


@dataclass(frozen=True)
class Rail:
    depth: tuple[int, ...]
    lag: tuple[int, ...]


@cache
def rail(q: Low, width: int) -> Rail:
    """Search for the rightmost differences and calibrate target times."""
    if q not in ROOTS or width < 1:
        raise ValueError("need an active root and positive width")
    room = 64
    while True:
        x = q.pack() << (room-2)
        y = x
        rows, depth = [], []
        for i in range(width):
            y = advance(y, 1024 << max(0, i-1))
            d = room+1-(x ^ y).bit_length()
            if d > room:
                break
            depth.append(d)
            rows.append(y)
        if len(rows) == width:
            lag = [1-(r >> (room-d) & 1) for r, d in zip(rows, depth[1:])]
            return Rail(tuple(depth), tuple(lag))
        room *= 2


def encode(a: int, b: int, d: int, number: int) -> tuple[int, int]:
    """The whole finite patch and the position of ray 15 in it."""
    if number < 0 or not {a, b, d} <= {0, 1}:
        raise ValueError("need binary controller bits and a natural number")
    q = Low(a, b, d, 1-number%2, 1-number//2%2)
    root, phase = q.origin()
    t = 1024*(number//4) + 128*phase
    return advance(root.pack() << (2*t-2), t), 2*t


def decode(x: int, mark: int, width: int) -> tuple[Low, int]:
    """Recover N modulo 4 times 2**width without using the initial phase."""
    q = Low.observe(x >> (mark-2))
    root, phase = q.origin()
    taps = rail(root, width).depth
    base = root.pack() << (taps[-1]-2)
    high = 0
    for i, d in enumerate(taps):
        reference = advance(base, 1024*high + 128*phase)
        observed = x >> (mark-d) & 1 if d <= mark else 0
        if observed != reference >> (taps[-1]-d) & 1:
            high |= 1 << i
    return q, q.low + 4*high


def verify_header(q: Low, backend: str = "auto") -> str:
    """The left tape exercises independence from the header calculation."""
    x = (q.pack() << 32) | 0xDF8B6A79
    qs = [(0, 32, 25, q.pack()), (1, 33, 1, q.e ^ q.d),
          (128, 32, 25, q.step().pack())]
    if not q.e:
        qs.append((1, 32, 1, q.h ^ q.d))
    return check(bits(x, 57+256), qs, backend)


def probes(q: Low, levels: int, visits: int) -> tuple[str, list[Query]]:
    """Expected cells from the abstract update, indexed in a single orbit."""
    if levels < 1 or visits < 1:
        raise ValueError("positive level and visit counts required")
    r = rail(q, levels+2)
    mark = r.depth[-1]+2
    qs = []
    p = q
    for k in range(17):
        qs.append((128*k, mark-2, 25, p.pack()))
        p = p.step()

    def cross(t, i, old):
        d = r.depth[i]
        pos = mark-d
        qs.extend(((t, pos, 1, old),
                   (t+d//2, pos, 1, old ^ (1-d%2)),
                   (t+(d+1)//2, pos, 1, 1-old)))

    for i in range(levels):
        spacing = 1024 << i
        for k in range(1, visits+1):
            t = spacing*k
            b, c = (k-1)%2, 1-(k-1)//2%2
            cross(t, i, 1-b)
            qs.append((t+spacing, mark-r.depth[i], 1, b))
            target = mark-r.depth[i+1]
            qs.append((t+spacing*r.lag[i], target, 1, c))
            qs.append((t+spacing*(r.lag[i]+1), target, 1, c ^ b))
            if b:
                cross(t, i+1, c)
                if not c:
                    cross(t, i+2, (k//4)%2)
            else:
                cross(t+spacing, i+1, c)
            if k == 1:
                # At this first visit exactly distance d is the first hit.
                for u in range(1, r.depth[i]):
                    qs.append((t+u//2, mark-u, 1, 1-u%2))
    width = max(pos+n+2*t for t, pos, n, _ in qs)
    return bits(q.pack() << (mark-2), width), qs


def replay(q: Low, levels: int, visits: int, backend: str = "auto") -> str:
    seed, qs = probes(q, levels, visits)
    return check(seed, qs, backend)


def intervention(q: Low, i: int, backend: str = "auto") -> tuple[int, int]:
    """Diagnostic only. Reverse one write and test the following decision."""
    d = rail(q, i+1).depth[i]
    spacing = 1024 << i
    first = spacing+(d+1)//2
    tick = 2*spacing+d//2
    seed = bits(q.pack() << (d-2), 2*tick+30)
    values = []
    for edit in ([], ["--flip", str(first), "0"]):
        result = run([ROOT / "orbit_fast", backend, *edit], input=f"{seed}\n{tick} 0 1\n",
                     text=True, capture_output=True, check=True)
        values.append(int(result.stdout.splitlines()[1]) ^ (1-d%2))
    return tuple(values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--levels", type=int, default=6)
    parser.add_argument("--visits", type=int, default=8)
    args = parser.parse_args()
    for q in ROOTS:
        engine = replay(q, args.levels, args.visits)
        r = rail(q, args.levels+2)
        print(f"{q.pack() >> 2:06x} {engine} distances {r.depth} delays {r.lag}")
    print("Diagnostic probe, ordinary then edited", intervention(ROOTS[0], args.levels-1))


if __name__ == "__main__":
    main()
