"""Direct enable-pin projection for any list of optional transpositions.

The topology and both endpoints are fixed before we see any enable
bits. Candidate sets use the union of the two possible actions of a
switch. Missing final switches are padded by constant identities.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.complexity import graph_alarm, matrix, permute


class Enable(NamedTuple):
    index: int


# Order within a row is 3*sign_when_disabled + sign_when_enabled,
# where 0 means identity, 1 the chosen action and 2 its inverse.
# Each character p is a positive copy of this switch's enable pin.
CODES = (
    (
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
    ),
    (
        "111p11100000p", "111p111000p00", "111p111000p00",
        "11p10000p1pp0", "11p100p0p1ppp", "11p100p0p1ppp",
        "11p10000p1pp0", "11p100p0p1ppp", "11p100p0p1ppp",
    ),
    (
        "111p11100000p", "111p110p00p1p", "111p110p00p1p",
        "1pp011p10000p", "10p011010000p", "10p011010000p",
        "1pp011p10000p", "10p011010000p", "10p011010000p",
    ),
    (
        "111p11100000p", "11p01p0100110", "11p01p0100110",
        "1pp01pp000000", "1p1010p1000pp", "1p1010p1000pp",
        "1pp01pp000000", "1p1010p1000pp", "1p1010p1000pp",
    ),
    (
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
    ),
    (
        "111p11100000p", "111p10pp0011p", "001p1110110p0",
        "00p011p011000", "1p1010110010p", "00pp111011010",
        "1pp01p110000p", "1pp0101100p0p", "11p01p0100p0p",
    ),
    (
        "111p11100000p", "001p1110110p0", "111p10pp0011p",
        "1pp01p110000p", "11p01p0100p0p", "1pp0101100p0p",
        "00p011p011000", "00pp111011010", "1p1010110010p",
    ),
    (
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
    ),
    (
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
    ),
    (
        "111p11100000p", "p11p1110100pp", "p11p1110100pp",
        "p1p0p1p000000", "p10pp000p01pp", "p10pp000p01pp",
        "p1p0p1p000000", "p10pp000p01pp", "p10pp000p01pp",
    ),
    (
        "111p11100000p", "111p100p0p11p", "111p100p0p11p",
        "p1p011p10000p", "01p011010000p", "01p011010000p",
        "p1p011p10000p", "01p011010000p", "01p011010000p",
    ),
    (
        "111p11100000p", "1101p00p01101", "1101p00p01101",
        "11p10000pp1p0", "11p1010pp000p", "11p1010pp000p",
        "11p10000pp1p0", "11p1010pp000p", "11p1010pp000p",
    ),
    (
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
    ),
    (
        "111p11100000p", "p11p110p1001p", "011p1110100p0",
        "01p011p010000", "p11p1101100pp", "01pp111010010",
        "p1p0p1110000p", "p1p1110p1001p", "11p001010000p",
    ),
    (
        "111p11100000p", "011p1110100p0", "p11p110p1001p",
        "p1p0p1110000p", "11p001010000p", "p1p1110p1001p",
        "01p011p010000", "01pp111010010", "p11p1101100pp",
    ),
    (
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
        "111p11100000p", "111p11100000p", "111p11100000p",
    ),
)


@cache
def units(n, depth):
    if n < 1 or depth < 0:
        raise ValueError("invalid width or depth")
    u = 1
    for d in range(depth):
        u = (2*min(n, (1 << d)+2)+1)*u + 1
    return u


def size(n, length):
    if length < 0:
        raise ValueError("negative number of switches")
    return 13*units(n, max(0, length-1).bit_length()) + 1


def sign(p, q, x):
    if x == p:
        return 0 if x == q else 1
    return 2 if x == q else 0


class Network:
    """Addressing object storing just the topology and two endpoints."""

    def __init__(self, n, topology, x, z):
        self.n = n
        self.topology = tuple((a, b) for a, b in topology)
        if not (0 <= x < n and 0 <= z < n):
            raise ValueError("endpoint outside the network")
        if any(not 0 <= a < n for pair in self.topology for a in pair):
            raise ValueError("switch outside the network")
        self.x = x
        self.z = z
        self.depth = max(0, len(self.topology)-1).bit_length()
        self.length = size(n, len(self.topology))

    def candidates(self, start, d, p, q):
        """Static overestimate of all possible preimages at this cut."""
        span = 1 << d
        if self.n <= span+2:
            return list(range(self.n))
        targets = []
        seen = set()
        for z in (q, p):
            if z is not None and z not in seen:
                targets.append(z)
                seen.add(z)
        for a, b in reversed(self.topology[start:start+span]):
            if (a in seen) != (b in seen):
                z = b if a in seen else a
                seen.add(z)
                targets.append(z)
        targets.reverse()
        return targets

    def command(self, j):
        if not 0 <= j < self.length:
            raise IndexError("command outside the program")
        if j == self.length-1:
            return 0
        unit, digit = divmod(j, 13)
        t, x, p, q = 0, self.x, self.z, None
        m, h = 0, 1
        for d in reversed(range(self.depth)):
            mid = t+(1 << d)
            ys = self.candidates(mid, d, p, q)
            step, position = divmod(unit, units(self.n, d))
            chosen = permute.CODES[m][h][3]
            if step >= 2*len(ys)+1:
                if step == 2*len(ys)+1 and position == 0:
                    # Correction for having visited every possible preimage.
                    s = sign(q is not None, p is not None, True)
                    c = CODES[4*m+chosen][3*s][digit]
                else:
                    c = CODES[0][0][digit]  # neutral padding
                return int(c == "1")
            y, side = divmod(step, 2)
            unit = position
            if side:
                t, x, h = mid, ys[y], chosen
            else:
                p = ys[y] if y < len(ys) else None
                q = ys[y-1] if y else None
                m, h = (m+1) % 4, permute.SPIN[m]
        a, b = self.topology[t] if t < len(self.topology) else (self.z, self.z)
        y = b if x == a else a if x == b else x
        c = CODES[4*m+h][3*sign(p, q, x)+sign(p, q, y)][digit]
        if c == "p":
            return Enable(t) if t < len(self.topology) else 0
        return int(c)

    def stream(self, bits):
        if len(bits) != len(self.topology) or any(b not in (0, 1) for b in bits):
            raise ValueError("one enable bit per switch required")
        for j in range(self.length):
            pin = self.command(j)
            yield bits[pin.index] if isinstance(pin, Enable) else pin


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--alarm", action="store_true", help="stationary detector")
    cli.add_argument("--four", action="store_true", help="two nested doublings")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    if args.four:
        net = Network(16, [(0, 7), (7, 12), (12, 6), (6, 1)], 0, 1)
        assignments = ((1, 1, 1, 1), (1, 1, 0, 1))
    else:
        net = Network(1000001, [(0, 1000000), (1000000, 1)], 0, 1)
        assignments = ((1, 1), (1, 0), (0, 1), (0, 0))
    print("commands", net.length, flush=True)
    for bits in assignments:
        if args.alarm:
            engine, limit, hit = graph_alarm.watch(net.stream(bits), args.backend)
            print(engine, bits, "through", limit, "hit", hit, flush=True)
            out = hit is not None
        else:
            engine, tick, site, out = matrix.run(net.stream(bits), args.backend)
            print(engine, bits, "tick", tick, "site", site, "raw", out, flush=True)
        if out != all(bits):
            raise AssertionError("switch network mismatch")


if __name__ == "__main__":
    main()
