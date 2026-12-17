#!/usr/bin/env python3
"""A geometric detector drives an arbitrary-length raw borrow chain."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.overview.compass import stock
from research.double_tape.overview.double_tape import _natural
from research.double_tape.gapped.double_tape_gapped import stock as stock_run
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row


def scale(k):
    _natural(k)
    if k == 0:
        return 1
    triples, rem = divmod(16*(k-1), 3)
    return 128*4**triples*2**rem


def digits(b, k=None):
    """Least significant base-four digit first."""
    _natural(b)
    if k is None:
        k = max(1, (b.bit_length()+1)//2)
    _natural(k)
    if b.bit_length() > 2*k:
        raise ValueError("operand does not fit the requested digit count")
    return tuple((b >> (2*i)) & 3 for i in range(k))


def word(d):
    return 4882+64*(d & 1)+8*(d >> 1)


def aim(target, width, upper, ticks):
    """Fill the lower width cells by triangular inversion.

    Only 2*ticks upper cells are needed, whatever the state beyond them.
    """
    mask = (1 << (2*ticks))-1
    context = upper & mask
    result = 0
    for i in reversed(range(width)):
        bit = ((target >> i) ^ evolve(context << 1, ticks)) & 1
        result = (result << 1) | bit
        context = ((context << 1) | bit) & mask
    return result


def compile_body(b, k=None):
    """The common 16k-cell body. No trigger or countdown is an input."""
    body = 0
    for i, d in enumerate(reversed(digits(b, k))):
        top = word(d)
        body = (top << (16*i)) | aim(body, 16*i, top, 8)
    return body


@dataclass(frozen=True)
class Scan:
    before: int
    after: int
    signals: tuple[int, ...]


def scan(x, k, *, force=None):
    """Read each opening and closing on its true moving-frame digit cells.

    The lowest packed index is ray 200-16k. Optional force=(i, q)
    sets the ith physical borrow before its stage starts.
    """
    _natural(x, k)
    if force is not None:
        if len(force) != 2 or not 0 <= force[0] <= k or force[1] not in (0, 1):
            raise ValueError("force requires an index between 0 and k and a single bit")
    before = after = 0
    signals = []
    for i in range(k+1):
        j = 16*(k-i)
        assert (x >> (j+1)) & 1
        flag = (x >> j) & 1
        if force is not None and force[0] == i:
            x ^= (flag ^ force[1]) << j
            flag = force[1]
        signals.append(flag)
        if i == k:
            break
        low = j-16
        d = ((x >> (low+6)) & 1)+2*((x >> (low+3)) & 1)
        assert ((x >> low) & 65535) == word(d)
        before |= d << (2*i)
        x = evolve(x, 8)
        out = ((x >> (low+6)) & 1)+2*((x >> (low+3)) & 1)
        after |= out << (2*i)
    return Scan(before, after, tuple(signals))


def command(b, q, k=None, *, tail=0, force=None):
    """Issue a single raw command to the finite body and read its result."""
    _natural(q, tail)
    if q >= 2:
        raise ValueError("expected a single command bit")
    k = len(digits(b, k))
    x = compile_body(b, k) | ((q+2+(tail << 2)) << (16*k))
    return scan(x, k, force=force)


@dataclass(frozen=True)
class Machine:
    """Sparse initial row of Direction.Cascade.machine."""

    k: int
    left: int
    origin: int
    endpoint: int
    body: int

    @property
    def low(self):
        return self.origin+200-16*self.k

    @property
    def period(self):
        return 2020*scale(self.k)

    def __getitem__(self, j):
        if j < self.low:
            return 0 if j == self.left else stock(j)
        if j < self.origin+200:
            return (self.body >> (j-self.low)) & 1
        if j == self.origin+200:
            return 1
        return 0 if j == self.endpoint else stock(j-self.origin+11*1928)

    def opening(self, *, force=None):
        x = sum(self[self.low+i] << i for i in range(16*self.k+9))
        return scan(evolve(x, 1), self.k, force=force)

    def materialize(self):
        """For explicit full-orbit checks on small distances and widths."""
        left = stock_run(0, self.low)
        program = f"{self.body:0{16*self.k}b}"[::-1] if self.k else ""
        data = (left[:self.left]+"0"+left[self.left+1:]+program+"1"+
                stock_run(201+11*1928, self.endpoint-self.origin-201)+"0")
        return Row(data, left=stock_run(-101, 101)[::-1],
                   right=stock_run(self.endpoint-self.origin+1+11*1928, 101))


def machine(l, n, b, k=None, *, spacing=None):
    w = l if spacing is None else spacing
    _natural(l, n, w)
    if w < l:
        raise ValueError("spacing must be at least the left magnitude")
    k = len(digits(b, k))
    step = scale(k)
    o = 202*(step*w+1)+16*k
    body = aim(compile_body(b, k), 16*k, 1, 1)
    return Machine(k, 200+202*step*l, o, o+202+1818*step*n, body)


def full(l, n, b, k=None, *, backend="auto"):
    """Sample complete physical orbits through zero. Use small inputs."""
    m = machine(l, n, b, k)
    k = m.k
    windows = []
    for i in range(n+1):
        t = m.period*i
        windows.extend(((t, 200, 1), (t, m.low+t, 16*k+9)))
    _, readings = sample(m.materialize(), windows, backend)
    results = []
    for i in range(n+1):
        left, patch = readings[2*i:2*i+2]
        x = packed(patch)
        assert int(left) == (l+i != 0)
        assert (x & ((1 << (16*k))-1)) == m.body
        scan_result = scan(evolve(x, 1), k)
        assert scan_result.before == b and scan_result.after == (b-int(i == n)) % (4**k)
        assert scan_result.signals[0] == (i == n)
        assert scan_result.signals[-1] == (i == n and b == 0)
        results.append(scan_result)
    return results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("l", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--digits", type=int)
    parser.add_argument("--full", action="store_true",
                        help="run all checkpoints, practical for a single digit and small n")
    args = parser.parse_args()
    m = machine(args.l, args.n, args.b, args.digits)
    print(f"Digits {m.k}, period {m.period}, body length {16*m.k}")
    if args.full:
        for i, entry in enumerate(full(args.l, args.n, args.b, m.k)):
            print(i*m.period, entry)
    else:
        print(m.opening())
