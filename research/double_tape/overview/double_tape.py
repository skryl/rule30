#!/usr/bin/env python3
"""Two spatial counters and a live Toffoli gate in Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass, field
from functools import lru_cache

from research.compass.overview import compass
from research.general.orbits.orbits import cone
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Read:
    """Measured magnitudes, raw flags and subsequent physical writes."""

    stage: str
    tick: int
    a: int
    b: int
    flag_a: int
    flag_b: int
    write: int
    operands: tuple[int, int] | None = None
    result: tuple[int, int] | None = None
    saved: int | None = None
    delayed: int | None = None


def dock(w):
    return 233 + 202*w


def _natural(*values):
    if any(not isinstance(n, int) or n < 0 for n in values):
        raise ValueError("expected natural numbers")


def _stock(start, length):
    return "".join(str(compass.stock(start+i)) for i in range(length))


def board(a, b, *, spacing=None, data=None, accumulator=None):
    """Load the two magnitudes with three flips on one period-101 stock.

    With data=(P,R), also place P and 1-R immediately before the command.
    With accumulator=(P,S), place S, 1-P, P, 0 in the four cells there.
    The same spacing may be used for every a no greater than spacing.
    """
    w = a if spacing is None else spacing
    _natural(a, b, w)
    if w < a:
        raise ValueError("spacing must be at least the first magnitude")
    o = dock(w)
    end = o+1684+1818*b
    s = list(_stock(0, end+1))
    for j in (200+202*a, o-1, end):
        s[j] = str(1-int(s[j]))
    if accumulator is not None:
        if data is not None or len(accumulator) != 2 or any(v not in (0, 1) for v in accumulator):
            raise ValueError("expected exactly two accumulator bits and no other data")
        p, saved = map(int, accumulator)
        s[o-5:o-3] = (str(saved), str(1-p))
        data = (p, 1)
    if data is not None:
        if len(data) != 2 or any(v not in (0, 1) for v in data):
            raise ValueError("expected two data bits")
        s[o-3:o-1] = (str(int(data[0])), str(1-int(data[1])))
    return Row("".join(s), left=_stock(-101, 101)[::-1], right=_stock(end+1, 101))


def stream(a, *, spacing=None, accumulator=(0, 0)):
    """Omit the incoming marker. This is one fixed, unbounded orbit."""
    row = board(a, 0, spacing=spacing, accumulator=accumulator)
    return Row(row.data[:-1]+"1", left=row.left, right=row.right)


@dataclass(frozen=True)
class Taps:
    """Raw carry rays of the infinite orbit. The kth one flips after 2**k transfers."""

    rays: tuple[int, ...]
    left: int
    seed: int = field(repr=False)

    def decode(self, bits):
        """Reproduce Transit.Front.find from the infinite reference run."""
        if len(bits) != len(self.rays) or any(v not in (0, 1) for v in bits):
            raise ValueError("one bit per tap required")
        m, x = 0, self.seed
        for k, (j, v) in enumerate(zip(self.rays, bits)):
            if _bit(x, j-self.left) != v:
                m += 1 << k
                if k+1 < len(bits):
                    x = evolve(x, 2020 << k)
        return m


def taps(a, width, *, spacing=None, accumulator=(0, 0)):
    """Locate taps by bounded comparisons, without choosing any incoming B."""
    _natural(width)
    row = stream(a, spacing=spacing, accumulator=accumulator)
    o = dock(a if spacing is None else spacing)
    horizon = 1 << max(0, width-1)
    lo = 200+202*a-1818*horizon
    seed = packed(cone(row, lo, o+4040*horizon))
    below = (1 << (o-lo))-1
    x, previous, rays = seed, 0, []
    for k in range(width):
        n = 1 << k
        x = evolve(x, 2020*(n-previous))
        diff = (x ^ seed) & below
        j = lo+diff.bit_length()-1
        assert 200+202*a-1818*n <= j < o
        assert j < rays[-1] if rays else j == o-5
        rays.append(j)
        previous = n
    return Taps(tuple(rays), lo, seed)


def memory(a, b, width, *, spacing=None, accumulator=(0, 0), increment=None):
    """Read the taps through the zero. Optionally flip the highest selected tap."""
    row = board(a, b, spacing=spacing, accumulator=accumulator)
    bank = taps(a, width, spacing=spacing, accumulator=accumulator)
    o = dock(a if spacing is None else spacing)
    if increment is not None:
        _natural(increment)
        if not width or increment > b or 201+202*a >= bank.rays[-1]+1818*increment:
            raise ValueError("no room for that one-cell change")
    x = packed(cone(row, bank.left, o+4040*b+3744))
    results = []
    for i in range(b+1):
        if i == increment:
            x ^= 1 << (bank.rays[-1]-bank.left)
        word = tuple(_bit(x, j-bank.left) for j in bank.rays)
        results.append((word, bank.decode(word)))
        if not _bit(x, o-bank.left+1684):
            assert _gate(x, o-bank.left)[2] == 1
            return results
        x = evolve(x, 2020)
    raise AssertionError("no zero observed within the allocated cone")


def lower(w, width):
    return 200+202*w-(1818 << width)-1684


def triple(a, b, c, width, *, spacing=None, accumulator=(0, 0), saved=0):
    """Load a growing A and two independent countdowns B and C.

    The middle is a finite slice of the infinite stream after 2**width-C
    periods. Both command regions receive actual moving zero tests.
    """
    _natural(a, b, c, width)
    size = 1 << width
    w = a+9*size+9 if spacing is None else spacing
    _natural(w)
    if w < a+9*size+9 or c >= size or saved not in (0, 1):
        raise ValueError("invalid spacing, countdown width or saved bit")
    o, q = dock(w), lower(w, width)
    high = board(w, b, spacing=w, accumulator=accumulator)
    reference = stream(w, spacing=w, accumulator=accumulator)
    x = packed(cone(reference, q, o+4040*(size-c)))
    mid = evolve(x, 2020*(size-c)) & ((1 << (o-q))-1)
    low = list(_stock(0, q))
    low[200+202*a] = "0"
    low[-5:] = str(int(saved))+"1001"
    data = "".join(low)+f"{mid:0{o-q}b}"[::-1]+high.data[o:]
    return Row(data, left=high.left, right=high.right)


@dataclass(frozen=True)
class Countdown:
    tick: int
    a: int
    b: int
    c: int
    binary: int
    zero_b: int
    zero_c: int
    saved: int
    write: int


def decrement(a, b, c, width, *, spacing=None, accumulator=(0, 0), saved=0):
    """Measure both commands and all binary taps through the first zero."""
    row = triple(a, b, c, width, spacing=spacing, accumulator=accumulator, saved=saved)
    size = 1 << width
    w = a+9*size+9 if spacing is None else spacing
    bank = taps(w, width, spacing=w, accumulator=accumulator)
    lo = 200-2020*min(b, c)
    o, q = dock(w)-lo, lower(w, width)-lo
    x = packed(cone(row, lo, dock(w)+4040*max(b, c)+3744))
    results = []
    for i in range(min(b, c)+1):
        t = 2020*i
        ma = _count(_first(x, 200-lo-t), 202)
        mb = _count(_first(x, o+1684), 1818)
        mc = _count(_first(x, q+1684), 1818)
        word = tuple(_bit(x, j-lo) for j in bank.rays)
        binary = (-bank.decode(word)) % size
        assert binary == mc
        bit = _bit(x, q-5)
        x = evolve(x, 1871)
        zb, zc = _bit(x, o-1), _bit(x, q-1)
        assert (zb, zc) == (int(mb == 0), int(mc == 0))
        x = evolve(x, 2)
        write = _bit(x, q-5)
        assert write == bit ^ zc
        results.append(Countdown(t, ma, mb, mc, binary, zb, zc, bit, write))
        if zb or zc:
            return results
        x = evolve(x, 2020-1873)
    raise AssertionError("no zero observed within the allocated cone")


@lru_cache(maxsize=64)
def _pattern(start, width):
    return packed(_stock(start, 101)*((width+100)//101))


def _first(x, j, start=-2):
    """Distance to the first background disagreement on the right."""
    if j < 0:
        raise ValueError("outside the simulated cone")
    y = x >> j
    diff = y ^ _pattern(start, y.bit_length()+101)
    return (diff & -diff).bit_length()-1


def _left(x, j):
    """Distance from j-1 to the first disagreement on its left."""
    pattern = int(compass.repeat(j).translate(bytes.maketrans(b"\x00\x01", b"01")), 2)
    diff = (x & ((1 << j)-1)) ^ pattern
    assert diff
    return j-diff.bit_length()


def _bit(x, j):
    return (x >> j) & 1


def _count(distance, unit):
    count, rem = divmod(distance, unit)
    assert distance >= 0 and rem == 0
    return count


def _gate(x, j):
    """Advance from a checkpoint through the physical gate at ray j."""
    x = evolve(x, 1870)
    raw = tuple(_bit(x, j+i) for i in range(-3, 3))
    x = evolve(x, 1)
    write = _bit(x, j-1)
    x = evolve(x, 1)
    return x, raw, write, (_bit(x, j-3), _bit(x, j-2))


def replay(a, b, *, spacing=None, data=None, accumulator=None, edit=None):
    """Measure one orbit, stopping on a raw zero. No clock table is loaded.

    Optional edit=(checkpoint, 'left' or 'right', smaller_value) clears
    one endpoint before measuring that checkpoint. This is an intervention.
    """
    row = board(a, b, spacing=spacing, data=data, accumulator=accumulator)
    o = dock(a if spacing is None else spacing)
    if edit is not None:
        i, side, d = edit
        _natural(i, d)
        if i > b or side not in ("left", "right"):
            raise ValueError("unknown checkpoint or counter")
    # At time t index j represents physical site lo+j+t. The rightmost
    # requested site plus its time is strictly below stop on every read.
    lo, stop = 200-2020*b, o+4040*b+3744
    x = packed(cone(row, lo, stop))
    j = o-lo
    rows = []
    for k in range(b+1):
        t = 2020*k
        left, right = 200-t-lo, j+1684
        if edit is not None and k == i:
            pos, unit = (left, 202) if side == "left" else (right, 1818)
            if unit*d >= _first(x, pos):
                raise ValueError("an edit must shorten the selected magnitude")
            assert _bit(x, pos+unit*d)
            x ^= 1 << (pos+unit*d)
        m, n = _count(_first(x, left), 202), _count(_first(x, right), 1818)
        ca, cb = _bit(x, left), _bit(x, right)
        p, r = _bit(x, j-3), 1-_bit(x, j-2)
        saved = delayed = None
        if accumulator is not None:
            saved = _bit(x, j-5)
            assert (_bit(x, j-4), r) == (1-p, 1)
        x, raw, write, result = _gate(x, j)
        assert (ca, cb) == (int(m != 0), int(n != 0))
        assert raw == (p, r, 1, 0, cb, 1)
        assert write == 1-cb and result == (p ^ (r & cb), r)
        if saved is not None:
            assert (_bit(x, j-5), _bit(x, j-4)) == (1-saved, 0)
            delayed = _bit(evolve(x, 1), j-5)
            assert delayed == saved ^ p ^ write
        rows.append(Read("board", t, m, n, ca, cb, write, (p, r), result, saved, delayed))
        if not cb:
            return rows
        x = evolve(x, 2020-1872)
    raise AssertionError("no zero observed within the allocated cone")


def sweep(a, b):
    """Replay a single automatic reversal from the Compass launch."""
    _natural(a, b)
    reach = 8460*a+940+2020*(a+b)+50
    j, x = compass.prepare("0"*(9*a)+"11", 9*b+12, reach)
    t, rows = 0, []
    while True:
        m = _count(_left(x, j), 8460)
        n = _count(_first(x, j+2422), 1818)
        ca, cb = _bit(x, j-1), _bit(x, j+2422)
        assert (ca, cb) == (int(m != 0), int(n != 0))
        x = evolve(x, 820)
        write = _bit(x, j-940+3)
        assert write == 1-ca
        rows.append(Read("out", t, m, n, ca, cb, write))
        if not ca:
            j -= 940
            t += 820
            break
        x = evolve(x, 7380-820)
        j -= 8460
        t += 7380
    origin = j+940
    while True:
        distance = _first(x, j, 0)
        m = 0 if distance == 3 else _count(distance+2, 202)
        n = _count(_first(x, origin+1684), 1818)
        ca, cb = _bit(x, j+3), _bit(x, origin+1684)
        assert (ca, cb) == (int(m == 0), int(n != 0))
        x, raw, write, _ = _gate(x, origin)
        assert raw[2:] == (1, 0, cb, 1) and write == 1-cb
        rows.append(Read("back", t, m, n, ca, cb, write))
        if not cb:
            return rows
        x = evolve(x, 2020-1872)
        j -= 2020
        t += 2020


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sweep", action="store_true")
    mode.add_argument("--data", type=int, nargs=2, metavar=("P", "R"))
    mode.add_argument("--accumulator", type=int, nargs=2, metavar=("P", "S"))
    mode.add_argument("--memory", type=int, metavar="WIDTH")
    mode.add_argument("--decrement", type=int, nargs=2, metavar=("C", "WIDTH"))
    args = parser.parse_args()
    if args.decrement is not None:
        run = decrement(args.a, args.b, *args.decrement)
    elif args.memory is not None:
        run = memory(args.a, args.b, args.memory)
    elif args.sweep:
        run = sweep(args.a, args.b)
    else:
        run = replay(args.a, args.b, data=args.data, accumulator=args.accumulator)
    for record in run:
        print(record)
