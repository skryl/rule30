"""A common read head distinguishes two generated Vault words."""

import argparse
from dataclasses import dataclass

from research.watch.duet.watch_duet import GENERATORS, MASK, WORDS, bits, encode, integer, segments
from research.watch.far.watch_far import BLOCK, commands, pack
from research.watch.program.watch_program import STABLE, plan
from research.watch.relay.watch_relay import outward
from research.watch.store.watch_store import apply, assemble, left_cone
from research.watch.vault.watch_vault import Cell, TURN, data, inverse, program
from research.general.watched.watched import locked


LOADER = ((outward(13297139, 25), b""),) + (TURN,)*6
FINISH = (GENERATORS["S"],)


def hop(x):
    return x ^ (x >> 1 | x >> 2)


def key(x):
    return x & 1, int(bool(x & 3))


def execute(parts, x):
    for h, pulses in parts:
        x = x << len(h) | (integer(h[::-1]) if h else 0)
        for c in pulses:
            assert c or not x & 1
            x = (x << 1 | c) ^ (x | x >> 1)
    return x


def generate(d, i, j, x):
    if d < 0 or i < 0 or i >= j or x < 0:
        raise ValueError("expected a nonnegative delay and word and 0 <= i < j")
    cmd = program([(d, 1)])
    for n in range(j):
        if n == i:
            u = x
        x = execute(cmd, x)
    return u, x


def wire(history, left):
    """Invert the moving reader by parallel suffix XORs in time columns."""
    n = len(history)
    mask = (1 << n)-1
    a = sum(v[0] << i for i, v in enumerate(history))
    b = sum(v[1] << i for i, v in enumerate(history))
    result = bytearray()
    for bit in left:
        c = (a | b) | bit << n
        k = 1
        while k <= n:
            c ^= c >> k
            k *= 2
        result.append(c & 1)
        a, b = c & mask, a
    return bytes(result)


def first_split(u, v):
    """Called on distinct visits of the same orbit, where a split is proved."""
    if u < 0 or v < 0 or u == v:
        raise ValueError("need two distinct nonnegative words")
    start = u, v
    history = []
    while key(u) == key(v):
        history.append(key(u))
        u, v = hop(u), hop(v)
        if (u, v) == start:
            raise ValueError("these words have identical ray histories")
    return tuple(history), int((u ^ v) & 1 == 0), key(u), key(v)


def unit(n, b, maps):
    pick = ((b"", b"\1"),) if b else ()
    pad = ((b"\0", b"\1"),) if (n+b) & 1 else ()
    return pick + pad + LOADER + segments(encode(maps))


def width(parts):
    return sum(len(h) for h, _ in parts)


def duration(parts):
    return sum(len(p) for _, p in parts)


@dataclass(frozen=True)
class Reader:
    delay: int
    visits: tuple
    initial: int
    common: int
    history: tuple
    which: int
    keys: tuple
    maps: tuple
    ops: str

    @property
    def depth(self):
        return len(self.history)

    @property
    def parts(self):
        return unit(self.depth, self.which, self.maps)

    def before(self, i):
        return program([(self.delay, 1)])*i

    def elapsed(self, i):
        return duration(self.before(i))+self.depth+duration(self.parts)

    @property
    def blocks(self):
        return 2*((self.elapsed(max(self.visits))+2)//3)+2

    @property
    def start_at(self):
        return width(self.parts)+12*self.blocks-self.depth

    def origin(self, i):
        return self.start_at+width(self.before(i))

    def deadline(self, i):
        return self.elapsed(i)+30*self.blocks+30

    def extent(self, i):
        return self.origin(i)+186*(self.elapsed(i)//2)+155*(3*self.blocks+9+10*len(self.ops))

    def controller(self, size):
        if size < 0:
            raise ValueError("negative controller length")
        left = left_cone(commands(self.blocks-2, self.ops), size)
        left = (outward(BLOCK, 12)*self.blocks+left)[:size]
        return wire(self.history, inverse(self.parts, left))

    def rail(self, i, size=None):
        if i not in self.visits:
            raise ValueError("unselected visit")
        if size is None:
            size = self.extent(i)
        return inverse(self.before(i), self.controller(size))

    def patch(self, i):
        n = self.initial.bit_length()
        return (self.origin(i)+1-self.extent(i),
                self.rail(i)[::-1]+bits(self.initial, n))


def reader(i, j, *, delay=0, initial=0, extra=0, maps=FINISH, ops=""):
    encode(maps)
    assemble(ops)
    x = data(initial, extra)
    u, v = generate(delay, i, j, x)
    diff = u ^ v
    common = (diff & -diff).bit_length()-1
    h, b, a, c = first_split(u, v)
    return Reader(delay, (i, j), x, common, h, b, (a, c), tuple(maps), ops)


@dataclass(frozen=True)
class Trace:
    visit: int
    live: Cell
    sight: tuple
    loaded: Cell
    first: int | None
    stable: int | None


def replay(r, i):
    """Run the whole physical cone continuously, checking every tick."""
    margin = r.deadline(i)+100*len(r.ops)+65
    base = r.origin(i)
    left = r.rail(i, margin+base+1)
    row = integer(left[::-1]) | r.initial << len(left)
    t = 0

    def cell(j):
        return Cell(t, base+j, row >> (margin+base+j) & 1)

    def step():
        nonlocal t, row
        assert row >> margin & 3 != 2
        row = row << 1 ^ (row | row >> 1)
        t += 1

    def part(s):
        nonlocal base
        head, pulses = s
        base -= len(head)
        if head:
            assert row >> (margin+base+1) & ((1 << len(head))-1) == integer(head[::-1])
        for c in pulses:
            assert cell(0).bit == c
            step()

    def pair(q):
        assert row >> (margin+base+1) & MASK == WORDS[q]

    for s in r.before(i):
        part(s)
    assert base == r.start_at
    pair(2)
    live = cell(47)
    for a in r.history:
        assert key(row >> (margin+base+1)) == a
        step()
        base += 1
    sight = cell(1), cell(2)
    assert key(row >> (margin+base+1)) == r.keys[r.visits.index(i)]
    for s in r.parts[:r.which + ((r.depth+r.which) & 1)]:
        part(s)
    bit = cell(1).bit
    for s in LOADER:
        part(s)
    q = 1 if bit else 3
    pair(q)
    loaded = cell(36)
    for op in encode(r.maps):
        for s in segments(op):
            part(s)
        q = int(GENERATORS[op][q])
        pair(q)
    assert t == r.elapsed(i) and base == 12*r.blocks
    assert row >> (margin+1) == pack(r.blocks, row >> (margin+base+1))
    q, expected = q & 1, None
    final = plan(commands(r.blocks-2, r.ops))
    for j in range(len(final)+1):
        if j < len(final):
            assert row >> margin & 1 == final[j]
        delta = t-r.deadline(i)
        if 0 <= delta <= 100*len(r.ops) and delta % 100 == 0:
            w = row >> (margin+2)
            assert not row >> (margin+1) & 1 and locked(w) and w & 1 == q
            q = apply((r.ops+"?")[delta//100], q)
            if q is None:
                expected = t+1
        if row >> margin & 3 == 2:
            assert t == expected
            return Trace(i, live, sight, loaded, t, None)
        if j == len(final):
            assert expected is None and (row >> (margin+1) & 8191) in STABLE
            return Trace(i, live, sight, loaded, None, t)
        step()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("i", type=int)
    p.add_argument("j", type=int)
    p.add_argument("--delay", type=int, default=0)
    p.add_argument("--initial", type=int, choices=(0, 1), default=0)
    p.add_argument("--extra", type=lambda x: int(x, 0), default=0)
    p.add_argument("--map", action="append", dest="maps")
    p.add_argument("--ops", default="")
    p.add_argument("--summary", action="store_true", help="skip the full physical replay")
    args = p.parse_args()
    try:
        r = reader(args.i, args.j, delay=args.delay, initial=args.initial, extra=args.extra,
                   maps=FINISH if args.maps is None else args.maps, ops=args.ops)
    except ValueError as error:
        p.error(str(error))
    print(f"Common payload through {r.common} bits. Scan {r.depth} ticks from site {r.start_at}.")
    print(f"Read {'negated OR' if r.which else 'first bit'} at keys {r.keys}.")
    if not args.summary:
        print("Cells are tick/site/bit.")
        for i in r.visits:
            z = replay(r, i)
            print(f"Visit {i}   H {z.live}   frontier {z.sight[0]} {z.sight[1]}   high {z.loaded}")
            print(f"First 01 at {z.first}" if z.first else f"Silence certified at {z.stable}")


if __name__ == "__main__":
    main()
