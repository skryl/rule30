"""A two-register zero branch at every height of a single-defect orbit."""
import argparse
from dataclasses import dataclass

from research.general.tapped import interleave
from research.general.ruler.ruler import B, DEFECT, PERIOD, evolve, packed, taps


class Rail:
    """Retain an exact suffix of the moving frame, sampled every 12 ticks."""

    def __init__(self, width):
        self.depths = taps(width)
        tiles = 1 + self.depths[-1]//20
        self.initial = packed(B*tiles + DEFECT)
        self.pos = [20*tiles-1-d for d in self.depths]
        width = 20*(tiles+1)
        self.mask = (1 << width)-1
        self.right = packed(B*2) << width

    def advance(self, x, t):
        assert t >= 0 and t % 12 == 0
        for _ in range(t//12):
            x = evolve(x | self.right, 12) & self.mask
        return x

    def steps(self, x, count, interval):
        yield x
        for _ in range(count):
            x = self.advance(x, interval)
            yield x

    def bits(self, x):
        return tuple((x >> p) & 1 for p in self.pos)

    def bits4(self, x, i):
        return self.bits(x)[i:i+4]

    def support(self, x, y):
        diff = x ^ y
        return [k-self.pos[0]-1 for k in range(diff.bit_length()) if diff >> k & 1]


@dataclass(frozen=True)
class Code:
    ax: int
    by: int
    dx: int
    shear: int

    def read(self, bits):
        a, b, d, z = bits
        lo = a ^ self.ax
        return lo + 2*(d ^ self.dx), (b ^ self.by ^ (self.shear & lo)) + 2*z


def calibrate(bits):
    """Read the first eight transitions. Select the exceptional phase."""
    f = [bits[k][3] ^ bits[k+1][3] for k in range(8)]
    r, = [r for r in range(8)
          if all(f[(r+j) % 8] != f[r] for j in (2, 4, 6))]
    a, b, d, _ = bits[r]
    return r, Code(a, b ^ 1 ^ f[r], d, 1 ^ b ^ bits[r+1][1])


def extract(xys):
    program = 0
    assert len(xys) >= 9
    seen = set()
    for (x, y), (nx, ny) in zip(xys[:8], xys[1:9]):
        u, _ = interleave.weave(x, y)
        assert (u, x >> 1) not in seen
        seen.add((u, x >> 1))
        program |= ((x ^ nx) >> 1) << u
        program |= ((y ^ ny) >> 1) << (4+u+4*(x >> 1))
    for a, b in zip(xys, xys[1:]):
        assert interleave.step(program, *a) == b
    return program


class Controller:
    def __init__(self, i=0, start=0, depth=0):
        if min(i, start, depth) < 0:
            raise ValueError("negative scale, start or depth")
        self.rail = Rail(i+4+depth)
        self.i = i
        self.period = PERIOD << i
        self.start = start
        x = self.rail.advance(self.rail.initial, start)
        self.rows = list(self.rail.steps(x, 24, self.period))
        self.bits = [self.rail.bits4(x, i) for x in self.rows]
        self.r, self.code = calibrate(self.bits)
        self.values = list(map(self.code.read, self.bits))
        self.program = extract(self.values)
        assert len(set(self.values[:16])) == 16
        assert self.values[:9] == self.values[16:]
        for (x, y), (nx, ny) in zip(self.values, self.values[1:]):
            assert (nx-x) % 4 in (1, 3)
            if x == 0:
                assert ny == (y-1) % 4

    def time(self, k):
        return self.start+self.period*k

    def replica(self, backend="auto"):
        for n, (_, x, y, _) in enumerate(interleave.run(
                self.program, *self.values[0], 16, backend)):
            assert self.values[n] == (x, y)
            yield self.time(n), n*1024, x, y

    def feedback(self):
        """Change the just-written Y low tap and its phase encoding."""
        i, r = self.i, self.r
        assert self.values[r][0] == 0
        assert self.values[r+1][1] == (self.values[r][1]-1) % 4
        delta, = [d for d in (2, 6) if self.values[r+1][0] == self.values[r+1+d][0]]
        rail = self.rail
        a = self.rows[r+1]
        low = (1 << rail.pos[i+2])-1
        b = (a & low) | (self.rows[r+1+delta] & ~low)
        edits = rail.support(a, b)
        assert [n for n, (x, y) in enumerate(zip(rail.bits(a), rail.bits(b))) if x != y] == [i+1]
        for k in (1, 2):
            x, y = self.code.read(rail.bits4(a, i))
            xx, yy = self.code.read(rail.bits4(b, i))
            assert x == xx and (y ^ yy) & 1
            a, b = (rail.advance(w, self.period) for w in (a, b))
            nx, ny = self.code.read(rail.bits4(a, i))
            nxx, nyy = self.code.read(rail.bits4(b, i))
            if nx != nxx:
                return edits, self.time(r+k+1), (x, y), (xx, yy), (nx, ny), (nxx, nyy)
        raise AssertionError("expected the update of X to change")

    def high(self):
        """Change the high X tap in isolation among all taps."""
        rail, i, r = self.rail, self.i, self.r
        a = self.rows[r]
        low = (1 << (rail.pos[i+3]+1))-1
        b = (a & low) | (self.rows[r+4] & ~low)
        edits = rail.support(a, b)
        assert [n for n, (x, y) in enumerate(zip(rail.bits(a), rail.bits(b))) if x != y] == [i+2]
        x, y = self.code.read(rail.bits4(a, i))
        xx, yy = self.code.read(rail.bits4(b, i))
        assert (x, xx) == (0, 2) and y == yy
        a, b = (rail.advance(w, self.period) for w in (a, b))
        nx, ny = self.code.read(rail.bits4(a, i))
        nxx, nyy = self.code.read(rail.bits4(b, i))
        assert ny == (y-1) % 4 and ny ^ nyy == 2
        return edits, self.time(r+1), (x, y), (xx, yy), (nx, ny), (nxx, nyy)

    def route(self, y=0):
        """Pass the changed high bit to each of the requested higher taps."""
        if y not in (0, 2):
            raise ValueError("a borrow requires Y=0 or Y=2")
        k = self.values[self.r:self.r+16].index((0, y))+self.r
        assert self.values[k+1][1] == (y-1) % 4
        rail = self.rail
        source = self.i+3
        depth = len(rail.pos)-source-1
        a = self.rows[k+1]
        b = rail.advance(a, self.period*8)
        delta = 1
        for m in range(1, depth+1):
            j = rail.pos[source+m]
            if ((a ^ b) >> j) & 1:
                b = rail.advance(b, self.period << (3+m))
                delta += 1 << m
        low = (1 << rail.pos[-1])-1
        b = (a & low) | (b & ~low)
        assert [n for n, (x, z) in enumerate(zip(rail.bits(a), rail.bits(b))) if x != z] == [source]
        edits = rail.support(a, b)
        detected = {}
        for n in range(1, (1 << depth)+1):
            if len(detected) == depth:
                break
            old = a ^ b
            a, b = (rail.advance(w, self.period*8) for w in (a, b))
            for m in range(1, depth+1):
                j = rail.pos[source+m]
                if m not in detected and (a ^ b) >> j & 1:
                    assert n < (1 << m) and not old >> j & 1
                    detected[m] = self.time(k+1+8*n)
        assert len(detected) == depth
        return self.time(k+1), delta, edits, detected


def simultaneous(values, start=0):
    """Choose a single future observation on the original unedited orbit.

    Fix each code after the lower choices and before selecting its own
    pair. Delays added for higher groups preserve the whole lower region.
    """
    goals = tuple(values)
    if not goals or any(x not in range(4) or y not in range(4) for x, y in goals):
        raise ValueError("expected nonempty sequence of two-bit pairs")
    tick = start
    selected = []
    for j, value in enumerate(goals):
        board = Controller(4*j, tick)
        code = board.code
        pos = board.values[:16].index(value)
        selected.append((code, board.program, pos))
        tick += pos*board.period
    assert 0 <= tick-start < PERIOD*16**len(goals)
    rail = Rail(4*len(goals))
    x = rail.advance(rail.initial, tick)
    for j, (code, op, _) in enumerate(selected):
        assert code.read(rail.bits4(x, 4*j)) == goals[j]
        first = rail.advance(x, PERIOD << (4*j))
        assert code.read(rail.bits4(first, 4*j)) == interleave.step(op, *goals[j])
    return tick, selected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("level", nargs="?", type=int, default=0)
    parser.add_argument("--start", type=int, default=0, help="tick, multiple of twelve")
    parser.add_argument("--depth", type=int, default=0)
    parser.add_argument("--replica", action="store_true")
    parser.add_argument("--array", nargs="+", metavar="XY",
                        help="display pairs simultaneously, for example 00 31")
    args = parser.parse_args()
    if args.array:
        goals = [tuple(map(int, v)) for v in args.array]
        tick, selected = simultaneous(goals, args.start)
        print(f"All requested pairs at tick {tick}")
        for j, (code, op, pos) in enumerate(selected):
            print(f"Group {j} reads {goals[j]} and next writes "
                  f"{interleave.step(op, *goals[j])} at tick {tick+(PERIOD << (4*j))}, "
                  f"program {op:03x}, {code}")
        raise SystemExit
    board = Controller(args.level, args.start, args.depth)
    print(f"Moving offsets {[~d for d in board.rail.depths]}")
    print(f"Period {board.period}, program {board.program:03x}, {board.code}")
    print("   tick   ABDZ   X  Y")
    for k in range(17):
        bits = ''.join(map(str, board.bits[k]))
        x, y = board.values[k]
        print(f"{board.time(k):7d}   {bits}   {x}  {y} {'*' if k == board.r else ''}")
    for which, probe in [("X high", board.high), ("Y low", board.feedback)]:
        edits, time, a, b, c, d = probe()
        print(f"{which} diagnostic changes moving offsets {edits}")
        print(f"At tick {time} the update {a} → {c} becomes {b} → {d}")
    if args.depth:
        start, delta, edits, times = board.route()
        print(f"Borrow at tick {start}, phase shift {delta}, changed offsets {edits}")
        for m in sorted(times):
            print(f"First differing update of tap {board.i+3+m} at tick {times[m]}")
    if args.replica:
        print("    ruler   replica   X  Y")
        for time, t, x, y in board.replica():
            print(f"{time:9d} {t:9d}   {x}  {y}")
