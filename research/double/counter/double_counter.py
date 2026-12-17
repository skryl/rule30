"""Two signed counters, a 16-entry mask and exact stationary Rule 30 signals."""
import argparse
from dataclasses import dataclass

from research.compass.four_signed.compass_four_signed import BASE as CLOCK, MARKER, inverse
from research.double.port.double_port import BASE, b_delay, c_delay, code, debit, delay, read_a, sweep, wide_code
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row

TICKS = 64
WIDTH = 28
ENDINGS = ("", "11010110001", "00001101001", "01011101001")
RECEIVE = {v[-9:]: i for i, v in enumerate(ENDINGS) if i}


@dataclass(frozen=True)
class State:
    a: int
    b: int
    c: int
    mask: int = BASE

    def __post_init__(self):
        if not 0 <= self.a < 16 or not 0 <= self.mask < 65536:
            raise ValueError("expected a four-bit phase and a 16-bit mask")

    def advance(self):
        return State((self.a-1) % 16, self.b-(self.a != 0),
                     self.c-debit(self.a, self.b, self.mask), self.mask)

    def at(self, t):
        """Jump to any signed date in at most 31 single instructions."""
        q, r = divmod(t, 32)
        u = self
        for _ in range(r):
            u = u.advance()
        return State(u.a, u.b-30*q, u.c-16*q, self.mask)

    def tag(self):
        return int(self.b == 0) + 2*int(self.c == 0)

    def events(self):
        """Every zero date on the two-sided orbit, without scanning the gap."""
        reports = {}
        u = self
        for j in range(32):
            for amount, drift, bit in ((u.b, 30, 1), (u.c, 16, 2)):
                q, r = divmod(amount, drift)
                if not r:
                    t = j + 32*q
                    reports[t] = reports.get(t, 0) | bit
            u = u.advance()
        return reports

    def port(self, wide=False):
        return (wide_code if wide else code)(self.a, self.b, self.c, self.mask)

    def position(self, guarded=False, *, wide=False):
        """Leftmost physical cell of the entire 28- or 30-ray port."""
        if guarded and wide:
            raise ValueError("the wide port requires the pulse layout")
        return (80 if guarded else 222 if wide else 208) - TICKS*min(self.events())

    def residue(self, k):
        """The phase and the low k+2 digits of each register."""
        if k < 0:
            raise ValueError("expected a nonnegative precision index")
        modulus = 4 << k
        return State(self.a, self.b % modulus, self.c % modulus, self.mask)

    def coordinates(self, k):
        """Unique seed C and elapsed commands giving these low k+2 digits.

        Start at phase 0 with B=0. This solves two congruences directly
        without iterating through the orbit or the possible C seeds.
        """
        if k < 0:
            raise ValueError("expected a nonnegative precision index")
        modulus = 4 << k
        origin = State(0, 0, 0, self.mask)
        phase = (-self.a) % 16
        turns = (self.b-origin.at(phase).b)*pow(-15, -1, modulus) % modulus
        age = phase + 16*turns
        return (self.c-origin.at(age).c) % modulus, age

    def binary(self):
        """Input format of Rule30.Double.input, separate from the physical patch."""
        def signed(x):
            return str(int(x < 0)) + f"{abs(x):b}"[::-1]
        return (f"{self.mask:016b}"[::-1] + f"{self.a:04b}"[::-1]
                + "".join("1"+b for b in signed(self.b)) + "0" + signed(self.c))


def restore(a, i, j, mask=BASE):
    """Recover both amounts given any B-zero and C-zero dates."""
    b = -State(a, 0, 0, mask).at(i).b
    c = -State(a, b, 0, mask).at(j).c
    return State(a, b, c, mask)


def _write(x, bits):
    for b in bits:
        x = (x ^ ((x >> 1) | (x >> 2))) * 2 + int(b)
    return x


def _guard(x, tag):
    """Choose the first of four two-bit guards shielding the next 11 cells."""
    for i in range(4):
        y = _write(x, (i & 1,))
        if y % 512 == 167:
            continue
        z = _write(y, (i >> 1,))
        if all(sweep(z, k) % (1 << (9-k)) != 167 >> k for k in range(5)):
            return (sweep(z, 11) << 11) + 167 + 512*(3-tag)
    raise AssertionError("uncovered guard case")


def terminal(s, *, guarded=False, wide=False):
    """Physical row at the final marker. Its right edge is determined by the gap."""
    events = s.events()
    first, last = min(events), max(events)
    origin = first if guarded else first-2
    if guarded and wide:
        raise ValueError("the wide port requires the pulse layout")
    x = sweep(s.at(origin).port(wide), 4002 if wide else 1968)
    if not guarded:
        bits = "".join("0000000"+b for b in f"{s.mask:016b}")
        x = _write(x, bits[2:] + "0"*16 if wide else bits)
    x = _write(x, "0"*16)
    for date in range(first, last+1):
        tag = events.get(date, 0)
        if not tag:
            x = _write(x, "0"*TICKS)
        elif guarded:
            x = _guard(_write(x, "0"*51), tag)
        else:
            x = _write(x, "0"*8 + "1"*45 + ENDINGS[tag])
    if (x >> (80+TICKS*(last-origin)+14*wide)) != s.at(last).port(wide):
        raise AssertionError("marker preparation changed the upper rays")
    return Row(f"{x:b}"[::-1], left=CLOCK.left)


def install(s, backend="auto", *, guarded=False, wide=False):
    """The whole row at the requested launch, with fixed period-155 and blank tails.

    The default includes a mask record and the nine-sample temporal signal.
    guarded=True is the shorter spatial-only construction. Its decoder needs
    the mask convention as an additional argument. wide=True selects the
    30-ray layout with two physical digits per signed register.
    """
    anchor = terminal(s, guarded=guarded, wide=wide)
    z = -max(s.events())
    if z == 0:
        return anchor
    if z > 0:
        start = -93*z
        length = len(anchor.data)+TICKS*z-start
        _, (data,) = sample(anchor, [(TICKS*z, start, length)], backend)
    else:
        start = 992*z
        data = inverse(-TICKS*z, cone(anchor, start-TICKS*z, len(anchor.data)), backend)
    return Row(data, start, left=CLOCK.left)


def _edge(row):
    if row.right.strip("0") or "1" not in row.data:
        raise ValueError("expected a rightmost one in the patch and a blank right side")
    return row.start + row.data.rindex("1")


def read_mask(row, backend="auto"):
    """Recover the 16 fields using only the rightmost 156 cells and their address."""
    r = _edge(row)
    offset = (r-107) % TICKS
    if offset not in (0, 16):
        raise ValueError("misaligned controller")
    t = TICKS*((170-r)//TICKS - 2)
    bits = cone(row, r-155, r+1)
    if t < 0:
        bits = inverse(-t, bits, backend)
    x = sweep(int(bits[::-1], 2), max(t, 0))
    # At this launch the sampled rays start at -176 or -160.
    mask = 0
    x = sweep(x, 56-offset)
    for k in reversed(range(16)):
        mask |= ((x >> (8*k)) & 1) << k
        x = sweep(x, 8)
    return mask


def read_flags(raw):
    """Zero means no report, one means B, two means C and three means both."""
    if raw[:9] != MARKER:
        return 0
    v = 3-int(raw[9:11][::-1], 2)
    if v == 0:
        raise ValueError("marker without an active flag")
    return v


def _dates(row, lo, hi, backend):
    """Read all command dates in a finite signed interval from the same row."""
    start = min(0, TICKS*lo)
    if start:
        left = -TICKS*hi
        target = cone(row, left, _edge(row)+1)
        row = Row(inverse(-start, target, backend), left+start)
    windows = [(TICKS*k-start, 0, 11) for k in range(lo, hi+1)]
    return sample(row, windows, backend)[1]


def decode(row, backend="auto", *, guarded_mask=None):
    """Recover the launch state from its canonical patch. No launch date is given."""
    r = _edge(row)
    if (r-107) % TICKS not in ((0, 16) if guarded_mask is None else (0,)):
        raise ValueError("misaligned controller")
    a = read_a(int(cone(row, r-27, r+1)[::-1], 2))
    mask = read_mask(row, backend) if guarded_mask is None else guarded_mask
    first = (170-r)//TICKS + (2 if guarded_mask is None else 0)
    # The patch length bounds the separation. Doubling the search avoids
    # scanning the much longer guard region on large positive inputs.
    limit = first+len(row.data)//TICKS
    i = j = None
    lo, width = first, 4
    while lo <= limit:
        hi = min(limit, lo+width-1)
        for k, raw in enumerate(_dates(row, lo, hi, backend), lo):
            v = read_flags(raw)
            if v & 1:
                i = k
            if v & 2:
                j = k
            if i is not None and j is not None:
                return restore(a, i, j, mask)
        lo, width = hi+1, 2*width
    raise ValueError("missing zero dates in launch patch")


def whole_step(s, backend="auto", *, guarded=False, wide=False):
    """Compare the next encoding on a full finite patch and one left period."""
    x = install(s, backend, guarded=guarded, wide=wide)
    y = install(s.advance(), backend, guarded=guarded, wide=wide)
    left = min(x.start-TICKS, y.start)-len(x.left)
    stop = max(_edge(x)+TICKS, _edge(y))+1
    _, (result,) = sample(x, [(TICKS, left, stop-left)], backend)
    return result == cone(y, left, stop)


def edit_flags(row, tick, backend="auto"):
    """Rerun the orbit twice, changing just one of the two enabled flag wires."""
    windows = [(tick, 0, 11), (tick+1, 9, 1)]
    _, (raw, out) = sample(row, windows, backend)
    v = read_flags(raw)
    if not v:
        raise ValueError("no marker at the chosen tick")
    results = []
    for k in range(2):
        _, (_, new) = sample(row, windows, backend, flip=(tick, 9+k))
        if int(new) != ((v ^ (1 << k)) != 3):
            raise AssertionError("incorrect gate after a flag edit")
        results.append(int(new))
    return int(out), *results


@dataclass(frozen=True)
class Replay:
    ticks: int
    launches: tuple
    reports: dict


def six_read(bits):
    """Adaptive report decoder on a chronological nine-tick window (wide layout)."""
    if len(bits) != 9:
        raise ValueError("expected a nine-tick window")
    b, c = bits[1] == "1", bits[2] == "1"
    selected = bits[5 if b and c else 3]
    if bits[0] == "0" and bits[8] == "1" and bits[4] != bits[2] and selected == "1":
        return int(b) + 2*int(c)
    return 0


def replay(s, rounds=8, backend="auto", *, guarded=False, wide=False):
    """Replay a single unedited cone. Tick zero here is the requested launch.

    Start 64 ticks earlier for a complete observation window even at zero.
    Every launch, intermediate marker, nine-sample word and gate is checked.
    """
    if rounds < 0:
        raise ValueError("expected nonnegative command count")
    row = install(s.at(-1), backend, guarded=guarded, wide=wide)
    width = WIDTH+2*wide
    position = _edge(row)-width+1
    finish = (rounds+1)*TICKS+1
    launches = []
    windows = [(k, 0, 11) for k in range(finish+1)]
    u = s.at(-1)
    for n in range(-1, rounds+1):
        t = (n+1)*TICKS
        j = position+t
        launches.append((n*TICKS, j, u))
        windows.append((t, j, width))
        if n < rounds:
            d = delay(u.a, u.mask)
            if wide:
                b = b_delay(u.a)
                c, e = c_delay(u.a, u.mask)
                windows.extend(((t+b, j+b+1, 1), (t+c, j+c, 1), (t+e, j+e+1, 1)))
                j += 2
            windows.extend(((t+d, j+d, 1), (t+63, j+64, 3)))
            if u.mask == BASE:
                windows.append((t+27, j+27, 1))
        u = u.advance()
    windows.sort()
    _, raw = sample(row, windows, backend)
    seen = dict(zip(windows, raw))
    hits = {}
    events = s.events()
    recent = ""
    for k in range(finish+1):
        tick = k-TICKS
        window = seen[k, 0, 11]
        expect = events.get(tick//TICKS, 0) if tick % TICKS == 0 else 0
        v = read_flags(window)
        if v != expect:
            raise AssertionError(("spatial", tick, v, expect))
        if v:
            if tick >= 0:
                hits[tick] = v
            if int(seen[k+1, 0, 11][9]) != (v != 3):
                raise AssertionError(("gate", tick))
        if not guarded:
            recent = recent[-8:] + window[0]
            if k >= 8 and RECEIVE.get(recent, 0) != expect:
                raise AssertionError(("temporal", tick, recent, expect))
            if wide and k >= 8 and six_read(recent) != expect:
                raise AssertionError(("six-read", tick, recent, expect))
            if not wide and k >= 7:
                word = recent[-8:]
                six = word[:2]+word[3:5]+word[6:]
                if (word == "11101001") != (expect == 3) or (six == "110101") != (expect == 3):
                    raise AssertionError(("coincidence", tick, word))
    for tick, j, u in launches:
        t = tick+TICKS
        if int(seen[t, j, width][::-1], 2) != u.port(wide):
            raise AssertionError(("controller", tick))
        if tick < rounds*TICKS:
            d = delay(u.a, u.mask)
            if wide:
                b = b_delay(u.a)
                c, e = c_delay(u.a, u.mask)
                hb = int(seen[t+b, j+b+1, 1])
                hc = int(seen[t+c, j+c, 1]) ^ int(seen[t+e, j+e+1, 1])
                if (hb, hc) != (u.b >> 1 & 1, u.c >> 1 & 1):
                    raise AssertionError(("high digits", tick, hb, hc))
                j += 2
            cell = seen[t+d, j+d, 1]
            low = seen[t+63, j+64, 3]
            if (int(cell), int(low[0]), "1" in low[1:]) != (u.c & 1, u.b & 1, u.a != 0):
                raise AssertionError(("read", tick, cell, low))
            if u.mask == BASE and int(seen[t+27, j+27, 1]) != (u.c & 1):
                raise AssertionError(("base read", tick))
    return Replay(finish+1, tuple(launches[1:]), hits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", type=int, default=3)
    parser.add_argument("b", nargs="?", type=int, default=2)
    parser.add_argument("c", nargs="?", type=int, default=1)
    parser.add_argument("--mask", type=lambda s: int(s, 0), default=BASE)
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    layouts = parser.add_mutually_exclusive_group()
    layouts.add_argument("--wide", action="store_true", help="two live bits per register")
    layouts.add_argument("--guarded", action="store_true", help="short spatial-only layout")
    parser.add_argument("--edit", action="store_true", help="separate one-cell comparisons")
    args = parser.parse_args()
    state = State(args.a, args.b, args.c, args.mask)
    data = install(state, args.backend, guarded=args.guarded, wide=args.wide)
    recovered = decode(data, args.backend, guarded_mask=state.mask if args.guarded else None)
    if recovered != state or not whole_step(state, args.backend, guarded=args.guarded, wide=args.wide):
        raise AssertionError("failed to decode or return the complete state")
    print(f"{len(data.data)} cells starting at {data.start}, decoded {recovered}")
    run = replay(state, args.rounds, args.backend, guarded=args.guarded, wide=args.wide)
    print("    tick    port    A       B       C   flags")
    for t, pos, u in run.launches:
        print(f"{t:8d} {pos:7d} {u.a:4d} {u.b:7d} {u.c:7d}   {('-', 'B', 'C', 'BC')[u.tag()]}")
    print(f"Checked {run.ticks} rows including warmup. Reports {run.reports}")
    if args.edit:
        for t in run.reports:
            out, b, c = edit_flags(data, t, args.backend)
            print(f"Site 9 at {t+1} returned {out}, edit B gave {b}, edit C gave {c}")
