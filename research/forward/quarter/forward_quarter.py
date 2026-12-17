"""Find three-tick carries, replay their reloads and set command words.

Ray j is physical site t-j. The driver is a finite nonzero integer,
with ray zero in its low bit. A program is a time shift of this same
orbit. All displayed times are relative to the shifted starting row.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import direct, push, text
from research.general.rule30.rule30 import Row


def period(i):
    return 1024 << i


def bit(x, j):
    return (x >> j) & 1


def drive(x, u):
    return int(bool((x >> (u-2)) & 3))


def report(x, u):
    """Which adjacent ray reads the answer, and in how many ticks?"""
    if not bit(x, u-1):
        return u+1, 1
    return u+2, 1+bit(x, u+1)


def pick(left, right):
    """Shortest quarter turn in a supported three-tick interval."""
    for a, b in ((0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (0, 3)):
        if left[b] == right[a] and right[b] != left[a]:
            j = b-1 if left[b-1] ^ left[b] ^ right[b-1] ^ right[b] else a
            return a, j, b
    raise ValueError("Not a supported pulse")


@dataclass(frozen=True)
class Stage:
    i: int
    source: int
    target: int
    start: int
    load: int
    read: int
    finish: int
    control: int
    code: int
    sign: int

    @property
    def p(self):
        return period(self.i)

    @property
    def duration(self):
        return self.finish-self.load


@dataclass(frozen=True)
class Visit:
    source: int
    old: int
    control: int
    answer: int
    dest: int
    delay: int
    before: int
    after: int

    @property
    def action(self):
        return self.old ^ self.answer

    def observe(self, kind):
        if kind not in "sca" or len(kind) != 1:
            raise ValueError("Choose s (source), c (control) or a (action)")
        return {"s": self.source, "c": self.control, "a": self.action}[kind]


class Orbit:
    """Exact low prefixes. Keep a checkpoint every 256 ticks."""

    def __init__(self, seed=1, levels=5):
        if seed <= 0 or levels < 1:
            raise ValueError("Supply a finite nonzero seed and at least one level")
        self.seed = seed
        self.levels = levels
        self.width = 64
        while True:
            self.mask = (1 << self.width)-1
            self.cache = [seed & self.mask]
            markers = []
            for i in range(levels+1):
                changed = (self.at(period(i)) ^ seed) & self.mask
                j = (changed & -changed).bit_length()-1
                if j < 0 or j+2 >= self.width:
                    break
                markers.append(j)
            if len(markers) == levels+1:
                self.markers = tuple(markers)
                return
            self.width *= 2

    def at(self, t):
        j, k = divmod(t, 256)
        while len(self.cache) <= j:
            self.cache.append(direct(self.cache[-1], self.width, 256))
        return direct(self.cache[j], self.width, k)

    def marker_times(self, u, p, start):
        """Center a support test on a disagreement of the two masks."""
        end = start+4
        x, y = self.at(end), self.at(end+p)
        for t in range(end, end+p):
            if drive(x, u) != drive(y, u):
                active = x if drive(x, u) else y
                near = drive(push(active), u) or drive(push(push(active)), u)
                base = t if near else t-2
                left, right = ([bit(self.at(base+h+i), u) for i in range(4)]
                               for h in (0, p))
                return tuple(base+i for i in pick(left, right))
            x, y = push(x) & self.mask, push(y) & self.mask
        raise AssertionError("No change in drive")

    def calendar(self, phase=0):
        if phase < 0:
            raise ValueError("Use a nonnegative starting phase")
        zero = phase*period(0)
        start = zero
        schedule = []
        for i, (r, u) in enumerate(zip(self.markers, self.markers[1:])):
            p = period(i)
            load, read, finish = self.marker_times(u, p, start)
            a, b = self.at(read), self.at(read+p)
            active = a if drive(a, u) else b
            j = u-2 if bit(active, u-2) else u-1
            action = bit(self.at(load) ^ self.at(finish), u)
            code = action ^ bit(self.at(start), r)
            sign = action ^ bit(a, j)
            schedule.append(Stage(i, r, u, start-zero, load-zero, read-zero,
                                  finish-zero, j, code, sign))
            start = finish
        return tuple(schedule)

    def visit(self, s, k=0, phase=0, compare=True):
        t = phase*period(0)+k*s.p
        u = s.target
        a, b, c, z = (self.at(t+j) for j in (s.start, s.load, s.read, s.finish))
        source, old, control, answer = bit(a, s.source), bit(b, u), bit(c, s.control), bit(z, u)
        dest, delay = report(z, u)
        before = bit(z, dest)
        after = bit(self.at(t+s.finish+delay), dest)
        result = Visit(source, old, control, answer, dest, delay, before, after)
        if not (s.start+2 <= s.load <= s.read < s.finish <= s.load+3
                and s.finish+2 < s.load+s.p and s.finish <= s.start+s.p+6
                and drive(c, u) == control
                and result.action == source ^ s.code == control ^ s.sign
                and answer == bit(self.at(t+s.load+s.p), u)
                and after == before ^ answer):
            raise AssertionError(("ordinary", s, k, result))
        if compare:
            if control == 0:
                edited = direct(c ^ (1 << s.control), u+1, s.finish-s.read)
                if bit(edited, u) == answer:
                    raise AssertionError(("control edit", s, k))
            w = z ^ (1 << u)
            if (report(w, u) != (dest, delay)
                    or bit(direct(w, dest+1, delay), dest) == after):
                raise AssertionError(("answer edit", s, k))
            band = (1 << u)-(1 << s.source)
            alt = (b & ~band) | (self.at(t+s.load+s.p) & band)
            if (bit(alt, u) != old or bit(alt, s.source) == bit(b, s.source)
                    or bit(direct(alt, u+1, s.duration), u) == answer):
                raise AssertionError(("phase edit", s, k))
        return result

    def observe(self, phase=0, kinds=None):
        if kinds is None:
            kinds = "a"*self.levels
        if len(kinds) != self.levels:
            raise ValueError("One observation kind per level")
        return tuple(self.visit(s, phase=phase, compare=False).observe(kind)
                     for s, kind in zip(self.calendar(phase), kinds))

    def encode(self, word, kinds=None):
        """The unique phase in the first full cycle realizing the request."""
        if len(word) != self.levels or any(b not in (0, 1) for b in word):
            raise ValueError("One requested bit per level")
        phase = 0
        for i, v in enumerate(word):
            if self.observe(phase, kinds)[i] != v:
                phase += 1 << i
        return phase

    def initial(self, phase):
        """Generate the full finite patch at the chosen starting phase."""
        t = period(0)*phase
        return direct(self.seed, self.seed.bit_length()+2*t, t)

    def native(self, phase=0, visits=4):
        """Use orbit_fast in physical site coordinates."""
        if not EXE.is_file():
            raise RuntimeError("Build orbit_fast first")
        if visits < 1:
            raise ValueError("Use a positive visit count")
        row = Row(bin(self.seed)[2:], 1-self.seed.bit_length())
        points, edits = [], []
        for s in self.calendar(phase):
            for k in range(visits):
                v = self.visit(s, k, phase)
                t = phase*period(0)+k*s.p
                for n, j, value in ((s.start, s.source, v.source), (s.load, s.target, v.old),
                                    (s.read, s.control, v.control), (s.finish, s.target, v.answer),
                                    (s.finish, v.dest, v.before), (s.finish+v.delay, v.dest, v.after),
                                    (s.load+s.p, s.target, v.answer)):
                    points.append((t+n, t+n-j, value))
                if not v.control and k < 2:
                    edits.append(((t+s.read, t+s.read-s.control),
                                  [(t+s.finish, t+s.finish-s.target, 1-v.answer)]))
                if not k:
                    edits.append(((t+s.finish, t+s.finish-s.target),
                                  [(t+s.finish+v.delay, t+s.finish+v.delay-v.dest, 1-v.after),
                                   (t+s.p+s.load, t+s.p+s.load-s.target, 1-v.answer)]))
        name = None
        for edit, events in [(None, sorted(points))]+edits:
            name, actual = sample(row, [(t, j, 1) for t, j, _ in events], flip=edit)
            if [int(v) for v in actual] != [v for _, _, v in events]:
                raise AssertionError(("physical", edit))
        return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=lambda v: int(v, 0), default=1)
    parser.add_argument("--levels", type=int, default=5)
    parser.add_argument("--word", help="desired bits in increasing level order")
    parser.add_argument("--kinds", help="s, c or a (default) at each level")
    parser.add_argument("--visits", type=int, default=4)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    n = len(args.word) if args.word else args.levels
    if min(args.seed, n, args.visits) < 1:
        parser.error("Supply positive seed, levels and visit count")
    if args.word is not None and (not args.word or set(args.word)-{"0", "1"}):
        parser.error("Supply binary digits")
    if args.kinds is not None and (len(args.kinds) != n or set(args.kinds)-set("sca")):
        parser.error("Use s, c or a at each level")
    orbit = Orbit(args.seed, n)
    phase = orbit.encode(tuple(map(int, args.word)), args.kinds) if args.word else 0
    print(f"Phase {phase} at tick {period(0)*phase}, word {text(orbit.observe(phase, args.kinds))}")
    print("level   rays    load   read  finish    source old control answer")
    for s in orbit.calendar(phase):
        visits = [orbit.visit(s, k, phase) for k in range(args.visits)]
        columns = [text(getattr(v, name) for v in visits)
                   for name in ("source", "old", "control", "answer")]
        print(f"{s.i:5} {s.source:3}→{s.target:<3} {s.load:6} {s.read:6} {s.finish:7}    "
              + "  ".join(columns))
    if args.native:
        print(orbit.native(phase, args.visits))


if __name__ == "__main__":
    main()
