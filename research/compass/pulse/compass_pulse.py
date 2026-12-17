"""Raw arbitrary-word zero test and conditional counter, on one Rule 30 row."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.contact.watch_head_contact import Source


def forward(x, ticks, depth=None):
    """Bit d denotes ray -d. Omitted higher bits have no effect to the right."""
    if depth is None:
        for _ in range(ticks):
            x ^= x << 1 | x << 2
    else:
        mask = (1 << (depth+1))-1
        x &= mask
        for _ in range(ticks):
            x = (x ^ (x << 1 | x << 2)) & mask
    return x


def panel(word, offset=0):
    """Nearest pair first. A bit is accompanied by itself or a zero."""
    x = 0
    for k, ch in enumerate(binary(word), 1):
        x |= int(ch) * (1 if k % 2 else 3) << (2*(k+offset))
    return x


@lru_cache(maxsize=128)
def distance(i):
    return Source().distances(i+1)[-1]


def choose(word):
    """Use the first sufficiently distant address to keep replays short."""
    i = 0
    while distance(i) < 2*(len(word)+2)+2:
        i += 1
    return i


@dataclass(frozen=True)
class Job:
    word: str
    index: int
    width: int

    def __post_init__(self):
        binary(self.word)
        if self.index < 0 or self.width < 1 or self.L < self.K:
            raise ValueError("need a positive precision and a sufficiently distant address")

    @classmethod
    def encoded(cls, word, b):
        """The uniform sufficient address and width in Pulse.job."""
        if b < 0:
            raise ValueError("the starting count is unsigned")
        return cls(word, 2*(len(word)+2)+1, max(1, b.bit_length())+1)

    @property
    def K(self):
        return len(self.word)+2

    @property
    def L(self):
        return (distance(self.index)-2)//2

    @property
    def offset(self):
        return self.L-self.K

    @property
    def flag(self):
        return -2*self.L

    @property
    def source(self):
        return -2*self.offset

    @property
    def floor(self):
        return self.tap(self.width)

    def tap(self, j):
        if j < 0:
            raise ValueError("negative address")
        return -distance(self.index+j)

    def crossing(self, j):
        return (self.flag-self.tap(j)+1)//2

    @property
    def enabled(self):
        return int("1" not in self.word)

    @property
    def period(self):
        if self.enabled:
            return 1 << self.index
        return 1 << (-self.floor-1)

    def phase(self, b):
        if b < 0:
            raise ValueError("the starting count is unsigned")
        return (b+1) << self.index

    def prepare(self, b, backend="auto"):
        """Return the real installation and the reference without the pulse.

        The reference is only for a separate comparison run. Neither the
        source phase nor the inverse sweep branches on the zero test.
        """
        depth = -self.floor
        start = self.phase(b)+self.offset
        launch = forward(1, start)
        prefix = panel(self.word, self.offset)
        upper = forward(prefix, self.K, -self.flag-2)
        bank = forward(launch, self.K, depth)
        target = upper | (bank & (-1 << -self.tap(0)))
        bias = int(inverse(self.K, f"{target:0{depth+1}b}", backend), 2)
        reference = (launch & (-1 << (depth+1))) | bias
        actual = (launch & ((2 << -self.source)-1)) | reference
        left = min(self.floor, -2*start)

        def row(x):
            return Row(f"{x:0{1-left}b}", left)

        return row(actual), row(reference)

    def decode(self, raw):
        """Read only raw tap values, from low to high, at a decision."""
        b = 0
        for j, observed in enumerate(binary(raw)):
            d = -self.tap(j)
            expected = forward(1, self.phase(b)+self.L, d) >> d
            if expected != int(observed):
                b += 1 << j
        return b


@dataclass(frozen=True)
class Decision:
    tick: int
    flags: str
    raw: str
    value: int
    writes: str


def replay(job, b, rounds, backend="auto", *, precision=None):
    """Observe rounds+1 decisions and their physical writes on one orbit.

    The two observation periods can be very different. For large idle
    periods use rounds=0 to sample the first gate and all its writes.
    """
    if precision is None:
        precision = job.width
    if rounds < 0 or precision < 1 or (not job.enabled and precision > job.width):
        raise ValueError("invalid round count or unsupported precision")
    row, _ = job.prepare(b, backend)
    windows = []

    def request(t, ray, width, key):
        windows.append((t, t+ray, width, key))

    taps = [job.tap(j) for j in range(precision)]
    lo = min(job.floor, taps[-1])
    for n in range(rounds+1):
        start = job.period*n
        gate = start+job.K
        request(start, job.flag+2, job.source-job.flag-1, (n, "word"))
        request(gate, lo, job.flag+2-lo, (n, "gate"))
        request(gate+2, taps[0]-1, 1, (n, "carry"))
        for j, tap in enumerate(taps):
            request(gate+job.crossing(j), tap, 1, (n, j))
    windows.sort(key=lambda w: w[0])
    used, data = sample(row, [w[:3] for w in windows], backend)
    samples = {w[-1]: v for w, v in zip(windows, data)}
    records = []
    last = {}
    for n in range(rounds+1):
        tick = job.period*n+job.K
        expected = b+n*job.enabled
        word = samples[n, "word"]
        if word != cone(row, job.flag+2, job.source+1) or word[-1] != "1":
            raise AssertionError(("launch", n, word))
        gate = samples[n, "gate"]
        raw = "".join(gate[t-lo] for t in taps)
        value = job.decode(raw)
        if gate[-2:] != str(job.enabled)*2 or value != expected % (1 << precision):
            raise AssertionError(("gate", n, gate, raw, value, expected))
        carry = int(gate[taps[0]-1-lo]) ^ (job.enabled & (expected & 1))
        if int(samples[n, "carry"]) != carry:
            raise AssertionError(("carry", n))
        writes = []
        for j, tap in enumerate(taps):
            selected = "1" not in gate[tap+1-lo:job.flag-lo]
            if selected != ((expected+1) % (1 << j) == 0):
                raise AssertionError(("select", n, j, gate))
            if not selected:
                writes.append("-")
                continue
            old = int(raw[j])
            new = int(samples[n, j])
            if old != 1 ^ (expected >> j & 1) or new != old ^ job.enabled:
                raise AssertionError(("crossing", n, j, old, new))
            if j in last and last[j] != (n, old):
                raise AssertionError(("reuse", n, j, last[j], old))
            last[j] = n+(1 << j if job.enabled else 1), new
            writes.append(str(new))
        records.append(Decision(tick, gate[-2:], raw, value, "".join(writes)))
    return used, records


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="000")
    p.add_argument("b", type=int, nargs="?", default=7)
    p.add_argument("--rounds", type=int, default=0)
    p.add_argument("--width", type=int, default=1)
    p.add_argument("--precision", type=int)
    p.add_argument("--index", type=int)
    p.add_argument("--backend", default="auto",
                   choices=("auto", "avx512", "avx2", "scalar", "python"))
    args = p.parse_args()
    index = choose(args.word) if args.index is None else args.index
    job = Job(args.word, index, args.width)
    used, records = replay(job, args.b, args.rounds, args.backend, precision=args.precision)
    print(used, "index", job.index, "period", job.period, "gate rays", job.flag, job.flag+1)
    print("    tick  W G  taps    residue   writes")
    for d in records:
        print(f"{d.tick:8d}  {d.flags[0]} {d.flags[1]}  {d.raw:8s} {d.value:5d}   {d.writes}")
