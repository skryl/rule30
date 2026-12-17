"""Stationary 01 after a real Queue extension, on a promise of one variable bit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import Board, Program, encode, evolve, header, launch
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.watch.ray.watch_ray import FINISH, Reader, bits, hop, key


COPY = Program(("1",))
PANEL = Board(0, header(COPY))


def bare(k):
    """The reference board at strobe zero, through tap k."""
    return evolve(int(PANEL.header[::-1], 2) << PANEL.distance(k), 1)


@lru_cache(maxsize=128)
def rise(d, k):
    """The first positive multiple of 2**d showing one on the bare tap."""
    if d < 0 or d > k:
        raise ValueError("need a stride no greater than the half-period")
    x = bare(k)
    for i in range(1, 1+(1 << (k-d))):
        x = evolve(x, PANEL.P << d)
        if x & 1:
            return i << d
    raise AssertionError("the half-period must complement the initial zero")


@dataclass(frozen=True)
class Request:
    before: int = 0
    after: int = 0
    repeats: int = 0

    def __post_init__(self):
        if min(self.before, self.after, self.repeats) < 0:
            raise ValueError("negative field")

    def tape(self, v):
        if v not in (0, 1):
            raise ValueError("one binary data cell")
        return "0"*self.before + str(int(v)) + "0"*self.after

    @property
    def k(self):
        return 3*(self.before+self.after+1+self.repeats)+2

    @property
    def ray(self):
        return -PANEL.distance(self.k)

    @property
    def rise(self):
        return rise(3*self.before+1, self.k)

    @property
    def capture(self):
        return PANEL.P*((3 << self.k)+self.rise-launch(0, self.tape(1)))

    def history(self, v, backend="auto"):
        row = encode(COPY, self.tape(v), backend)
        x = int(cone(row, self.ray, len(PANEL.header))[::-1], 2)
        z, path = x, []
        for _ in range(self.capture):
            path.append(key(z))
            z = hop(z)
        reader = Reader(0, (0,), x, 0, tuple(path), 0, (), FINISH, "")
        return reader

    def inspect(self, v):
        """Check the contact without compiling the long stationary rail."""
        x = evolve(bare(self.k), PANEL.P*launch(0, self.tape(v)))
        times = [self.capture]
        if v:
            times = [PANEL.P*((m << self.k)-launch(0, self.tape(1)))
                     for m in (1, 2, 3)] + times
        out, prev = [], 0
        for tick in times:
            x = evolve(x, tick-prev)
            out.append((tick, x & 1))
            prev = tick
        if [bit for _, bit in out] != ([1, 0, 1, 0] if v else [1]):
            raise AssertionError(out)
        return out


@dataclass(frozen=True)
class Contact:
    site: int
    tick: int
    report: int
    first: int | None
    checked: int
    flipped_first: int | None


def run(request, v, backend, diagnostic):
    """Build exactly the causal cone required by the finite replay.

    The proof gives infinite silence for the live branch. Finite tests
    below check silence only through the stated tick.
    """
    reader = request.history(v, backend)
    pos = reader.origin(0)+1
    n = reader.depth
    report = reader.deadline(0)+1
    margin = report+65
    rail = reader.rail(0, margin+pos)
    payload = bits(reader.initial, reader.initial.bit_length())
    data = (rail[::-1]+payload).translate(bytes.maketrans(b"\0\1", b"01")).decode()
    row = Row(data, -margin)
    # This left window covers everything before the sampled cell which
    # can influence the rest of the stationary detector's finite replay.
    lo = n-margin
    width = len(PANEL.header)-request.ray
    lamps = [(i, 0, 2) for i in range(margin)]
    history = [(i, pos+i, width) for i in range(n+1)]
    windows = sorted(lamps+history+[(n, lo, pos+n-lo)])
    name, out = sample(row, windows, backend)
    first, control = None, None
    z = reader.initial
    for (t, i, _), raw in zip(windows, out, strict=True):
        if i == 0:
            if first is None and raw == "01":
                first = t
        elif i == lo:
            control = raw
        else:
            if int(raw[::-1], 2) != z:
                raise AssertionError(("altered Queue ray", t))
            if t == n and (z & 1) != 1-v:
                raise AssertionError(("wrong captured bit", t))
            z = hop(z)
    if control is None or first != (None if v else report):
        raise AssertionError(("unexpected alarm", v, first, report))
    altered = None
    if diagnostic:
        _, comparison = sample(row, lamps, backend, flip=(n, pos+n))
        altered = next((i for i, a in enumerate(comparison) if a == "01"), None)
        if altered != (report if v else None):
            raise AssertionError(("one-cell diagnostic", v, altered))
    return name, control, Contact(pos+n, n, report, first, margin-1, altered)


def replay(request=Request(), backend="auto", diagnostic=False):
    zero, one = (run(request, v, backend, diagnostic) for v in (0, 1))
    if zero[:2] != one[:2]:
        raise AssertionError("the capture controllers differ")
    return zero[0], zero[2], one[2]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=int, default=0)
    parser.add_argument("--after", type=int, default=0)
    parser.add_argument("--repeats", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    q = Request(args.before, args.after, args.repeats)
    print(f"Tap {q.k}, ray {q.ray}, rise {q.rise} strobes")
    for b in (0, 1):
        print(q.tape(b), q.inspect(b))
    if args.replay:
        device, *results = replay(q, args.backend, args.diagnostic)
        print(device)
        for bit, result in enumerate(results):
            print(q.tape(bit), result)
