"""Test the far-reader obstruction on raw Rule 30 rows and exact moving tails."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG, check
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


PERIOD = 131072
BASE = seed(1, 1, 1)


def patch(*depths):
    """Add highs at the indicated depths, without changing the protected head."""
    if any(d < 15 for d in depths):
        raise ValueError("the first editable depth is 15")
    left = max(depths, default=0)
    data = ["0"]*left
    for d in depths:
        data[left-d] = "1"
    return Row("".join(data)+BASE.data, -left)


def frames(row, count, width):
    """Include clock zero. Cell -width is the low bit of each packed tail."""
    if count < 0 or width < 15:
        raise ValueError("supply a nonnegative count and at least 15 western cells")
    if row.right != "0" or row.start+len(row.data) > 32:
        raise ValueError("the eastern half-line must vanish beyond site 31")
    value = int(cone(row, -width, 32)[::-1], 2)
    result = [value]
    for _ in range(count):
        for _ in range(PERIOD):
            value ^= (value >> 1) | (value >> 2)
        result.append(value)
    return result


def depth(value, width):
    """Depth of the nearest high west of the origin, or None outside the sample."""
    bits = value & ((1 << width)-1)
    return width+1-bits.bit_length() if bits else None


@dataclass(frozen=True)
class Visit:
    clock: int
    marker: int
    slot: int
    old: int
    new: int


def require_runner(backend):
    if backend == "python" or not EXE.is_file():
        raise RuntimeError("run make orbit_fast and choose a native backend")


def native(row, count=8, width=64, backend="auto"):
    """Sample the input, clock, operands, raw contacts and corrected physical writes."""
    if count < 1 or width < 19:
        raise ValueError("supply at least one clock and 19 western cells")
    require_runner(backend)
    expected = frames(row, count, width)
    span = (width-1)//2+5
    starts = [PERIOD*i for i in range(1, count+1)]
    requests = []
    for s in starts:
        requests.extend([(s-2048+15, s-2048+16, 1), (s, s-width, width+32)])
        requests.extend((s+t, s-t-1, 9) for t in range(span))
    engine, output = sample(row, requests, backend)
    data = dict(zip(requests, output))
    visits = []
    for n, s in enumerate(starts, 1):
        initial = data[s, s-width, width+32]
        if int(initial[::-1], 2) != expected[n]:
            raise AssertionError(("moving-tail disagreement", s))
        if initial[width+3:] != TAG or initial[width-14:width] != "0"*14:
            raise AssertionError(("not a far clock", s))
        prior = data[s-2048+15, s-2048+16, 1]
        cells = [data[s+t, s-t-1, 9] for t in range(span)]
        d = depth(expected[n], width)
        if d is None or d+1+d%2 > width:
            raise AssertionError(("increase the sample width", s))
        rec = check(s, prior, initial[:width+2], cells)
        if d != 2*rec.delay-rec.side or rec.p != 1 or rec.new == rec.old:
            raise AssertionError(("wrong far scan", s, d, rec))
        visits.append(Visit(n, d, rec.depth, rec.old, rec.new))
    return engine, visits


def advanced(backend="auto"):
    """Rebase the entire finite row after one clock, including both light-cone edges."""
    require_runner(backend)
    _, (word,) = sample(BASE, [(PERIOD, -PERIOD, 2*PERIOD+32)], backend)
    return Row(word, -2*PERIOD)


def verify(count=8, backend="auto"):
    if count < 4:
        raise ValueError("use at least four clocks to test the exceptional rank")
    engine, base = native(BASE, count, backend=backend)
    groups = {"base": base}
    for d in (17, 18):
        _, trial = native(patch(d), count, backend=backend)
        for ref, cur in zip(base, trial):
            if ref.marker == d:
                if cur.marker <= d:
                    raise AssertionError(("expected deeper visit", ref, cur))
            elif cur.marker != min(d, ref.marker):
                raise AssertionError(("unexpected marker", ref, cur))
        groups[f"depth {d}"] = trial
    _, shifted = native(advanced(backend), count-1, backend=backend)
    if any(Visit(x.clock+1, x.marker, x.slot, x.old, x.new) != y
           for x, y in zip(shifted, base[1:])):
        raise AssertionError("phase shift changed a read or write")
    groups["advanced"] = shifted
    return engine, groups


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=8)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, groups = verify(args.count, args.backend)
    print(engine)
    for label, visits in groups.items():
        print(label, "markers", *(v.marker for v in visits))
        print(label, "slots", *(v.slot for v in visits))
        print(label, "outputs", *(v.new for v in visits))
