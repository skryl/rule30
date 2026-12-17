"""Recover recurrent Flare reports from the OR of just two neighboring sites."""
from argparse import ArgumentParser
from bisect import bisect_left
from dataclasses import dataclass

from research.flare.first.flare_first import bit, flight, step
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary

CLOCK = "10110010011"
QUIET = frozenset((CLOCK * 2)[i:i+6] for i in range(11))


def detect(trace):
    """Read the scalar stream chronologically, returning alarm end times."""
    bits = binary(trace)
    return tuple(t for t in range(5, len(bits)) if bits[t-5:t+1] not in QUIET)


def _advance(z, width):
    """Every successor with both exterior bits left unspecified."""
    return {step(2*z + a + (b << (width+1))) % (1 << width)
            for a in range(2) for b in range(2)}


def certify():
    """Forward and backward reachability, independent of Lean's preimage proof."""
    assert len({v[:5] for v in QUIET}) == 11
    pairs = tuple(bit(6+39*j) + 2*bit(7+39*j) for j in range(11))
    assert CLOCK == "".join("1" if d else "0" for d in pairs)
    space = range(1 << 11)
    edges = [_advance(z, 11) for z in space]
    allowed = tuple({z for z in space if bool(z % 4) == bool(d)} for d in pairs)
    # Simultaneously compute all eleven clock rotations. Extend the past
    # by seventeen samples and the future by seven around the target time.
    past = future = allowed
    for _ in range(17):
        past = tuple({v for z in past[i-1] for v in edges[z]} & good
                     for i, good in enumerate(allowed))
    for _ in range(7):
        future = tuple({z for z in good if edges[z] & future[(i+1) % 11]}
                       for i, good in enumerate(allowed))
    for a, b, pair in zip(past, future, pairs):
        assert {z % 4 for z in a & b} == {pair}
    # Do not reset to the loose phase-zero mask at the end of a flight.
    states = {z for z in range(32) if flight()[25] >> z & 1}
    for t in range(25, 30):
        p = 47+39*t-t//2
        states = {step(bit(p-2)+2*bit(p-1)+4*z+128*b) >> (1-t % 2) & 31
                  for z in states for b in (0, 1)}
    assert states == {6, 14, 22, 30}
    return pairs


@dataclass(frozen=True)
class Record:
    backend: str
    trace: str
    reports: tuple[int, ...]
    horizontal: int | None
    checked: int

    @property
    def first(self):
        return next(iter(self.reports), None)


def replay(row, through, *, flips=(), backend="auto"):
    """Only the two-site query drives detection. The four-site read audits timing."""
    if through < 0:
        raise ValueError("negative horizon")
    flips = tuple(flips)
    runner, cells = sample(row, ((t, -6, 2) for t in range(through+1)), backend, flips=flips)
    trace = "".join("0" if s == "00" else "1" for s in cells)
    reports = detect(trace)
    _, raw = sample(row, ((t, -2, 4) for t in range(through+1)), backend, flips=flips)
    f = next((i for i, word in enumerate(raw) if word == "0011"), None)
    expected = None if f is None or through < f+12 else f+12
    if next(iter(reports), None) != expected:
        raise AssertionError(("first", f, reports[:3]))
    count = 0 if f is None else max(0, 1+(through-f-42)//39)
    for k in range(count):
        i = bisect_left(reports, f+26*k+14)
        if i == len(reports) or reports[i] > f+39*k+42:
            raise AssertionError(("missing report", f, k))
    return Record(runner, trace, reports, f, count)


def intercept(m, halt, *, edit=None, extra=390, backend="auto"):
    """An actual live probe edit, with all six-tick windows spanning it retained."""
    from research.flare.intercept.flare_intercept import PERIOD, STEP, inputs, encode
    x = encode(inputs(m)[int(halt)])
    flips = []
    if edit is not None:
        if not halt or not 2*m+1 <= edit <= 4*m+1:
            raise ValueError("expected a generated turn or its empty appointment")
        flips.append((PERIOD*edit, 21+STEP*(4*m+1-edit)))
    return replay(x, PERIOD*(4*m+1)+52+extra, flips=flips, backend=backend)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--pairs", type=int, default=3)
    p.add_argument("--extra", type=int, default=390)
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    if a.pairs < 1 or a.extra < 0:
        p.error("positive pair count and nonnegative extra horizon required")
    print("quiet pair cycle", certify())
    print("quiet scalar windows", *sorted(QUIET))
    for label, halt, edit in (("productive", False, None), ("draining", True, None),
                              ("generated veto", True, 2*a.pairs+1)):
        r = intercept(a.pairs, halt, edit=edit, extra=a.extra, backend=a.backend)
        print(label, "0011 at", r.horizontal, "first reports", r.reports[:8],
              "complete intervals", r.checked)


if __name__ == "__main__":
    main()
