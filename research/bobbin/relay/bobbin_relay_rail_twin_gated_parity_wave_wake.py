"""Locate physical power-of-two taps behind a computed westward output."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave as wave
from research.general.orbits.orbits import sample


# Public compact layout, ordinary operands, same initial half-line as Wave.
EXAMPLES = (
    (696, 0, ()),
    (1228, 1, ()),
    (1228, 0, wave.PROGRAMS[0]),
    (1228, 3, wave.PROGRAMS[0]),
    (1228, 1, wave.PROGRAMS[1]),
)


def point(o, t, d):
    return t, o-t+d, 1


def clock(m):
    if m < 0:
        raise ValueError("negative rank")
    return 4 << m


def positions(x, o, start, levels, span, backend="auto"):
    """Take the first mismatch per delay without assuming its address."""
    probes = {point(o, start, 1)}
    plans = []
    for m in range(levels):
        p = clock(m)
        visits = [(point(o, start+p*d, d), point(o, start+p*(d+1), d))
                  for d in range(1, span+1)]
        for a, b in visits:
            probes.update((a, b))
        plans.append(visits)
    windows = sorted(probes)
    used, data = sample(x, windows, backend=backend)
    raw = dict(zip(windows, data))
    if int(raw[point(o, start, 1)]) == wave.band(start, 27):
        raise ValueError("the result matches the background")
    taps = []
    for visits in plans:
        d = next((d for d, (a, b) in enumerate(visits, 1) if raw[a] != raw[b]), None)
        if d is None:
            raise ValueError("widen the replay interval")
        taps.append(d)
    return used, tuple(taps)


class Run(NamedTuple):
    backend: str
    start: int
    taps: tuple
    ready: int
    words: tuple


def verify(base, index, program, guard=0, *, levels=2, span=144, backend="auto"):
    if min(levels, span) < 1:
        raise ValueError("positive level and span required")
    row = wave.launch(base, index, guard, program, backend=backend)
    release = wave.date(base)
    o, start = 2*release-908, release+len(program)
    used, taps = positions(row, o, start, levels, span, backend)
    if not all(a < b for a, b in zip(taps, taps[1:])):
        raise AssertionError("unordered taps")
    ready = start+max(clock(m)*d for m, d in enumerate(taps))
    n = 1 << levels
    # Compare fresh ordinary samples at every phase, including each
    # tap's control to the west. No computed answer enters either run.
    probes = [(t, o-t+d-1, 2)
              for t in range(ready, ready+8*n) for d in taps]
    _, data = sample(row, probes, backend=backend)
    bits = [[] for _ in taps]
    for i, (a, b) in enumerate(data):
        if a != "0":
            raise AssertionError("a control closed")
        bits[i % levels].append(int(b))
    for m, lane in enumerate(bits):
        p = clock(m)
        if any(a == b for a, b in zip(lane, lane[p:])):
            raise AssertionError("missing half-period complement")
    words = tuple(sum(w[s] << m for m, w in enumerate(bits)) for s in range(0, 8*n, 4))
    if set(words[:n]) != set(range(n)) or words[:n] != words[n:]:
        raise AssertionError("wrong register cycle")
    return Run(used, start, taps, ready, words)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="all compact examples with both guards")
    args = parser.parse_args()
    count = 0
    for base, index, program in (EXAMPLES if args.full else EXAMPLES[:1]):
        for guard in range(2 if args.full else 1):
            outcome = verify(base, index, program, guard)
            print(base, index, program, guard, outcome, flush=True)
            count += 1
    print(count, "ordinary launches, two direct forward replays per launch")


if __name__ == "__main__":
    main()
