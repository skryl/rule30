"""Replay literal NOR neighbourhoods and their one-tick or two-tick feedback."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_wire as wire
from research.general.orbits.orbits import sample


class Report(NamedTuple):
    address: int
    half_period: int
    offset: int
    visits: tuple
    feedback_stride: int
    feedback_start: int


def tied(rows, s):
    """The offset-seven gate and the two-tick NOR companion."""
    for t in range(s, len(rows)-2, 2):
        _, _, _, _, _, d, e, f, j = rows[t]
        if (d != e or e != rows[t-2][2] or f != rows[t-4][2]
                or rows[t+1][7] != ((1-e) & f) or rows[t+2][7] != e
                or rows[t+2][8] != (1-(f | j))):
            return False
    return True


def audit(raw, d, p):
    if p <= 0 or p % 4 or len(raw) < 8*p+20 or any(len(r) != 9 for r in raw):
        raise ValueError("expected nine adjacent lanes and at least eight half periods")
    rows = [tuple(map(int, r)) for r in raw]
    for u, v in zip(rows, rows[1:]):
        if u[1] != 1 or v[2] == u[0] or v[3] != 1-(u[2] | u[3]):
            raise AssertionError("broken mirror or raw NOR")
        if any(v[i] != u[i-2] ^ (u[i-1] | u[i]) for i in range(4, 9)):
            raise AssertionError("broken local Rule 30 transition")
    if any(u[2] == v[2] for u, v in zip(rows, rows[p:])):
        raise AssertionError("source is not complemented at the half period")
    # Decide the gate offset with a finite test on two pins.
    mode = not any(u[2] & u[3] for u in rows[:2*p])
    j = 7 if mode else 3
    matches = {}
    for t, (u, v) in enumerate(zip(rows, rows[1:])):
        left, a, right = u[j-2:j+1]
        if left != (a if mode else 1):
            continue
        b = right ^ mode
        if v[j] != 1-(a | b):
            raise AssertionError("wrong NOR result")
        matches[t] = 2*a+b
    width = 3*p+7
    for t in range(len(rows)-width):
        if set(matches.get(s) for s in range(t, t+width)) - {None} != set(range(4)):
            raise AssertionError("missing local input pair")
    visits = tuple(next(t for t, v in matches.items() if v == i) for i in range(4))
    s = 0
    if mode:
        s = next((r for r in range(4, p+8) if tied(rows, r)), None)
        if s is None:
            raise AssertionError("no tied feedback phase")
    return Report(d, p, j, visits, 2 if mode else 1, s)


def verify(*, deep=False, backend="auto"):
    wake = wire.write.wake
    base, index, program = wake.EXAMPLES[0]
    x = wake.wave.launch(base, index, 0, program, backend=backend)
    release = wake.wave.date(base)
    o = 2*release-908
    levels, span, wait = (3, 214256, 524288) if deep else (2, 144, 1280)
    t = release+wait
    p = wake.clock(levels-1)
    probe = [(s, o-s, span+1) for s in range(t, t+3*p+1)]
    _, raw = sample(x, probe, backend=backend)
    taps = wire.write.audit(raw, levels)
    sites = [(s, o-s+d, 9) for s in range(t, t+8*p+20) for d in taps]
    engine, rows = sample(x, sites, backend=backend)
    reports = tuple(audit(rows[i::levels], d, wake.clock(i)) for i, d in enumerate(taps))
    return engine, t, reports


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="include the third generated tap")
    print(verify(deep=parser.parse_args().deep))


if __name__ == "__main__":
    main()
