"""A low raw contact surviving every comparison, with distinct high decoys.

All shifts and half-periods in the small phase replay are toy values.
The literal tag tapes, launch arithmetic and reduced Rule 30 detector
are exercised directly. The actual coupled clock is proved in Lean.
"""
from dataclasses import dataclass

from research.watch_head_canal.dual.watch_head_canal_dual import launch
from research.watch_head_canal.duplex.watch_head_canal_duplex import Bits, Pairs, replay
from research.watch_head_canal.octet.watch_head_canal_octet import controls as usual
from research.watch_head_canal.octet.watch_head_canal_octet import phase_scan, raw, source


def missing(n: int, i: int) -> Bits:
    """Delete the terminator and, for i < n, one left U writer."""
    return raw(n, i if i != n else None)[:-14] + (0,)*14


def controls(w: Bits, selected: int) -> Pairs:
    """Choose one right operand by length-dependent wiring."""
    pairs = list(usual(w))
    if not 0 <= selected < len(pairs):
        raise ValueError("The selected index must lie in 0..n.")
    if selected+1 < len(pairs):
        pairs[1+selected] = pairs[1+selected][0], w[-4]
    return tuple(pairs)


def verify_source(n: int) -> None:
    """Check raw dynamics and the terminator's exact launch gap."""
    for i in range(n+1):
        w = missing(n, i)
        closed = raw(n, i if i < n else None)
        assert launch(0, closed) - launch(0, w) == 1 << (84*n+115)
        result = source(w, 500*(n+1))
        assert result.first_mark is None and result.period == 14
        for p in range(n+1):
            pairs = controls(w, p)
            assert all(a == b for a, b in pairs) == (i == p)
            assert controls(closed, p) == usual(closed)


@dataclass(frozen=True)
class Plan:
    phase: int
    steps: int
    selected: int
    exposed: tuple[int, ...]


def pivot_scan(half: Bits, shifts: tuple[int, ...], jump: int) -> Plan:
    """Replay the scan on a finite complementary column and fixed shifts."""
    if jump <= 0 or len(half) % jump:
        raise ValueError("The jump must be a positive divisor of the half-period.")
    start, hits = phase_scan(half, shifts)
    col = half + tuple(1-x for x in half)

    def bit(index):
        return col[index % len(col)]

    for k in range(len(half)//jump):
        r = start-k*jump
        assert bit(r)
        for i in hits:
            assert bit(r-8*shifts[i]) or bit(r-7*shifts[i])
        for p, d in enumerate(shifts + (0,)):
            if not bit(r-jump-8*d):
                return Plan(r % len(col), k, p, hits)
    raise AssertionError("The half-period complement forces termination.")


if __name__ == "__main__":
    verify_source(3)
    for p in range(4):
        pairs = controls(missing(3, p), p)
        print("selected", p, "pairs", pairs)
        print("actual low sender", replay(1, 0x15, pairs))
        print("one contact edit", replay(1, 0x15, pairs, head=True))
