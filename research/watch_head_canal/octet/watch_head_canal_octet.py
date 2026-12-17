"""Octet source, rank identities and small physical comparison replays.

The full clock has period 2**28. Lean handles this large-scale coupling.
The small receiver here uses an identical short launcher for every tape.
"""
from dataclasses import dataclass

from research.watch_head_canal.dual.watch_head_canal_dual import launch
from research.watch_head_canal.duplex.watch_head_canal_duplex import Bits, Pairs, replay


def one(width: int, index: int) -> Bits:
    return tuple(int(j == index) for j in range(width))


U, D, E = (one(14, i) for i in (7, 1, 10))
UP, DOWN, END = (one(7, i) for i in (0, 1, 3))
APPEND = {1: DOWN, 7: UP, 8: DOWN, 10: END}


def raw(n: int, missing: int | None = None, spare: int = 0) -> Bits:
    """A literal SparseTag tape with an optional missing writer."""
    if n < 0 or spare not in (0, 1):
        raise ValueError("Use n >= 0 and a binary spare.")
    if missing is None:
        left = U * (n+1)
    else:
        if not 0 <= missing < n:
            raise ValueError("The missing index must be in [0,n).")
        hole = one(14, 6) if spare else (0,) * 14
        left = U*missing + hole + U*(n-missing)
    return left + D + U*n + E


def controls(w: Bits) -> Pairs:
    """Literal operands for the trial of each slot, with an initial hold."""
    n, remainder = divmod(len(w)-42, 28)
    if n < 0 or remainder:
        raise ValueError("Inconsistent length.")
    return ((1, 1),) + tuple(
        (w[14*i+7], w[14*(n+2+i)+7]) for i in range(n)
    )


@dataclass(frozen=True)
class Source:
    first_mark: int | None
    first_repeat: int | None
    period: int | None
    tape: Bits


def source(w: Bits, limit: int) -> Source:
    """Direct cyclic tag execution until a mark or an exact repeated state."""
    seen = {}
    for k in range(limit+1):
        if not w:
            raise AssertionError("Unexpected exhaustion.")
        phase = k % 14
        state = (phase, w)
        if state in seen:
            t = seen[state]
            return Source(None, t, k-t, w)
        seen[state] = k
        if phase == 3 and w[0]:
            return Source(k, None, None, w)
        w = w[1:] + (APPEND.get(phase, ()) if w[0] else ())
    raise AssertionError("Increase the finite source bound.")


def verify_source(n: int) -> None:
    """Check the formulas by running ordinary source commands."""
    full = raw(n)
    k = len(full) + 14*(n+1) + 3
    mark = source(full, k)
    assert mark.first_mark == k
    half = (n+1)//2
    assert mark.tape == (1, 0, 0, 0) + UP*half + DOWN + UP*half
    for i in range(n):
        d = 1 << (42*i+19)
        for spare in (0, 1):
            w = raw(n, i, spare)
            assert len(w) == len(full) == 28*n + 42
            assert launch(0, full) - launch(0, w) == (8-spare)*d
            miss = source(w, 8*k)
            assert miss.first_mark is None and miss.period is not None
            assert [j for j, (a, b) in enumerate(controls(w)) if a != b] == [i+1]


def phase_scan(half: Bits, shifts: tuple[int, ...]) -> tuple[int, tuple[int, ...]]:
    """Small instance of the universal averaging lemma for any anti-column.

    Unlike the actual Fast clock, these inputs can be short enough for
    exhaustive computation. No information about an offered tape is used.
    """
    if not half or any(b not in (0, 1) for b in half):
        raise ValueError("Supply one nonempty binary half-period.")
    column = half + tuple(1-b for b in half)
    N = len(column)

    def succeeds(r: int, d: int) -> bool:
        return column[r % N] in (column[(r-7*d) % N], column[(r-8*d) % N])

    for d in shifts:
        for r in range(N):
            assert any(succeeds(r+j*d, d) for j in range(8))
    r = max(range(N+1), key=lambda x: sum(succeeds(x, d) for d in shifts))
    r += (1-column[r % N])*len(half)
    hits = tuple(i for i, d in enumerate(shifts) if succeeds(r, d))
    assert column[r % N] and 8*len(hits) >= len(shifts)
    return r, hits


if __name__ == "__main__":
    verify_source(3)
    for i in (None, 0, 1, 2):
        w = raw(3, i)
        run = source(w, 2048)
        print("missing", i, "first mark", run.first_mark, "source period", run.period)
        print(replay(1, 0x14, controls(w)))
