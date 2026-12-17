"""Square source, finite automaton checks and reduced detector replay.

The real large-clock phase selection and the full physical coupling
are proved in Lean. The short sender exercises the same comparison
cell and stationary oscillator in a manageable ordinary Rule 30 run.
"""
from collections import deque
from dataclasses import dataclass

from research.watch_head_canal.duplex.watch_head_canal_duplex import Bits, Pairs, replay
from research.watch_head_canal.octet.watch_head_canal_octet import APPEND, D, END, E, UP, DOWN, U, one


Z = (one(14, -1), one(14, 6))


def raw(n: int, fault: int | None = None, z: int = 0, opened: bool = False) -> Bits:
    """Assemble one actual length-14(23d^3+2) source tape, d=n+1."""
    if n < 0 or (fault is not None and not 0 <= fault < n) or z not in (0, 1):
        raise ValueError("Use n >= 0, no fault or a fault in 0..n-1, and z binary.")
    if opened and z:
        raise ValueError("Opened tapes use zero dormant substitutions.")
    d = n+1
    w = Z[1]*d + U*d + Z[0]*d
    v = Z[1]*d + Z[z]*d + Z[0]*d
    wall = (Z[1]*d + Z[0]*(2*d))*d
    full = w*(2*d) + wall
    grid = full*d
    reserve = w*(4*d*d)
    if fault is not None:
        short = w*d + v*d + wall
        grid = full*fault + short + full*(n-fault)
        reserve = v*(4*d*d-d) + w*d
    return grid + reserve + D + U*(2*d**3) + (Z[0] if opened else E)


def controls(n: int, w: Bits, selected: int) -> Pairs:
    """Hold and distinct literal pairs, with the selected wire rerouted."""
    d = n+1
    if len(w) != 14*(23*d**3+2) or not 0 <= selected <= n:
        raise ValueError("Check the length and selected position.")
    def left(j):
        return w[14*(9*j*d*d + 3*d*d + d)+7]
    def right(j):
        return w[-4] if j == selected else w[14*(21*d**3+1+j)+7]
    return ((1, 1),) + tuple((left(i), right(i)) for i in range(n))


def entry(w: Bits) -> int:
    """Pack the actual octal Queue digits in linear time."""
    return 1 + int("".join("6" if b else "4" for b in reversed(w)), 8)


@dataclass(frozen=True)
class Run:
    mark: int | None
    period: int | None
    halvings: int
    writes: int


def source(w: Bits, positive: bool = False) -> Run:
    """Ordinary one-command-at-a-time source replay.

    Also check each predicted generated ratio tape on a positive.
    The extra check is independent of the transition calculation.
    """
    q = deque(w)
    digits = (len(w)//14-2)//23
    m = 2*digits
    due = len(w)
    original = m
    count = writes = 0
    seen = {}
    for k in range(16*len(w)):
        if not q:
            raise AssertionError("Unexpected exhaustion.")
        if positive and k == due:
            assert tuple(q) == UP*(3*m) + DOWN + UP*m + END
            if m % 2 == 0:
                count += 1
                due += len(q)
                m //= 2
        phase = k % 14
        if len(q) < 100:
            key = (phase, tuple(q))
            if key in seen:
                return Run(None, k-seen[key], count, writes)
            seen[key] = k
        bit = q.popleft()
        if not bit:
            continue
        if phase == 3:
            if positive:
                assert m % 2 == 1 and original == m << count
                assert k == due + 7*(4*m+2) + 14*m + 3
            return Run(k, None, count, writes)
        if phase in APPEND:
            q.extend(APPEND[phase])
            writes += 1
    raise AssertionError("Expected a mark or a small exact repeated state.")


def verify(n: int) -> Run:
    """Check the literal family and both rank shifts at each fault."""
    x = raw(n)
    d = n+1
    assert len(x) == 14*(23*d**3+2)
    positive = source(x, positive=True)
    assert positive.mark is not None and positive.halvings == 1+3*((d & -d).bit_length()-1)
    normal = entry(x)
    for i in range(n):
        a, b = raw(n, i), raw(n, i, 1)
        delta = entry(b)-entry(a)
        assert normal-entry(a) == 8*delta and normal-entry(b) == 7*delta
        first = 14*(9*i*d*d + 3*d*d + d)
        assert delta & -delta == 1 << (3*first+19)
        for w in (a, b):
            run = source(w)
            assert run.mark is None and run.period is not None
            for p in range(n+1):
                assert [j for j, (u, v) in enumerate(controls(n, w, p)) if u != v] == [i+1]
    for i in range(n+1):
        j = i if i < n else None
        y = raw(n, j, opened=True)
        assert entry(raw(n, j))-entry(y) == 1 << (3*(len(x)-14)+31)
        run = source(y)
        assert run.mark is None and run.period is not None
        for p in range(n+1):
            assert all(a == b for a, b in controls(n, y, p)) == (p == i)
    return positive


if __name__ == "__main__":
    n = 3
    print("Actual positive source", verify(n))
    for i in (None, 0, 1, 2):
        print("Short high sender, fault", i, replay(1, 0x14, controls(n, raw(n, i), 1)))
    print("Short low sender", replay(1, 0x15, controls(n, raw(n, 1, opened=True), 1)))
