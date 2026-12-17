"""Simultaneous silence certificates for a moving-row monitor.

None is the absorbing final alarm. A start (a, q) makes its first
observation of the master trajectory at age a, in control state q.
To decide a query, the finite table of silent starts must already
be known. The companion Lean proof gives existence, not an algorithm
for obtaining that table from arbitrary observation functions.
"""
from collections.abc import Callable, Iterable

Start = tuple[int, int]
Transition = Callable[[int, int], int | None]


def search(step: Transition, query: Start, silent: Iterable[Start]):
    """Yield (master age, verdict or None) until the first certificate.

    step(age, q) evaluates a fixed function of q and the moving row at
    age. All paths see the same row, irrespective of when they began.
    A complete table of silent representatives guarantees termination.
    """
    age0, q = query
    pending = sorted(silent, reverse=True)
    refs = set()
    t = min(age0, pending[-1][0]) if pending else age0
    while True:
        while pending and pending[-1][0] == t:
            refs.add(pending.pop()[1])
        if None in refs:
            raise ValueError("a reference path emitted an alarm")
        if t >= age0:
            if q is None or q in refs:
                yield t, q is None
                return
            yield t, None
            q = step(t, q)
        refs = {step(t, s) for s in refs}
        t += 1


def periodic_table(n: int, period: int, step: Transition) -> list[Start]:
    """Compute representatives when observations have a *known* period.

    For this special case the phase/state product is finite. Skip every
    path that fires or joins a chosen path within one product traversal.
    The unbounded theorem does not require a period.
    """
    if n < 1 or period < 1:
        raise ValueError("positive number of states and period required")
    table = []
    for a in range(period):
        for q in range(n):
            trials = search(step, (a, q), table)
            for _ in range(period*n+1):
                _, verdict = next(trials)
                if verdict is not None:
                    break
            else:
                table.append((a, q))
    return table
