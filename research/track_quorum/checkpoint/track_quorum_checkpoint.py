"""Finite checks for the many-to-many checkpoint obstruction.

The physical example is the one-rule Queue "1" on words of length at
most three. It is small enough to replay the actual stationary bits.
The budget check separately exhausts finite allocations of counter
values. Neither finite experiment assumes a decision oracle for CM2.
"""

from itertools import product

from research.general.rule30.rule30 import Program
from research.track_quorum.dense.track_quorum_dense import Columns


def physical(n=3):
    """Histories just before the empty input becomes identifiable.

    Each high in Queue "1" is replaced by one high, so exactly the
    all-zero inputs terminate. Keep every past bit in the toy state.
    A prefix reports once no diverging input has the same history.
    """
    if n not in (2, 3, 4):
        raise ValueError("use a length bound between 2 and 4")
    cols = Columns(Program(("1",)), n)
    date = cols.taps[2]
    history = {w: cols.history(w, date) for w in cols.rows}
    same = {w: h[-1] for w, h in history.items() if h[:-1] == history[""][:-1]}
    halted = {w for w in same if "1" not in w}
    divergent = set(same) - halted
    assert history[""][-1] != history["01"][-1]
    assert not any(same[w] == same[""] for w in divergent)
    return date, halted, divergent


def allocation(active, waiting, width, threshold):
    """Count distinct X values in each class before any report.

    The dictionaries map distinct X values to checkpoint states, with
    one dictionary per outcome. The two domains may overlap. A class
    is usable when enough fixed divergent witnesses agree there.
    """
    if width < 1 or threshold < 1:
        raise ValueError("positive state and witness bounds required")
    if any(v not in range(width) for group in (active, waiting) for v in group.values()):
        raise ValueError("state outside the pool")
    useful = {q for q in range(width) if list(active.values()).count(q) >= threshold}
    crowded = {q for q in useful if list(waiting.values()).count(q) >= threshold}
    accepted = {x for x, q in waiting.items() if q in useful}
    return crowded, accepted


def budget(width=2, threshold=2):
    """Exhaust the state assignments of a small padded batch.

    There are width * threshold + 1 halting copies with distinct X.
    A negative verdict needs all copies to be in usable states.
    """
    if width not in (1, 2) or threshold not in (1, 2, 3):
        raise ValueError("use one or two states and one to three witnesses")
    copies = width*threshold + 1
    trials = scarce = mixed = 0
    for states in product(range(width), repeat=2*copies):
        active = dict(enumerate(states[:copies]))
        waiting = dict(enumerate(states[copies:]))
        crowded, accepted = allocation(active, waiting, width, threshold)
        if not crowded:
            scarce += 1
            assert len(accepted) <= width*(threshold-1)
            assert len(accepted) < copies
        if len(accepted) == copies:
            mixed += 1
            assert crowded
        trials += 1
    return trials, scarce, mixed


def main():
    date, halted, divergent = physical()
    print(f"Before tick {date}, {len(halted)} halting and {len(divergent)} "
          "divergent Queue words share the empty input's history")
    print(f"At tick {date}, the raw reading separates the empty word from every diverger")
    trials, scarce, mixed = budget()
    print(f"{trials} state assignments, {scarce} without a crowded state, "
          f"{mixed} with the whole batch passing the comparison")
    print("No full batch passed without a crowded state")


if __name__ == "__main__":
    main()
