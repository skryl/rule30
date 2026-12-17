"""Three readings at physical site zero, in a single ordinary Rule 30 run."""

from argparse import ArgumentParser
from research.general.orbits import orbits
from research.quick_library.steer_word.quick_library_steer_word import advance, seed, trigger


DATA = 0x47899649282e86f000000001C5B8


def first(trace):
    """Return the tick of completion, including any match starting at zero."""
    return next((t for t in range(11, len(trace))
                 if trace[t-11:t-9] == "10" and trace[t] == "0"), None)


def replay(w=DATA, ticks=850, backend="auto"):
    """The horizon bounds only the replay. Absence here does not prove silence."""
    if ticks < 0 or w < 0:
        raise ValueError("nonnegative word and tick count required")
    windows = [(t, 0, 1) for t in range(ticks+1)]
    checks = []
    point = seed(w)
    decision = None
    for n in range(ticks//11):
        t = 11*(n+1)
        slot = (t, 46+n, 1)
        checks.append((slot, str(int(trigger(w)))))
        if trigger(w):
            decision = t
            break
        w = advance(w)
        if w % 4 == 2:
            break
    order = sorted(windows + [p for p, _ in checks])
    runner, values = orbits.sample(point, order, backend)
    cells = dict(zip(order, values))
    for p, target in checks:
        assert cells[p] == target, (p, cells[p], target)
    # The alarm itself has only this one column as input.
    report = first("".join(cells[p] for p in windows))
    assert report is None or decision is not None and report >= decision
    return runner, decision, report


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", type=lambda s: int(s, 0), nargs="?", default=DATA)
    parser.add_argument("--ticks", type=int, default=850)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    runner, turn, signal = replay(args.word, args.ticks, args.backend)
    print(f"{runner}, trigger tick {turn}, first completed signal {signal}")
