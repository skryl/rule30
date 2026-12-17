"""Three switchable windows of a naturally repeating high ray.

Normal operation makes no edits. A loss trial inverts the original
rightmost ray during selected intervals. One cell toggle changes the
polarity until a later toggle restores it. A retained interval agrees
with the natural ray even when an earlier interval was lost.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from research.flare.pin.flare_pin import KEY, place
from research.flare.three.flare_three import ambient
from research.general.orbits.orbits import sample
from research.penta.equal.penta_equal import halts
from research.penta.equal_retry.penta_equal_retry import DATE, cases
from research.penta.match_tide.penta_match_tide import compile_helper, prefix

LAGS = (0, 548, 3257)


def points(contact):
    u, a = contact
    return [(u+j, a+j) for j in LAGS]


def flips(contact, windows):
    """Changes from the preceding polarity, starting with the natural ray."""
    if len(windows) != len(LAGS):
        raise ValueError("expected three window choices")
    return [p for p, before, after in zip(points(contact), (True, *windows), windows)
            if before != after]


def check_ray(x, contact, windows, backend="auto"):
    dates = [(t, i, 1) for t, i in points(contact)]
    _, natural = sample(x, dates, backend)
    if natural != ["1"]*3:
        raise AssertionError(("expected three natural highs", contact))
    edits = flips(contact, windows)
    # The runner samples before applying the toggle at this tick.
    _, before = sample(x, dates, backend, flips=edits)
    actual = [bool(int(bit)) ^ (p in edits) for bit, p in zip(before, points(contact))]
    if actual != list(windows):
        raise AssertionError(("wrong polarity", contact, windows, before))


def spatial(x, contact, windows, backend="auto"):
    """Equivalent single-time intervention at the last window boundary."""
    edits = flips(contact, windows)
    if not edits:
        return []
    t, a = points(contact)[-1]
    lo = a-2*LAGS[-1]
    aperture = [(t, lo, a-lo+1)]
    _, (actual,) = sample(x, aperture, backend)
    _, (changed,) = sample(x, aperture, backend, flips=edits)
    # These samples precede the final toggle. Choose the rightmost bit directly.
    changed = changed[:-1]+str(int(windows[-1]))
    return [(t, lo+j) for j, (p, q) in enumerate(zip(actual, changed)) if p != q]


def replay(backend="auto", *, installed=False, single=False):
    west = None
    if installed:
        with TemporaryDirectory() as tmp:
            helper = Path(tmp)/"columns"
            compile_helper(helper)
            west = prefix(DATE, helper)
    a = place(DATE) if installed else 6
    lo = west.start-DATE-1 if installed else a
    expected = ambient(DATE, lo, a-9-lo)+KEY if installed else ""
    for raw, x, _, contact in cases(backend, west):
        options = product((False, True), repeat=3) if contact else [(True, True, True)]
        for state in options:
            edits = []
            if contact:
                check_ray(x, contact, state, backend)
                edits = spatial(x, contact, state, backend) if single else flips(contact, state)
            value = halts(raw) ^ (not any(state))
            name, (word,) = sample(x, [(DATE, lo, a-lo+1)], backend, flips=edits)
            if word != expected+str(int(value)):
                raise AssertionError(("wrong aperture", raw, state, word[-10:]))
            yield name, raw, "".join(str(int(b)) for b in state), edits, word[-10:]


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--installed", action="store_true", help="check the whole western aperture")
    cli.add_argument("--single", action="store_true", help="one spatial edit at the last high")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for name, raw, state, edits, word in replay(args.backend, installed=args.installed, single=args.single):
        print(name, raw, state, len(edits) if args.single else edits, word, flush=True)
