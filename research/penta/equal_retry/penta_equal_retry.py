"""A missed first release and a naturally surviving echo.

Edit the entire western wake at the echo tick, the rightmost bit,
both, or neither. In every replay the original generated head and
its evolution through the echo tick remain completely untouched.
"""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

from research.flare.pin.flare_pin import KEY, place
from research.flare.three.flare_three import ambient
from research.flare.tidepool.flare_tidepool import WINDOWS
from research.general.orbits.orbits import sample
from research.penta.equal.penta_equal import halts, runs
from research.penta.match_tide.penta_match_tide import compile_helper, prefix

DATE = 165904
PERIOD = 2048


def wake(x, contact, backend="auto", *, period=PERIOD):
    """Sites in the exact western difference set, excluding the rightmost bit."""
    u, i = contact
    t, a = u+period, i+period
    windows = [(u, i, 1), (t, i-period, 2*period+1)]
    _, (high, actual) = sample(x, windows, backend)
    _, (_, missing) = sample(x, windows, backend, flip=contact)
    if high != "1" or actual[-1] != "1" or missing[-1] != "0":
        raise AssertionError(("unexpected signal", contact, actual[-1], missing[-1]))
    edits = [(t, i-period+j) for j, (r, s) in enumerate(zip(actual[:-1], missing[:-1]))
             if r != s]
    if not edits or edits[-1][1] >= a:
        raise AssertionError("the wake must be nonempty and strictly west of the echo")
    return edits


def variants(x, contact, backend="auto", *, period=PERIOD):
    yield True, True, []
    if contact is None:
        return
    edits = wake(x, contact, backend, period=period)
    echo = [(contact[0]+period, contact[1]+period)]
    yield True, False, echo
    yield False, True, edits
    yield False, False, edits+echo


def cases(backend="auto", west=None):
    generated = list(runs(backend, west))
    for raw, x, entries, flip in generated:
        if flip is not None or raw == "00":
            yield raw, x, entries, flip


def wanted(raw, first, second):
    return str(int(halts(raw) ^ (not (first or second))))


def search(through, backend="auto", *, every=False):
    data = list(cases(backend))
    # An intervention on the echo alone cannot affect the station earlier.
    first = max(sum(h)+2*PERIOD-6 for _, _, _, h in data if h)
    dates = ([t for t in range(first, through+1) if t % 11 in WINDOWS]
             if every else [through])
    for raw, x, _, contact in data:
        for old, ray, edits in variants(x, contact, backend):
            if not dates:
                return []
            _, bits = sample(x, [(t, 6, 1) for t in dates], backend, flips=edits)
            bit = wanted(raw, old, ray)
            dates = [t for t, v in zip(dates, bits) if v == bit]
    return dates


def installed(t, backend="auto"):
    with TemporaryDirectory() as tmp:
        helper = Path(tmp)/"columns"
        compile_helper(helper)
        west = prefix(t, helper)
    a = place(t)
    lo = west.start-t-1
    expected = ambient(t, lo, a-9-lo)
    print("western patch", west.start, len(west.data), "station", a, flush=True)
    print("predicted first missed high on positive branches", t+2*a-3, flush=True)
    for raw, x, entries, contact in cases(backend, west):
        print(raw, entries, flush=True)
        for old, ray, edits in variants(x, contact, backend):
            name, (outer, word) = sample(x, [(t, lo, a-9-lo), (t, a-9, 10)], backend,
                                         flips=edits)
            target = KEY+wanted(raw, old, ray)
            if outer != expected or word != target:
                raise AssertionError(("bad aperture", raw, old, ray, word))
            print(raw, name, "wake", int(old), "ray", int(ray),
                  "changed", len(edits), word, flush=True)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--search", type=int, help="check all open dates through this tick")
    cli.add_argument("--installed", action="store_true", help="replay all 13 installed apertures")
    args = cli.parse_args()
    through = DATE if args.search is None else args.search
    dates = search(through, args.backend, every=args.search is not None)
    print("qualifying dates", len(dates), dates[:8], flush=True)
    if args.search is None and dates != [DATE]:
        raise AssertionError("incorrect source readings")
    if args.installed:
        if not dates:
            raise ValueError("no qualifying date found")
        installed(dates[0], args.backend)


if __name__ == "__main__":
    main()
