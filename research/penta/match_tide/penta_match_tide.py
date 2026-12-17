"""Two Match inputs, one literal western plate, both contacts causal.

The source-only pass checks the four remaining Lean observations.
The optional installed pass reconstructs the physical western receiver
and replays the complete western aperture on all four trajectories.
"""
from research import REPO_ROOT
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from research.flare.first.flare_first import bit
from research.flare.inverter.flare_inverter import TICK, replay, source
from research.flare.pin.flare_pin import KEY, place
from research.flare.three.flare_three import ambient
from research.flare.tidepool.flare_tidepool import WEST, WINDOWS, install
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


DATE = 500491
LOW = (26, 42, 42, 42, 43, 41, 46, 35, 52, 23, 49)
DIGITS = ("10", "01")


def payload(raw):
    return f"{source(raw):042b}"[::-1]


def pool(raw):
    left = "".join(str(bit(134-i)) for i in range(143))
    return Row(WEST+payload(raw), 0, left)


def observations(through, backend="auto", *, search=False):
    """Four independent orbits, flipping the actual moving singleton when indicated."""
    if through <= TICK:
        raise ValueError("the observation must follow command 3")
    if search:
        # A signal cannot arrive at 6 before this lower light-cone bound.
        dates = [t for t in range(2*TICK+2, through+1) if t % 11 in WINDOWS]
    else:
        dates = [through]
    if not dates:
        return ()
    windows = [(t, 6, 1) for t in dates]
    traces = []
    for raw in DIGITS:
        for veto in (None, (TICK, 8+TICK)):
            _, trace = sample(pool(raw), windows, backend, flip=veto)
            traces.append(trace)
    return tuple(t for t, pattern in zip(dates, zip(*traces)) if "".join(pattern) == "1001")


def column(start, t):
    """The opening invariant fixes both moving histories without the input."""
    ring = "".join(str(bit(135+start+40*k)) for k in range(143))
    n = max(-start, 0)
    early = (ring*((n+142)//143))[:n]
    return early+"".join(str((LOW[k % 11] >> (start+k)) & 1) for k in range(n, t))


def compile_helper(path):
    run(["c++", "-std=c++17", "-O3", "-march=native",
         str(REPO_ROOT.joinpath("native/tide_columns.cpp")), "-o", str(path)], check=True)


def prefix(t, helper):
    """Build one input-independent prefix, equivalent to flare_tidepool.prefix."""
    if t < 0 or t % 11 not in WINDOWS:
        raise ValueError("the aperture must open at phase 2, 4, 6 or 8")
    a = place(t)
    clock = "".join(str(bit(i)) for i in range(143))
    fields = [str((38+a-t) % 143), column(6-t, t), column(7-t, t), clock, KEY]
    result = run([str(helper)], input=" ".join(fields)+"\n",
                 capture_output=True, check=True, text=True)
    west = result.stdout.strip()
    start = a-t-len(west)
    ring = "".join(str(bit(135+6-t+k)) for k in range(143))
    n = max(t-6, 0)
    data = west+(ring*((n+142)//143))[:n]+WEST[max(6-t, 0):]
    left = "".join(str(bit(38+start-1-k)) for k in range(143))
    return Row(data, start, left)


def installed(t, backend="auto"):
    a = place(t)
    j = a+2+TICK
    with TemporaryDirectory() as tmp:
        helper = Path(tmp)/"columns"
        compile_helper(helper)
        y = prefix(t, helper)
    if y.start+len(y.data) != a+2:
        raise AssertionError("bad source alignment")
    print(f"western patch [{y.start}, {a+2}), contact {j}, opening {a}", flush=True)
    print("predicted first missed high on positive branches", t+2*a-3, flush=True)
    # Farther west the entire backward cone lies inside the pure clock.
    lo = y.start-t-1
    expected = ambient(t, lo, a-9-lo)
    samples = [(TICK, j, 1), (t, lo, a-9-lo), (t, a-9, 10)]
    for raw in DIGITS:
        x = install(y, payload(raw))
        print(raw, replay(x, raw, backend, contact_site=j), flush=True)
        for flip in (False, True):
            veto = (TICK, j) if flip else None
            name, (s, west, last) = sample(x, samples, backend, flip=veto)
            expected_last = KEY+str(int((raw == "10") ^ flip))
            if s != str(int(raw == "01")) or last != expected_last or west != expected:
                raise AssertionError(("unexpected aperture", raw, flip, s, last))
            print(raw, "flipped" if flip else "normal", name, last, flush=True)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--search", type=int, help="check every open date through this tick")
    cli.add_argument("--installed", action="store_true", help="also replay the full western aperture")
    args = cli.parse_args()
    target = DATE if args.search is None else args.search
    dates = observations(target, args.backend, search=args.search is not None)
    print("qualifying dates", len(dates), "first", dates[:8], flush=True)
    if args.search is None and dates != (DATE,):
        raise AssertionError("the four checks at the selected appointment failed")
    if args.installed:
        if not dates:
            raise ValueError("no qualifying date found")
        installed(dates[0], args.backend)


if __name__ == "__main__":
    main()
