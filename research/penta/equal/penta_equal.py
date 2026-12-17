"""Replay an equality gate on all four canonical two-bit queue inputs.

The stationary receiver is shared. Its date was selected by a finite
search over the truth table and the three meaningful head flips.
"""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

from research.compass.tally.compass_tally import evolve
from research.flare.first.flare_first import bit
from research.flare.pin.flare_pin import KEY, place
from research.flare.three.flare_three import ambient
from research.flare.tidepool.flare_tidepool import WEST, WINDOWS, install
from research.general.orbits.orbits import sample
from research.penta.match_tide.penta_match_tide import compile_helper, prefix
from research.general.rule30.rule30 import Row

PROGRAM = ("1", "1", "001", "01", "00")
INPUTS = ("00", "01", "10", "11")
DIST = (7, 16, 27, 36)
DATE = 145708


def halts(tape, phase=0):
    """Direct check of the finite halting and cycling examples used here."""
    seen = set()
    while tape and (phase, tape) not in seen:
        seen.add((phase, tape))
        tape = tape[1:]+(PROGRAM[phase] if tape[0] == "1" else "")
        phase = (phase+1) % len(PROGRAM)
    return not tape


def key(s, i):
    period = 4*8**i
    return evolve(3 << DIST[i], 1+8*(s+period-37 % period)) & 1


def seed(raw):
    """Exactly the two steps of Veil.install. No outcome is consulted."""
    if raw not in INPUTS:
        raise ValueError("expected exactly two bits")
    s = 0
    for i, digit in enumerate(raw):
        if key(s, i) != int(digit):
            s += 2*8**i
    return s


def payload(raw):
    n = evolve(3 << DIST[-1], 1+8*seed(raw))
    return f"{n:038b}"[::-1]


def pool(raw):
    left = "".join(str(bit(134-i)) for i in range(143))
    return Row(WEST+payload(raw), 0, left)


def visits(x, raw, start, backend="auto"):
    """Inspect the two commands, live mask visits and any first generated head."""
    tape = raw
    records = []
    elapsed = 18
    extent = 2

    def read(kind, k, t):
        site = start+DIST[-1]-DIST[k]+t
        _, (observed,) = sample(x, [(t, site, 1)], backend)
        records.append((kind, t, site, observed))
        return observed

    for k in range(2):
        digit = read("head", k, 8*(elapsed+8**k))
        if digit != tape[0]:
            raise AssertionError(("head", k, tape, digit))
        elapsed += 8**k
        tape = tape[1:]
        if digit == "1":
            mask = read("mask", extent, 8*(4*8**extent-37))
            if int(mask) != key(seed(raw), extent):
                raise AssertionError("wrong appendant mask")
            elapsed += 8**extent*(6 if mask == "1" else 4)
            extent += 1
            tape += PROGRAM[k]
    if tape:
        generated = read("generated", 2, 8*(elapsed+64))
        if generated != tape[0] or halts("0"+tape[1:], 2) == halts(raw):
            raise AssertionError(("wrong generated intervention", raw, tape, generated))
    return records


def runs(backend="auto", west=None):
    for raw in INPUTS:
        x = pool(raw) if west is None else install(west, payload(raw))
        start = 8 if west is None else west.start+len(west.data)
        entries = visits(x, raw, start, backend)
        yield raw, x, entries, None
        if entries[-1][0] == "generated":
            yield raw, x, entries, entries[-1][1:3]


def search(through, backend="auto", *, all_dates=False):
    trials = list(runs(backend))
    earliest = max(sum(flip)-6 for _, _, _, flip in trials if flip)
    dates = ([t for t in range(earliest, through+1) if t % 11 in WINDOWS]
             if all_dates else [through])
    if not dates:
        return []
    windows = [(t, 6, 1) for t in dates]
    traces = []
    for raw, x, _, flip in trials:
        _, values = sample(x, windows, backend, flip=flip)
        wanted = str(int(halts(raw) ^ bool(flip)))
        traces.append([v == wanted for v in values])
    return [t for t, result in zip(dates, zip(*traces)) if all(result)]


def installed(t, backend="auto"):
    with TemporaryDirectory() as tmp:
        helper = Path(tmp)/"columns"
        compile_helper(helper)
        west = prefix(t, helper)
    a = place(t)
    lo = west.start-t-1
    expected = ambient(t, lo, a-9-lo)
    print("common western patch", west.start, len(west.data), "station", a, flush=True)
    print("predicted first missed high on positive branches", t+2*a-3, flush=True)
    for raw, x, entries, flip in runs(backend, west):
        if not flip:
            print(raw, "phase", seed(raw), entries, flush=True)
        name, (outer, word) = sample(x, [(t, lo, a-9-lo), (t, a-9, 10)], backend, flip=flip)
        wanted = KEY+str(int(halts(raw) ^ bool(flip)))
        if outer != expected or word != wanted:
            raise AssertionError(("bad physical aperture", raw, flip, word))
        print(raw, name, "flipped" if flip else "normal", word, flush=True)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--search", type=int, help="check all open slots through this tick")
    cli.add_argument("--installed", action="store_true", help="replay the seven installed apertures")
    args = cli.parse_args()
    through = DATE if args.search is None else args.search
    dates = search(through, args.backend, all_dates=args.search is not None)
    print("qualifying dates", len(dates), dates[:8], flush=True)
    if args.search is None and dates != [DATE]:
        raise AssertionError("the seven source readings failed")
    if args.installed:
        if not dates:
            raise ValueError("no qualifying date found")
        installed(dates[0], args.backend)


if __name__ == "__main__":
    main()
