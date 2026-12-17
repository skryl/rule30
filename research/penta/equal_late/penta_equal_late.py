"""Delay a natural echo trial by complete 16,384-tick source periods.

The initial western preimage can depend on the two input bits. At the
delayed setup tick all four rows share one western receiver.
"""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from research.flare.first.flare_first import bit
from research.flare.inverter.flare_inverter import past
from research.flare.pin.flare_pin import KEY, place
from research.flare.three.flare_three import ambient
from research.flare.tidepool.flare_tidepool import install
from research.general.orbits.orbits import sample
from research.penta.equal.penta_equal import INPUTS, payload, visits
from research.penta.equal_retry.penta_equal_retry import DATE, PERIOD, variants, wanted
from research.penta.match_tide.penta_match_tide import compile_helper, prefix
from research.general.rule30.rule30 import Row

START = place(DATE)+2
TURN = 8*PERIOD


def geometry(n):
    if n < 0:
        raise ValueError("negative delay")
    d = TURN*n
    spread = 32*d+(-71*d) % 143
    return d, spread, spread-d


def prepare(west, raw, n, helper):
    """One reverse evolution from the translated receiver, no halting test."""
    d, spread, offset = geometry(n)
    if west.start+len(west.data) != START:
        raise ValueError("wrong western boundary")
    data = payload(raw)
    if not d:
        return install(west, data)
    a, b = past(int(data[::-1], 2), d)
    # The helper's terminal clock phase is 92 at the first eastern site.
    # Reindex its clock so this site has the unshifted phase 38+START.
    clock = "".join(str(bit(38+START-92+i)) for i in range(143))
    fields = [str((92+offset) % 143), f"{a:0{d}b}"[::-1],
              f"{b:0{d}b}"[::-1], clock, west.data]
    done = run([str(helper)], input=" ".join(fields)+"\n",
               capture_output=True, check=True, text=True)
    plate = done.stdout.strip()
    start = START+offset-len(plate)
    left = "".join(str(bit(38+start-1-i)) for i in range(143))
    return Row(plate+data, start, left)


def check_setup(west, x, raw, n, backend):
    """Check all sites except the unchanged exterior at the delayed setup."""
    d, spread, offset = geometry(n)
    a = west.start+spread
    lo = min(a, x.start-d)-1
    expected = ambient(d, lo, a-lo)+west.data+payload(raw)
    name, (result,) = sample(x, [(d, lo, len(expected))], backend)
    if result != expected:
        raise AssertionError(("wrong setup", raw, n))
    entries = visits(x, raw, START+offset, backend)
    if entries[-1][0] != "generated":
        return name, None
    _, u, i, _ = entries[-1]
    windows = [(u+PERIOD*k, i+PERIOD*k, 1) for k in range(8*n+2)]
    _, bits = sample(x, windows, backend)
    if set(bits) != {"1"}:
        raise AssertionError(("missing echo", raw, n))
    return name, (u+d, i+d)


def replay(n=1, backend="auto", *, setup_only=False):
    d, spread, offset = geometry(n)
    a = place(DATE)+spread
    t = DATE+d
    print("delay", d, "payload", START+offset, "opening", t, a, "alarm", t+2*a-3,
          flush=True)
    with TemporaryDirectory() as tmp:
        helper = Path(tmp)/"columns"
        compile_helper(helper)
        west = prefix(DATE, helper)
        for raw in INPUTS:
            x = prepare(west, raw, n, helper)
            name, contact = check_setup(west, x, raw, n, backend)
            print(raw, name, "patch start", x.start, "late contact", contact,
                  "last 16 western cells", x.data[-54:-38], flush=True)
            if setup_only:
                continue
            lo = x.start-t-1
            expected = ambient(t, lo, a-9-lo)
            for w, b, edits in variants(x, contact, backend):
                name, (outer, word) = sample(x, [(t, lo, a-9-lo), (t, a-9, 10)], backend,
                                             flips=edits)
                if outer != expected or word != KEY+wanted(raw, w, b):
                    raise AssertionError(("unexpected aperture", raw, w, b, word))
                print(raw, int(w), int(b), len(edits), name, word, flush=True)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--turns", type=int, default=1)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--setup-only", action="store_true")
    args = cli.parse_args()
    replay(args.turns, args.backend, setup_only=args.setup_only)
