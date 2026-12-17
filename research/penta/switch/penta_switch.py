"""A first-generation CTS intervention can select a different later schedule."""

import argparse
from functools import cache
from itertools import product

from research.flare.pin.flare_pin import place
from research.flare.tidepool.flare_tidepool import install, prefix
from research.general.orbits.orbits import first, sample
from research.penta.needle.penta_needle import commands

DATE = 7090
PORT = place(DATE)
DEADLINE = DATE + 2*PORT - 3
BASE = PORT + 11
CONTROL = (187, 227394)
REPORT = (1323, 228524)
RAYS = (9, 8, 6, 5, 3, 0)


def program(p):
    return ("01", "11", "0", "1", str(p), "000001")


@cache
def plate():
    return prefix(DATE)


def row(p, b):
    if p not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    return install(plate(), f"{512*(7863-644*b-2*p)+4:022b}"[::-1])


def read_history(x, flips, backend):
    """The moving observer uses actual samples only, starting after a 43-tick warmup."""
    visits = []

    def read(t, i):
        u = 43+2*t
        j = BASE+RAYS[i]+u
        _, (v,) = sample(x, [(u, j, 1)], backend, flips=flips)
        # Native sample returns the pre-intervention bit at an edit tick.
        value = int(v) ^ (flips.count((u, j)) % 2)
        visits.append((u, j, value))
        return value

    heads = []
    for k, t, extent, v, app in commands(program(1-x[227202]), 2, read):
        heads.append((k, t, extent, v, app))
        if k == 5:
            return visits, heads
    raise AssertionError("premature exhaustion")


def check_source(p, b, f, visits, heads):
    """Independent tag simulation checks the observer without steering it."""
    tape = f"{1-b}{b}"
    for k, t, e, v, a in heads:
        if k == 2:
            assert tape == f"{b}1"
            tape = f"{b^f}1"
        assert (k+len(tape), tape[0]) == (e, str(v))
        expect = program(p)[k] if v else ""
        assert a == expect
        tape = tape[1:]+expect
    q = b ^ f
    target = p | q
    assert tape == ("000001" if target else "")
    assert len(visits) == 10
    assert visits[4] == (*CONTROL, q)
    assert visits[-1] == (*REPORT, target)
    assert heads[2][1:3] == (72, 4)
    assert heads[3][1:3] == ((200, 5) if q else (104, 4))
    assert heads[4][1:3] == ((512, 6) if q else (272, 5))
    assert heads[5][1:3] == (640, 6)
    k = 3 if q else 4
    assert heads[k][4] == str(target)
    return target


def verify(p, b, f, backend="auto", full=False):
    x = row(p, b)
    assert x[227202] == 1-p
    assert x[227203] == x[227208] == x[227210] == 1-b
    changes = [CONTROL] if f else []
    visits, heads = read_history(x, changes, backend)
    target = check_source(p, b, f, visits, heads)
    result = []
    for g in range(2):
        flips = changes + ([REPORT] if g else [])
        name, (port,) = sample(x, [(DATE, PORT, 1)], backend, flips=flips)
        assert int(port) == (1 ^ target ^ g)
        if full:
            _, hit = first(x, "00", DEADLINE, name, site=2, flips=flips, vertical=True)
            assert hit == (DEADLINE if int(port) else None)
            result.append(hit)
    return visits, result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--full", action="store_true", help="scan all sixteen stationary columns")
    args = cli.parse_args()
    print("Generated control", CONTROL, "singleton", REPORT, "aperture", (DATE, PORT))
    traces = {}
    for p, b, f in product(range(2), repeat=3):
        visits, hits = verify(p, b, f, args.backend, args.full)
        traces[p, b, f] = visits
        print("mode", p, "input", b, "first flip", f, "visits", [v[0] for v in visits],
              "singleton", visits[-1][2], "first 00 without/with final flip", hits, flush=True)
    for p, b in product(range(2), repeat=2):
        assert traces[p, b, 1][:4] == traces[p, b, 0][:4]
        assert traces[p, b, 1][4:] == traces[p, 1-b, 0][4:]
    if not args.full:
        print("Use --full for every-tick stationary scans.")


if __name__ == "__main__":
    main()
