"""Programmable NAND and XOR via a shared moving singleton and stationary alarm."""

import argparse
from functools import cache
from itertools import product

from research.flare.pin.flare_pin import place
from research.flare.tidepool.flare_tidepool import install, prefix
from research.general.orbits.orbits import first, sample
from research.penta.needle.penta_needle import commands

DATE = 6872
PORT = place(DATE)
START = PORT+2
CONTACT = (1312, 221428)
DEADLINE = DATE+2*PORT-3
RAYS = (9, 8, 6, 5, 3, 0)


@cache
def plate():
    """The western receiver knows only its opening time."""
    return prefix(DATE)


def word(p, a, b):
    if any(v not in (0, 1) for v in (p, a, b)):
        raise ValueError("supply three bits")
    return 512*(4192+12*p+512*a+256*b)+35


def row(p, a, b):
    return install(plate(), f"{word(p, a, b):022b}"[::-1])


def program(p):
    return "0", "0", "1", ("00" if p else "01"), "0", "000001"


def replay(x, backend="auto"):
    """All program and data bits are taken from the physical orbit."""
    p = x[220118]
    visits = []

    def read(t, i):
        u = 32+2*t
        j = START+9+u+RAYS[i]
        _, (v,) = sample(x, [(u, j, 1)], backend)
        visits.append((u, j, int(v)))
        return int(v)

    tape = f"{x[220125]}{x[220124]}1"
    for k, t, e, d, v in commands(program(p), 3, read):
        assert (k+len(tape), tape[0]) == (e, str(d))
        tape = tape[1:]+v
        if k == 5:
            assert (t, e, visits[-1][:2]) == (640, 6, CONTACT)
            assert len(visits) == 9 and tape in ("", "000001")
            return visits
    raise AssertionError("premature halt")


def verify(p, a, b, backend="auto", full=False):
    x = row(p, a, b)
    assert (x[220118], x[220119], x[220125], x[220124]) == (p, p, a, b)
    visits = replay(x, backend)
    alarm = (not (a and b)) if p else a != b
    assert visits[-1][2] != alarm
    hits = []
    for flip in (None, CONTACT):
        name, (out,) = sample(x, [(DATE, PORT, 1)], backend, flip=flip)
        assert int(out) == (alarm ^ (flip is not None))
        if full:
            _, hit = first(x, "00", DEADLINE, name, site=2, vertical=True, flip=flip)
            assert hit == (DEADLINE if int(out) else None)
            hits.append(hit)
    return visits, hits


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--full", action="store_true",
                     help="scan column 2 on all sixteen trajectories")
    args = cli.parse_args()
    print("Shared generated contact", CONTACT, "stationary opening", (DATE, PORT))
    for p, a, b in product(range(2), repeat=3):
        visits, hits = verify(p, a, b, args.backend, args.full)
        print("NAND" if p else "XOR", a, b, "moving bit", visits[-1][2],
              "visits", [v[0] for v in visits], "first 00 ends", hits, flush=True)
    if not args.full:
        print("Use --full for the original and edited stationary scans.")


if __name__ == "__main__":
    main()
