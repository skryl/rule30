"""One common 11-clock for two Veil singleton reads with two-sided causality."""

from research import REPO_ROOT
import argparse
from functools import cache
from pathlib import Path
import re

from research.compass.tally.compass_tally import evolve
from research.flare.first.flare_first import step
from research.flare.inverter.flare_inverter import build, location
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row

ROOT = REPO_ROOT
PROGRAM = ("0", "1", "001")
PHASE = {"10": 176, "01": 201}
DISTANCE = (7, 16, 27)
CONTACT = (2776, 233840)
DEPTH = 4387
TICK = CONTACT[0]+DEPTH
END = location(TICK)
SHIFT = END+1638
START = SHIFT-27
THROUGH = TICK+2*END-4


@cache
def strip():
    """The western aperture uses the very same literal as the Lean proof."""
    path = ROOT/"Rule30/PentaBridgeFilm.lean"
    data = path.read_text().split("def strip : Nat :=")[1].split("].foldl")[0]
    chunks = re.findall(r"0x([0-9a-f]{64})", data)
    assert len(chunks) == 35
    z = int("".join(chunks), 16)
    assert z < 1 << (2*DEPTH)
    return z


def source(raw):
    """Source cells in low-site-first order, generated directly from 11."""
    return evolve(3 << 27, 1+8*PHASE[raw])


def packed(raw):
    return (source(raw) << (2*DEPTH)) | strip()


def check():
    """Check both strict histories, open gates, terminal values and flips."""
    lanes = [packed(raw) for raw in PHASE]
    for t in range(TICK):
        if (lanes[0] ^ lanes[1]) & 3:
            raise AssertionError(("different port histories", t))
        if t == CONTACT[0]:
            assert [x >> (2*DEPTH) & 1 for x in lanes] == [0, 1]
            lanes.extend(x ^ (1 << (2*DEPTH)) for x in lanes[:2])
        if t >= CONTACT[0]:
            center = 2*(TICK-t)-1
            assert all(not (x >> center & 1) for x in lanes)
        lanes = [step(x) for x in lanes]
    assert [x & 1 for x in lanes] == [0, 1, 1, 0]


@cache
def plate():
    """Computed once. Receiver assembly never inspects the varying input."""
    x = build(packed("10"), TICK)
    return Row(x.data[:START-x.start], x.start, x.left)


def receiver(z):
    if not 0 <= z < 1 << 29:
        raise ValueError("supply a 29-bit source")
    west = plate()
    return Row(west.data+f"{z:029b}"[::-1], west.start, west.left)


def row(raw):
    return receiver(source(raw))


def replay(raw, x, backend="auto"):
    """Determine the actual requests adaptively using the orbit."""
    tape = raw
    width, opening = 2, 18
    visits = []

    def read(k, u):
        t = 8*u
        j = SHIFT+t-DISTANCE[k]
        _, (v,) = sample(x, [(t, j, 1)], backend)
        visits.append((t, j, v))
        return v

    for k in range(3):
        head = read(k, opening+8**k)
        if head != tape[0]:
            raise AssertionError(("wrong head", tape, k, head))
        if k == 2:
            assert len(tape) == 1 and visits[-1][:2] == CONTACT
        append = PROGRAM[k] if head == "1" else ""
        tape = tape[1:]+append
        if k < 2:
            opening += 8**k
            if append:
                mask = read(width, 4*8**width-37)
                opening += (6 if append == mask else 4)*8**width
                width += 1
    assert tape == ("" if raw == "10" else "001")
    return visits


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--full", action="store_true",
                     help="scan the stationary alarm every tick in all four runs")
    args = cli.parse_args()
    check()
    print(f"{DEPTH} common open gates, {TICK} ticks of equal strict histories")
    for raw in PHASE:
        x = row(raw)
        assert x == build(packed(raw), TICK)
        print(raw, source(raw), replay(raw, x, args.backend))
        for flip in (None, CONTACT):
            name, (last,) = sample(x, [(TICK, END, 1)], args.backend, flip=flip)
            assert int(last) == ((raw == "01") ^ (flip is not None))
            if args.full:
                _, hit = first(x, "00", THROUGH, name, site=2, vertical=True, flip=flip)
                assert hit == (THROUGH if last == "0" else None)
                print(name, "flip", flip, "first 00 through", THROUGH, hit)
    if not args.full:
        print("Use --full for all four stationary scans.")


if __name__ == "__main__":
    main()
