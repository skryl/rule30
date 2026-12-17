"""A single free cell feeds a shared second-generation halt receiver."""

from research import REPO_ROOT
import argparse
from functools import cache
from pathlib import Path
import re

from research.flare.first.flare_first import step
from research.flare.inverter.flare_inverter import build, location
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.watch_head.contact.watch_head_contact import Source

ROOT = REPO_ROOT
PROGRAM = ("10", "01", "0", "1", "00001")
TRAIN = Source("111111", 8)
RANKS = TRAIN.distances(5)
CONTACT = (2338, 203896)
DEPTH = 3901
TICK = CONTACT[0]+DEPTH
END = location(TICK)
SHIFT = END+1571
SWITCH = SHIFT-1
THROUGH = TICK+2*END-4


@cache
def strip():
    path = ROOT/"Rule30/PentaNeedleFilm.lean"
    data = path.read_text().split("def strip : Nat :=")[1].split("].foldl")[0]
    chunks = re.findall(r"0x([0-9a-f]{64})", data)
    assert len(chunks) == 31
    z = int("".join(chunks), 16)
    assert z < 1 << (2*DEPTH)
    return z


def packed(b):
    return ((15133 | (b << 7)) << (2*DEPTH)) | strip()


def check():
    """Check the two-ray history, physical gates, outcomes and interventions."""
    lanes = [packed(0), packed(1)]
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
def reference():
    return build(packed(0), TICK)


def row(b):
    if b not in (0, 1):
        raise ValueError("expected a single bit")
    x = reference()
    j = SWITCH-x.start
    return Row(x.data[:j]+str(int(b))+x.data[j+1:], x.start, x.left)


def commands(program, extent, read):
    """Compact external reader. No tape argument or separate tape memory."""
    k = t = 0
    while k < extent:
        bit = read(t, k)
        v = program[k % len(program)] if bit else ""
        yield k, t, extent, bit, v
        end = extent+len(v)
        due = (2*k+1) << end
        mask = [read(due, i) for i in range(extent, end)]
        keep = t-(2*k << extent)
        keep -= keep % (2 << k)
        new = sum((int(a) ^ m) << (extent+i) for i, (a, m) in enumerate(zip(v, mask)))
        k += 1
        extent = end
        t = (2*k << extent)+keep+new


def replay(b, x, backend="auto"):
    visits = []

    def read(t, i):
        u = 162+8*t
        j = SHIFT+u-RANKS[i]
        _, (v,) = sample(x, [(u, j, 1)], backend)
        visits.append((u, j, int(v)))
        return int(v)

    tape = "01" if b else "10"
    for k, t, e, bit, v in commands(PROGRAM, 2, read):
        assert (k+len(tape), tape[0]) == (e, str(bit))
        tape = tape[1:]+v
        if k == 1:
            assert tape == ("01" if b else "10")
        if k == 3:
            assert tape == str(b)
        if k == 4:
            assert (t, bit, visits[-1][:2]) == (272, b, CONTACT)
            assert tape == ("00001" if b else "")
            break
    assert len(visits) == 8
    return visits


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--full", action="store_true",
                     help="scan all four stationary alarm trajectories")
    args = cli.parse_args()
    check()
    assert RANKS == (1, 2, 4, 7, 8)
    print("one free cell", SWITCH, "second generation", CONTACT)
    for b in (0, 1):
        x = row(b)
        assert x == build(packed(b), TICK)
        print(b, replay(b, x, args.backend))
        for flip in (None, CONTACT):
            name, (last,) = sample(x, [(TICK, END, 1)], args.backend, flip=flip)
            assert int(last) == (b ^ (flip is not None))
            if args.full:
                _, tick = first(x, "00", THROUGH, name, site=2, vertical=True, flip=flip)
                assert tick == (THROUGH if last == "0" else None)
                print(name, "flip", flip, "first 00 through", THROUGH, tick)
    if not args.full:
        print("Use --full for all four stationary scans.")


if __name__ == "__main__":
    main()
