"""Build Lane's complete minimum-period patch and check the absolute detector."""
from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from subprocess import run

from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE, WALL
from research.watch_head_canal.lane.watch_head_canal_lane import commands, cone, digits, layout, trace

INVERSE = REPO_ROOT.joinpath("preload_fast")


def target(width):
    if width < 12:
        raise ValueError("include the terminal twelve bits")
    return (WALL[::-1]*((width-12+532)//533))[12-width:] + digits(0x800, 12)


@lru_cache(maxsize=2)
def west(width, backend="auto"):
    """Invert exactly the shared western section of the time-T row."""
    ticks = layout()[1]
    drive = "".join(str(z & 3) for z in trace())
    process = run([INVERSE, backend], input=f"{ticks} {drive} {target(width)}\n",
                  text=True, capture_output=True, check=True)
    engine, data = process.stdout.splitlines()
    if len(data) != width or data[-12:] != cone(1).data[:12]:
        raise AssertionError("bad Lane preimage")
    return engine, data


def install(bit, n=0, backend="auto"):
    """The width is independent of the number n of extra western stations."""
    if bit not in (0, 1):
        raise ValueError("expected the final bit 0 or 1")
    _, t, _, q, p, _ = layout(0, n)
    start = 41*n+1
    inv, data = west(q-start, backend)
    sky = cone(bit)
    row = Row(data+sky.data[12:], start, WALL, sky.right)
    if len(row.data) != 42*t+546 or p != start+len(row.data)-1 or row[p] != bit:
        raise AssertionError("wrong patch dimensions")
    return inv, row

def preview(bit, width=1200, backend="auto"):
    """Reduce to the launch neighborhood, relative to q, with no long relay."""
    if bit not in (0, 1):
        raise ValueError("expected the final bit 0 or 1")
    _, data = west(width, backend)
    sky = cone(bit)
    return Row(data+sky.data[12:], -width, "0", sky.right)


def coordinates(row):
    t = layout()[1]
    p = row.start+len(row.data)-1
    return p-t-13, p-2*t, p


def change(row, edit):
    """A single intervention at a physical coordinate, after the named tick."""
    t = layout()[1]
    b, q, p = coordinates(row)
    if edit is not None and not row[p]:
        raise ValueError("diagnostic flips require the positive installation")
    choices = {None: None, "head": (0, q+17), "birth": (6930, q+6930+7),
               "parent": (7362, q+7362+7),
               "late": (t-4, b+16), "child": (t, b+13)}
    if edit not in choices:
        raise ValueError("unknown change")
    return choices[edit]


def probe(row, edit=None, backend="auto"):
    """Sample the 10-trial coordinates in one ordinary forward light cone.

    The return value includes the terminal gate *after* any flip at that tick.
    The four direct contact samples precede flips at those individual ticks.
    """
    _, t, _, q0, _, _ = layout()
    b, q, p = coordinates(row)
    flip = change(row, edit)
    trial = edit or ("positive" if row[p] else "negative")
    expected, target_word, distance, steps = {
        "positive": ("1011", 0xA23800, 0, 24),
        "negative": ("1010", 0xA3E800, 0, 13),
        "head": ("1000", 0x4E82F5, 77039, 6),
        "birth": ("1000", 0xA9C2BD, 68552, 5),
        "parent": ("1010", 0xAB09EE, 68101, 3),
        "late": ("1010", 0xA8C800, 0, 13),
        "child": ("1011", 0xA22800, 0, 13),
    }[trial]
    station = b-distance
    go = trial == "positive"
    westmost = station+1-t-steps-(3*(129+41) if go else 0)
    if westmost < row.start:
        raise ValueError("preview too narrow for this intervention")
    contacts = [(u, j+q-q0, 1) for _, u, _, j, _ in commands()]
    windows = contacts + [(t, b+1, 24), (t, station+1, 11+steps),
                          (t+steps, station+1, 16 if go else 11)]
    if go:
        # Check the first three regenerations, leaving the rest to --scan.
        windows.extend((t+steps+129*i, station-41*i+1, 16) for i in (1, 2, 3))
    engine, bits = sample(row, windows, backend, flip=flip)
    taps = "".join(bits[:4])
    field, front, local, *hops = (int(word[::-1], 2) for word in bits[4:])
    if edit == "child":
        field ^= 1 << 12
    if (taps, field) != (expected, target_word):
        raise AssertionError(f"unexpected contacts {taps} or gate {field:#x}")
    if go:
        if [local]+hops != [PACKET]*4:
            raise AssertionError("packet missing in first four stations")
    elif local not in SAFE:
        raise AssertionError(f"missing local lock at station {station}")
    if distance and front != {"head": 0x3FA7, "birth": 0x5CB8, "parent": 0x38D4}[edit]:
        raise AssertionError(f"unexpected veto front {front:#x}")
    return engine, taps, field, station, t+steps, local


def main():
    from hashlib import sha256

    args = ArgumentParser(description=__doc__)
    args.add_argument("tape", choices=("10", "00"))
    args.add_argument("--edit", choices=("head", "birth", "parent", "late", "child"))
    args.add_argument("--extra", type=int, default=0, help="additional western stations")
    args.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args.add_argument("--scan", action="store_true", help="check every tick at absolute sites 0,1")
    a = args.parse_args()
    if a.extra < 0 or (a.edit and a.tape == "00"):
        args.error("extra must be nonnegative and edits require 10")
    if not INVERSE.is_file() or not EXE.is_file():
        args.error("run make preload_fast orbit_fast")
    bit = int(a.tape[0])
    inv, row = install(bit, a.extra, a.backend)
    print(inv, len(row.data), "cells starting at", row.start)
    print("SHA-256 of ASCII patch", sha256(row.data.encode()).hexdigest())
    engine, taps, field, x, time, state = probe(row, a.edit, a.backend)
    fire = bit and not a.edit
    print(engine, "positive-trial taps", taps, "field after edits", hex(field))
    print("packet" if fire else "lock", hex(state), "at station", x, "tick", time, flush=True)
    if a.scan:
        end = layout(0, a.extra)[-1]
        name, hit = first(row, "01", end, a.backend, flip=change(row, a.edit))
        print(name, "first 01 at sites 0,1 through tick", end, "=", hit)
        if hit != (end if fire else None):
            raise AssertionError("unexpected detector record")


if __name__ == "__main__":
    main()
