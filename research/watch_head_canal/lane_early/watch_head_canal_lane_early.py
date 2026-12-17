"""Replay each independent early veto up to its permanent lock."""
from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from subprocess import run

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, SAFE, tick, verify_safe
from research.watch_head_canal.lane.watch_head_canal_lane import CARRIER, SEED, digits, layout, trace


T = layout()[1]
WIDTH = 2*T
EDITS = {"head": (0, 17), "birth": (6930, 7), "parent": (7362, 7)}


def expected():
    return "".join(str(COLUMNS[i % 533] & 1)
                   for i in reversed(range(WIDTH-12)))+digits(0x800, 12)


def proposal():
    source = REPO_ROOT.joinpath("Rule30") / "WatchHeadCanalLaneStrip.lean"
    chunks = source.read_text().split("def initial : Nat := laneOpening%[")[1].split("]")[0]
    text = "".join(x.strip()[2:] for x in chunks.split(","))
    return digits(int(text, 16), WIDTH)


def rebuild():
    """Recompute the entire proposed numeral by the two-column inverse."""
    drive = "".join(str(z & 3) for z in trace())
    proc = run([EXE.with_name("preload_fast"), "auto"], text=True, check=True,
               input=f"{T} {drive} {expected()}\n", capture_output=True)
    if proc.stdout.splitlines()[1] != proposal():
        raise AssertionError("inverse mismatch")


@lru_cache(None)
def cone():
    rail = digits(CARRIER, 36)
    word = proposal()+digits(SEED, 21)+(rail*(WIDTH//36))[21:]
    return Row(word, -WIDTH, "0", rail)


def locked(field, phase):
    """Check all extensions through the next phase zero."""
    current = {field}
    while phase:
        bit = CLOCK >> phase & 1
        if not bit and any(z & 1 for z in current):
            return False
        current = {tick(z | a << 11, bit) % 2048 for z in current for a in (0, 1)}
        phase = (phase+1) % 13
    return current <= SAFE


def replay(name=None, backend="auto"):
    change = None
    windows = []
    if name is not None:
        t, pin = EDITS[name]
        change = (t, t+pin)
        windows.append((t, t+pin, 1))
    windows.append((T, T-WIDTH, WIDTH+1))
    _, values = sample(cone(), windows, backend, flip=change)
    strip, child = values[-1][:-1], values[-1][-1]
    target = expected()
    if name is None:
        if strip != target or child != "1":
            raise AssertionError("unaltered trajectory mismatch")
        return None
    if values[0] != "1" or child != "0":
        raise AssertionError("one-site intervention failed")
    first = next(i for i in range(WIDTH) if strip[i] != target[i])
    site = 13-WIDTH+first
    k = (-site)//41+1
    cut = WIDTH-12-41*k
    if cut < 0 or strip[:cut] != target[:cut]:
        raise AssertionError("uncertified lower continuation")
    code = int(strip[cut:cut+11][::-1], 2)
    if not locked(code, k % 13):
        raise AssertionError("failed lock")
    return site, -41*k, k % 13, code


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true")
    options = parser.parse_args()
    if options.rebuild:
        rebuild()
    verify_safe()
    replay()
    print("Edit, first difference, station, phase, lock word at tick", T)
    for label in EDITS:
        print(label, *replay(label))
