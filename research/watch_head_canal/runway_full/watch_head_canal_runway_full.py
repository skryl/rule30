"""One 01 detector for the seven Runway inputs and all nine interventions."""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from subprocess import run

from research.compass_queue.flare_retry.compass_queue_flare_retry import fuel
from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import MARKER, PLATE
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, SAFE, WALL
from research.watch_head_canal.lane.watch_head_canal_lane import digits, hop
from research.watch_head_canal.lane_full.watch_head_canal_lane_full import INVERSE

T = 33148
K = 33172
Q = 41*K-2994
WEST = Q-1-30146
CAP = 74
TIME = {"01": 4312345, "1": 4312358, "11": 4312410, "10": 4312592}
EDITS = {
    "01": {"head": (6, 21)},
    "1": {"head": (98, 24), "writer": (0, 32)},
    "11": {"head": (770, 24)},
    "10": {"head": (7090, 8), "writer": (0, 32), "miss": (770, 24),
           "birth": (770, 18), "parent": (818, 18)},
}
WORDS = ("01", "1", "11", "10", "", "0", "00")


def upper(tape):
    if tape not in WORDS:
        raise ValueError("need at most two bits")
    if not tape:
        return fuel("01") ^ 1536
    if len(tape) == 1:
        return fuel(tape+"1") ^ 76
    return fuel(tape)


def target(width=WEST):
    if width < 7:
        raise ValueError("need at least seven cells")
    block = "".join(str(c >> 2 & 1) for c in COLUMNS)
    return (block*((width-7+532)//533))[:width-7][::-1]+digits(CAP, 7)


@lru_cache(maxsize=3)
def common(backend="auto", width=WEST):
    """Fix the entire western input once for every experiment."""
    plate = "".join(str(PLATE >> (i % 137) & 1) for i in range(-30104, 0))
    bridge = plate+digits(MARKER, 42)
    x = int(bridge[::-1], 2) | upper("10") << len(bridge)
    drive = []
    for _ in range(T):
        drive.append(str(x & 3))
        x = hop(x)
    process = run([INVERSE, backend], input=f"{T} {''.join(drive)} {target(width)}\n",
                  text=True, capture_output=True, check=True)
    engine, pre = process.stdout.splitlines()
    if len(pre) != width or len(bridge) != 30146:
        raise AssertionError("incorrect western patch length")
    return engine, pre+bridge


def install(tape, n=0, backend="auto", *, width=WEST):
    z = upper(tape)
    if n < 0 or width > WEST:
        raise ValueError("invalid shift or western width")
    inv, pre = common(backend, width)
    start = Q+41*n-len(pre)
    return inv, Row(pre+digits(z, 37), start, WALL if width == WEST else "0", "0")


def change(tape, edit, n=0):
    if edit is None:
        return None
    if edit not in EDITS.get(tape, {}):
        raise ValueError("unknown intervention on this tape")
    t, j = EDITS[tape][edit]
    return t, Q+41*n+t+j


def contact(tape, edit=None):
    """Return the offset in stations and time to a packet or a lock."""
    if edit is None:
        return {"01": (1, 138), "1": (1, 151), "11": (2, 332), "10": (1, 385),
                "": (0, 11), "0": (1, 231), "00": (1, 231)}[tape]
    if edit == "head":
        return {"01": (2, 425), "1": (1, 257), "11": (1, 231), "10": (1, 205)}[tape]
    return (1, 231 if edit == "parent" or tape == "1" else 192)


def replay(tape, edit=None, n=0, backend="auto", *, scan=False, preview=False):
    if preview and scan:
        raise ValueError("absolute detector needs the complete western patch")
    flip = change(tape, edit, n)
    inv, row = install(tape, n, backend, width=36150 if preview else WEST)
    j, d = contact(tape, edit)
    b = 41*(K+n)
    station = b-41*j
    when = T+d
    live = tape in TIME and edit is None
    expected = TIME[tape]+129*n if live else None
    windows = [(T, b-128, 136), (when, station+1, 16 if live else 11)]
    if live:
        windows.extend((when+129*i, station+1-41*i, 16) for i in (1, 2))
    engine, data = sample(row, windows, backend, flip=flip)
    if data[0] != target(136):
        raise AssertionError("lost common terminal wall")
    state = int(data[1][::-1], 2)

    if live:
        if data[1:] != [digits(PACKET, 16)]*3 or (j+d+2) % 13 != 11:
            raise AssertionError("bad packet or relay phase")
        if when+129*(K+n-j) != expected:
            raise AssertionError("incorrect timing")
    elif state not in SAFE or (j+d+2) % 13 != 0:
        raise AssertionError(f"unexpected lock {state:#x}")
    if scan:
        _, actual = first(row, "01", max(TIME.values())+129*n, backend, flip=flip)
        if actual != expected:
            raise AssertionError(f"expected {expected} but found {actual}")
    return inv, engine, sha256(row.data.encode()).hexdigest(), station, when, state, expected


def trials():
    yield from ((w, None) for w in WORDS)
    yield from ((w, name) for w, edits in EDITS.items() for name in edits)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("tape", choices=("all", "-")+tuple(w for w in WORDS if w))
    p.add_argument("--edit", choices=("head", "writer", "miss", "birth", "parent"))
    p.add_argument("--extra", type=int, default=0)
    p.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--scan", action="store_true", help="check the absolute detector on every tick")
    group.add_argument("--preview", action="store_true", help="retain only the launch neighborhood")
    a = p.parse_args()
    w = "" if a.tape == "-" else a.tape
    if a.extra < 0 or a.edit and a.edit not in EDITS.get(w, {}):
        p.error("invalid extension or unsupported intervention")
    if not (EXE.is_file() and INVERSE.is_file()):
        p.error("run make orbit_fast preload_fast")

    if a.scan:
        print("Checking 01 at absolute sites 0,1 on all ticks through", max(TIME.values())+129*a.extra)
    for tape, edit in trials() if w == "all" else [(w, a.edit)]:
        inv, engine, digest, s, t, state, hit = replay(
            tape, edit, a.extra, a.backend, scan=a.scan, preview=a.preview)
        print(tape or "-", edit or "base", inv, engine,
              "preview" if a.preview else "full", "SHA-256", digest)
        print("  flip", change(tape, edit, a.extra), "station", s, "tick", t, hex(state),
              "first" if a.scan else "predicted first", hit, flush=True)


if __name__ == "__main__":
    main()
