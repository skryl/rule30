"""Replay the three literal Wire cells all the way to the fixed 01 detector."""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from itertools import product
from subprocess import run

from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import MARKER, PLATE
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, SAFE, WALL
from research.watch_head_canal.lane.watch_head_canal_lane import digits, hop
from research.watch_head_canal.lane_full.watch_head_canal_lane_full import INVERSE

T, K = 14689, 14708
Q = 41*K-1323
PLATE_LENGTH = T-1367
WEST = Q-1-PLATE_LENGTH-42
PREVIEW = 2*T-PLATE_LENGTH-42
WORDS = tuple(map("".join, product("01", repeat=3)))
FIRST = (1912038, 1912025)
STRAY = (1912350, 1912246)
HEADS = ((3272, 17), (3144, 19))


def payload(pab):
    if pab not in WORDS:
        raise ValueError("expected three bits, program / first / second")
    p, a, b = map(int, pab)
    return 0x1d8e724ed38 | p << 37 | a << 33 | b << 27


def target(width):
    """The release wall is in phase seven with one extra high bit."""
    if width < 1:
        raise ValueError("need at least one bit")
    block = "".join(str(c >> 7 & 1) for c in COLUMNS)
    return (block*((width-1+532)//533))[:width-1][::-1]+"1"


@lru_cache(maxsize=4)
def common(backend="auto", *, preview=False):
    """Use the same boundary for all eight inputs, including the zero appendant."""
    width = PREVIEW if preview else WEST
    plate = "".join(str(PLATE >> (i % 137) & 1) for i in range(-PLATE_LENGTH, 0))
    bridge = plate+digits(MARKER, 42)
    x = int(bridge[::-1], 2) | payload("110") << len(bridge)
    drive = []
    for _ in range(T):
        drive.append(str(x & 3))
        x = hop(x)
    process = run([INVERSE, backend], input=f"{T} {''.join(drive)} {target(width)}\n",
                  text=True, capture_output=True, check=True)
    engine, pre = process.stdout.splitlines()
    if len(pre) != width or len(bridge) != 13364:
        raise AssertionError("incorrect western patch length")
    return engine, pre+bridge


def install(pab, n=0, backend="auto", *, preview=False):
    z = payload(pab)
    if n < 0:
        raise ValueError("negative shift")
    inv, pre = common(backend, preview=preview)
    start = Q+41*n-len(pre)
    return inv, Row(pre+digits(z, 41), start, "0" if preview else WALL, "0")


def changes(pab, edit=None, n=0):
    """Absolute addresses. Diagnostic edits are made after sampling the tick."""
    payload(pab)
    b = int(pab[2])
    items = {None: (), "raw": ((7, 37),)}
    mask = (32, 33, 34, 36, 37) if pab[1] == "1" else (30, 31, 33, 34, 36, 37)
    items["exchange"] = tuple((7, j) for j in mask)
    if pab[:2] == "11":
        items.update(child=(HEADS[b],), birth=((3080, HEADS[b][1]),),
                     swap=((3080, 27),), swapped=((3080, 27), HEADS[1-b]))
    if edit not in items:
        raise ValueError("unknown diagnostic on this input")
    return tuple((t, Q+41*n+t+j) for t, j in items[edit])


def trials():
    for w in WORDS:
        yield w, None
        yield w, "raw"
        if w.startswith("11"):
            for edit in ("child", "birth", "swap", "swapped"):
                yield w, edit


def expected(pab, edit=None, n=0):
    """First absolute report time in the theorem, including separate diagnostics."""
    changes(pab, edit, n)
    p, a, b = map(int, pab)
    if edit == "raw" and not a:
        return STRAY[p]+129*n if b else None
    if edit in ("child", "birth", "swapped"):
        return None
    if edit in ("raw", "exchange"):
        p ^= 1
    if edit == "swap":
        b ^= 1
    return FIRST[b]+129*n if p and a else None


def launch(pab, edit=None, n=0, backend="auto", *, preview=False):
    flips = changes(pab, edit, n)
    inv, row = install(pab, n, backend, preview=preview)
    b = 41*(K+n)
    j = 2 if (pab, edit) == ("001", "raw") else 1
    station = b-41*j
    q = Q+41*n
    # Inspect the literal input, the moving program cell and the terminal wall.
    windows = [(0, q+37, 1), (0, q+33, 1), (0, q+27, 1), (7, q+44, 1),
               (T, b-130, 132)]
    # Let the orbit choose the first packet or lock inside a wide launch interval.
    dates = [d for d in range(640) if (7+j+d) % 13 in (0, 11)]
    windows.extend((T+d, station+1, 16 if (7+j+d) % 13 else 11) for d in dates)
    engine, data = sample(row, windows, backend, flips=flips)
    if "".join(data[:4]) != pab+pab[0] or data[4] != target(132):
        raise AssertionError("lost program, tape or common terminal wall")
    for d, word in zip(dates, data[5:], strict=True):
        z = int(word[::-1], 2)
        if len(word) == 16 and z == PACKET:
            return row, inv, engine, T+d, z, T+d+129*(K+n-j)
        if len(word) == 11 and z in SAFE:
            return row, inv, engine, T+d, z, None
    raise AssertionError("no packet or lock at the selected station")


def replay(pab, edit=None, n=0, backend="auto", *, preview=False, scan=False):
    if preview and scan:
        raise ValueError("checking the origin requires the full installation")
    row, inv, engine, t, z, hit = launch(pab, edit, n, backend, preview=preview)
    predicted = expected(pab, edit, n)
    if hit != predicted:
        raise AssertionError(f"expected first {predicted}, contact predicted {hit}")
    if scan:
        horizon = max(STRAY)+129*n
        _, found = first(row, "01", horizon, backend, flips=changes(pab, edit, n))
        if found != hit:
            raise AssertionError(f"predicted first {hit}, found {found}")
    return inv, engine, sha256(row.data.encode()).hexdigest(), t, z, hit


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("pab", choices=("all",)+WORDS, help="program bit followed by two tape bits")
    p.add_argument("--edit", choices=("raw", "birth", "child", "swap", "swapped", "exchange"))
    p.add_argument("--extra", type=int, default=0)
    p.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--scan", action="store_true", help="check absolute sites 0 and 1 directly")
    group.add_argument("--preview", action="store_true", help="replay only the launch neighborhood")
    a = p.parse_args()
    if a.extra < 0 or a.edit and (a.pab == "all" or
                                  a.edit != "exchange" and (a.pab, a.edit) not in trials()):
        p.error("invalid shift or diagnostic")
    if not (EXE.is_file() and INVERSE.is_file()):
        p.error("run make orbit_fast preload_fast")
    if a.scan:
        print("Checking 01 at the origin through", max(STRAY)+129*a.extra)
    for w, edit in trials() if a.pab == "all" else [(a.pab, a.edit)]:
        inv, engine, digest, when, z, hit = replay(
            w, edit, a.extra, a.backend, preview=a.preview, scan=a.scan)
        print(w, edit or "ordinary", inv, engine, "preview" if a.preview else "full", digest)
        print("  flips", changes(w, edit, a.extra), "contact", when, hex(z),
              "first" if a.scan else "predicted first", hit, flush=True)


if __name__ == "__main__":
    main()
