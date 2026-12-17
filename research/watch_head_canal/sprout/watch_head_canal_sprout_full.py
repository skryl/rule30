"""Replay the three literal Sprout cells all the way to the fixed 01 detector."""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from subprocess import run

from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import MARKER, PLATE
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, SAFE, WALL
from research.watch_head_canal.lane.watch_head_canal_lane import digits, hop
from research.watch_head_canal.lane_full.watch_head_canal_lane_full import INVERSE

T, K = 26227, 26244
Q = 41*K-2367
PLATE_LENGTH = T-2415
WEST = Q-1-PLATE_LENGTH-42
PREVIEW = 2*T-PLATE_LENGTH-42
WORDS = ("010", "110", "001", "101", "000", "100")
FIRST = (3411939, 3411718)
EDITS = ("mark", "birth", "skip", "write", "cross", "birth+mark", "skip+mark", "write+mark")


def payload(abc):
    if abc not in WORDS:
        raise ValueError("expected a three-bit input with suffix 00, 01 or 10")
    a, b, c = map(int, abc)
    return 0x3542d112870c6e | a << 42 | b << 35 | c << 30


def target(width):
    """Read the common wall at phase nine, capped with 10110."""
    if width < 5:
        raise ValueError("need at least five sites")
    block = "".join(str(c >> 9 & 1) for c in COLUMNS)
    return (block*((width-5+532)//533))[:width-5][::-1] + digits(13, 5)


@lru_cache(maxsize=4)
def common(backend="auto", *, preview=False):
    """Use the same boundary for all six inputs."""
    width = PREVIEW if preview else WEST
    plate = "".join(str(PLATE >> (i % 137) & 1) for i in range(-PLATE_LENGTH, 0))
    bridge = plate+digits(MARKER, 42)
    x = int(bridge[::-1], 2) | payload("010") << len(bridge)
    drive = []
    for _ in range(T):
        drive.append(str(x & 3))
        x = hop(x)
    process = run([INVERSE, backend], input=f"{T} {''.join(drive)} {target(width)}\n",
                  text=True, capture_output=True, check=True)
    engine, pre = process.stdout.splitlines()
    if len(pre) != width or len(bridge) != 23854:
        raise AssertionError("incorrect western patch length")
    return engine, pre+bridge


def install(abc, n=0, backend="auto", *, preview=False):
    z = payload(abc)
    if n < 0:
        raise ValueError("negative shift")
    inv, pre = common(backend, preview=preview)
    start = Q+41*n-len(pre)
    return inv, Row(pre+digits(z, 54), start, "0" if preview else WALL, "0")


def changes(abc, edit=None, n=0):
    """Return absolute positions. Each flip follows the named tick's samples."""
    payload(abc)
    if edit is None:
        return ()
    if edit not in EDITS or abc[1:] != "10":
        raise ValueError("diagnostics require a positive input and a known edit")
    offset = 4*int(abc[0])
    events = {"mark": (6550-offset, 20), "birth": (6166-offset, 20),
              "skip": (6166-offset, 30), "write": (6-offset, 35),
              "cross": (6546+offset, 20)}
    return tuple((t, Q+41*n+t+j) for t, j in (events[key] for key in edit.split("+")))


def trials():
    for w in WORDS:
        yield w, None
    for edit in EDITS:
        for w in WORDS[:2]:
            yield w, edit


def expected(abc, edit=None, n=0):
    changes(abc, edit, n)
    if edit == "cross":
        return FIRST[1]+129*n
    if edit is None and abc[1:] == "10":
        return FIRST[int(abc[0])]+129*n
    return None


def scan(abc, edit=None, n=0, backend="auto"):
    """Check raw detector cells at every tick with no transport assumptions."""
    flips = changes(abc, edit, n)
    inv, row = install(abc, n, backend)
    horizon = max(FIRST)+129*n
    engine, found = first(row, "01", horizon, backend, flips=flips)
    if found != expected(abc, edit, n):
        raise AssertionError((abc, edit, expected(abc, edit, n), found))
    return inv, engine, sha256(row.data.encode()).hexdigest(), found


def launch(abc, edit=None, n=0, backend="auto", *, preview=False):
    """Find a packet or lock by searching three consecutive Canal stations."""
    flips = changes(abc, edit, n)
    inv, row = install(abc, n, backend, preview=preview)
    q, b = Q+41*n, 41*(K+n)
    off = 4*int(abc[0])
    probes = [(0, q+j, 1) for j in (42, 35, 30)] + [(1, q+46, 9)]
    if abc[1:] == "10":
        probes += [(6-off, q+6-off+35, 1), (6166-off, q+6166-off+30, 1),
                   (6166-off, q+6166-off+20, 1), (6550-off, q+6550-off+20, 1)]
    probes.append((T, b-122, 128))
    windows = probes + [(T+d, b-82, 99) for d in range(705)]
    engine, data = sample(row, windows, backend, flips=flips)
    if "".join(data[:3]) != abc or data[3] != "101010101":
        raise AssertionError("incorrect input taps or clock")
    if data[len(probes)-1] != target(128):
        raise AssertionError("incorrect terminal wall")
    if edit is None and abc[1:] == "10" and "".join(data[4:8]) != "1011":
        raise AssertionError(("check ordinary contacts", data[4:8]))
    # Keep the stations to the west unperturbed. Move the boundary
    # only if the next step could disturb the last intact station.
    j = 0
    for d, word in enumerate(data[len(probes):]):
        while j < 3:
            offset = 83-41*j
            phase = (9+j+d) % 13
            if int(word[offset-1]) != COLUMNS[0] >> phase & 1:
                raise AssertionError("lost western boundary")
            z = int(word[offset:offset+(16 if phase else 11)][::-1], 2)
            if phase == 11 and z == PACKET:
                hit = T+d+129*(K+n-j)
            elif not phase and z in SAFE:
                hit = None
            elif word[offset-1] == "0" and word[offset] == "1":
                j += 1
                continue
            else:
                break
            if hit != expected(abc, edit, n):
                raise AssertionError((abc, edit, j, d, z, hit))
            return inv, engine, j, d, z, hit
    raise AssertionError("no packet or lock at launch")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("abc", choices=("all",)+WORDS)
    p.add_argument("--edit", choices=EDITS)
    p.add_argument("--extra", default=0, type=int, help="additional stations before the origin")
    p.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    g = p.add_mutually_exclusive_group()
    g.add_argument("--scan", action="store_true", help="scan both cells to the final date")
    g.add_argument("--preview", action="store_true", help="restrict to the launch neighborhood")
    args = p.parse_args()
    if args.extra < 0 or args.edit and args.abc not in WORDS[:2]:
        p.error("invalid shift or edit")
    if not (EXE.is_file() and INVERSE.is_file()):
        p.error("run make orbit_fast preload_fast")
    for w, e in trials() if args.abc == "all" else [(args.abc, args.edit)]:
        trial = w, e, args.extra, args.backend
        record = scan(*trial) if args.scan else launch(*trial, preview=args.preview)
        print(w, e or "ordinary", *record, flush=True)


if __name__ == "__main__":
    main()
