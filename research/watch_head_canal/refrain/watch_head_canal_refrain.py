"""Replay an actual 0110 write, read and copy before a fixed oscillator breaks."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from subprocess import run
from typing import NamedTuple

from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import MARKER, PLATE
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, SAFE, WALL
from research.watch_head_canal.lane.watch_head_canal_lane import digits, hop
from research.watch_head_canal.lane_full.watch_head_canal_lane_full import INVERSE
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

FLAG = "0110"
PROGRAM = Program((FLAG,))
SIREN = Program((FLAG, FLAG, FLAG, ""))
T, K, Q = 12076, 12101, 495057
REPORT = 1573115
PLATE_SIZE = 10948
TAPS = (32, 30, 29, 27, 24, 23, 16, 15, 12)
WORDS = tuple("".join(w) for w in product("01", repeat=4))
EARLY = {f"{t}:{j}": (t, j) for t, taps in ((170, TAPS[1:5]), (182, TAPS[2:5]))
         for j in taps}


def seed(a):
    if a not in (0, 1):
        raise ValueError("expected a singleton bit")
    return 0x1AE871EA6A1 | a << 32


def commands():
    """Compact program states and their uncompressed Siren counterparts."""
    z = seed(1)
    if z >> 38 != 6 or walk(z, 2) >> 38 != 6:
        raise AssertionError("incorrect upper clock")
    if tuple((walk(z, 2 << i) ^ z).bit_length()-1 for i in range(1, 10)) != TAPS:
        raise AssertionError("mismatched data taps")
    if (seed(0) ^ walk(seed(0), 4)).bit_length()-1 != TAPS[0]:
        raise AssertionError("mismatched control tap")
    tapes = [w for _, w in PROGRAM.states("1", 5)]
    padded = [w for _, w in SIREN.states("1000", 8)]
    if padded[1] != "000"+FLAG or padded[4:] != tapes[1:]:
        raise AssertionError("padding disagreement")
    return tuple((2*(age(i, w)-age(0, "1")), w) for i, w in enumerate(tapes))


@lru_cache(maxsize=4)
def common(backend="auto", preview=False):
    """Invert the same western field for both inputs, using 1 as reference."""
    plate = "".join(str(PLATE >> (j % 137) & 1) for j in range(-PLATE_SIZE, 0))
    bridge = plate+digits(MARKER, 42)
    width = (2*T if preview else Q-1)-len(bridge)
    block = "".join(str(c >> 1 & 1) for c in COLUMNS)
    target = (block*((width+531)//533))[:width-1][::-1]+"0"
    z = int(bridge[::-1], 2) | seed(1) << len(bridge)
    drive = []
    for _ in range(T):
        drive.append(str(z & 3))
        z = hop(z)
    proc = run([INVERSE, backend], input=f"{T} {''.join(drive)} {target}\n",
               text=True, capture_output=True, check=True)
    engine, data = proc.stdout.splitlines()
    if len(data) != width:
        raise AssertionError("short inverse")
    return engine, data+bridge


def install(a, n=0, backend="auto", *, preview=False):
    z = seed(a)
    if n < 0:
        raise ValueError("expected nonnegative distance")
    inv, data = common(backend, preview)
    return inv, Row(data+digits(z, 41), Q+41*n-len(data), "0" if preview else WALL)


def changes(a, edit=None, n=0):
    """All interventions are diagnostic. The positive and control need none."""
    seed(a)
    if n < 0 or (edit is not None and not a):
        raise ValueError("invalid distance or control edit")
    if edit is None:
        return ()
    q = Q+41*n
    if edit in WORDS:
        return tuple((2878, q+2878+j) for j, old, bit in zip(TAPS[5:], FLAG, edit)
                     if old != bit)
    if edit in EARLY:
        t, j = EARLY[edit]
        return ((t, q+t+j),)
    raise ValueError("expected a four-bit assignment or early tap name")


class Result(NamedTuple):
    inverse: str
    engine: str
    retreat: int
    delay: int
    first_pair: int | None


def expected(a, edit=None, n=0):
    return REPORT+129*n if a and edit in (None, FLAG) else None


def launch(a, edit=None, n=0, backend="auto", *, preview=False):
    """Sample real taps and find the first relay pulse or absorbing prefix."""
    flips = changes(a, edit, n)
    inv, row = install(a, n, backend, preview=preview)
    q, b = Q+41*n, 41*(K+n)
    probes = [(0, q+32, 1), (0, q+38, 4)]
    if a:
        probes += [(t, q+t+j, 1) for t in (0, 170, 182, 2878) for j in TAPS[1:]]
    windows = probes+[(T+d, b-41, 58) for d in range(377)]
    engine, data = sample(row, windows, backend, flips=flips)
    if data[:2] != [str(a), FLAG]:
        raise AssertionError("incorrect initial input or raw rule")
    if a:
        before = "".join(data[2:len(probes)])
        length = {170: 16, 182: 24}.get(flips[0][0] if flips else 0, 32)
        if before[:length] != "00010010011011000110100111100110"[:length]:
            raise AssertionError(("incorrect literal taps", before))
    retreat = 0
    for d, w in enumerate(data[len(probes):]):
        while retreat < 2:
            index = 42-41*retreat
            phase = (1+d+retreat) % 13
            if int(w[index-1]) != COLUMNS[0] >> phase & 1:
                raise AssertionError("lost wall")
            z = int(w[index:index+16][::-1], 2)
            if phase == 11 and z == PACKET:
                hit = T+d+129*(K+n-retreat)
            elif phase == 0 and z & 2047 in SAFE:
                hit = None
            elif w[index-1:index+1] == "01":
                retreat += 1
                continue
            else:
                break
            if hit != expected(a, edit, n):
                raise AssertionError((a, edit, retreat, d, hit))
            return Result(inv, engine, retreat, d, hit)
    raise AssertionError("missing pulse or lock")


def scan(a, edit=None, n=0, backend="auto"):
    """Independent full light cone, including every tick starting from zero."""
    flips = changes(a, edit, n)
    inv, row = install(a, n, backend)
    engine, found = first(row, "01", REPORT+129*n, backend, flips=flips)
    if found != expected(a, edit, n):
        raise AssertionError((a, edit, found))
    return inv, engine, found


def trials():
    yield 0, None
    yield 1, None
    for edit in (*WORDS, *EARLY):
        yield 1, edit


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", choices=("0", "1", "all"))
    p.add_argument("--edit", choices=(*WORDS, *EARLY))
    p.add_argument("--extra", type=int, default=0, help="additional stations")
    p.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--scan", action="store_true", help="read sites 0 and 1 on every tick")
    group.add_argument("--preview", action="store_true", help="only build the launch neighborhood")
    args = p.parse_args()
    if args.extra < 0 or (args.edit and args.input != "1"):
        p.error("invalid distance or input for edit")
    if not (EXE.is_file() and INVERSE.is_file()):
        p.error("run make orbit_fast preload_fast")
    print("Positive commands", commands(), flush=True)
    for a, edit in trials() if args.input == "all" else [(int(args.input), args.edit)]:
        params = a, edit, args.extra, args.backend
        result = scan(*params) if args.scan else launch(*params, preview=args.preview)
        print(a, edit or "ordinary", result, flush=True)


if __name__ == "__main__":
    main()
