"""Watch a generated mark and two Siren writes, including one literal miss."""
from argparse import ArgumentParser
from functools import lru_cache
from subprocess import run

from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import MARKER, PLATE
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, SAFE, WALL
from research.watch_head_canal.lane.watch_head_canal_lane import digits, hop
from research.watch_head_canal.lane_full.watch_head_canal_lane_full import INVERSE
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk
from research.watch_head_canal.refrain.watch_head_canal_refrain import FLAG, PROGRAM, WORDS, Result

SOURCE = Program(("1", FLAG))
SIREN = Program(("1000", FLAG, FLAG, "", FLAG, FLAG, FLAG, ""))
T, K, Q = 25618, 25640, 1048928
REPORT = 3333224
TAPS = (31, 29, 28, 23, 22, 20, 16, 15, 13, 11)
MODES = ("direct", "miss")
CONTACTS = {
    ("direct", 1): ("1000111000", "1111110100", "0101100111", "0001101011", "0010100110"),
    ("direct", 0): ("0000111000", "0011111100", "1101001010", "1001101010", "1011100111"),
    ("miss", 1): ("1011010010", "1101111101", "0110101110", "0011110101", "0001100110"),
    ("miss", 0): ("0011010010", "0001101101", "1110011100", "1011101110", "1000100100"),
}
TIMES = (0, 18, 358, 382, 5774)


def seed(mode, a):
    if mode not in MODES or a not in (0, 1):
        raise ValueError("expected a mode and one input bit")
    return (0x1A95B967144 if mode == "miss" else 0x1A9485B13C8) | a << 31


def commands(mode):
    """Check both loaded clock views against the full padded source."""
    z = seed(mode, 1)
    if z >> 37 != 13 or walk(z, 2) >> 37 != 13:
        raise AssertionError("incorrect two-entry header")
    if tuple((walk(z, 2 << i) ^ z).bit_length()-1 for i in range(1, 11)) != TAPS:
        raise AssertionError("incorrect tap offsets")
    v = walk(z, 18)
    if v >> 38 != 6 or walk(v, 4) >> 38 != 6:
        raise AssertionError("incorrect suffix clock")
    if tuple((walk(v, 4 << i) ^ v).bit_length()-1 for i in range(1, 10)) != TAPS[1:]:
        raise AssertionError("incorrect suffix taps")
    path = [(2*(age(i, w)-age(0, "1")), w)
            for i, (_, w) in enumerate(SOURCE.states("1", 4))]
    suffix = [(18+4*(age(i, w)-age(0, "1")), w)
              for i, (_, w) in enumerate(PROGRAM.states("1", 5))]
    padded = [w for _, w in SIREN.states("1000", 12)]
    if path[1:] != suffix[:4] or [w for _, w in suffix[1:]] != padded[8:]:
        raise AssertionError("inconsistent compact routine")
    return tuple(path[:1]+suffix)


@lru_cache(maxsize=4)
def common(backend="auto", preview=False):
    """Prepare the shared western field once using the direct positive reference."""
    plate = "".join(str(PLATE >> (j % 137) & 1) for j in range(-23258, 0))
    bridge = plate+digits(MARKER, 42)
    width = (2*T if preview else Q-1)-len(bridge)
    block = "".join(str(c >> 4 & 1) for c in COLUMNS)
    target = (block*((width+527)//533))[:width-5][::-1]+digits(7, 5)
    z = int(bridge[::-1], 2) | seed("direct", 1) << len(bridge)
    drive = []
    for _ in range(T):
        drive.append(str(z & 3))
        z = hop(z)
    proc = run([INVERSE, backend], input=f"{T} {''.join(drive)} {target}\n",
               text=True, capture_output=True, check=True)
    engine, data = proc.stdout.splitlines()
    if len(data) != width:
        raise AssertionError("incomplete western preimage")
    return engine, data+bridge


def install(mode, a, n=0, backend="auto", *, preview=False):
    z = seed(mode, a)
    if n < 0:
        raise ValueError("expected nonnegative distance")
    inv, data = common(backend, preview)
    return inv, Row(data+digits(z, 41), Q+41*n-len(data), "0" if preview else WALL)


def changes(mode, a, edit=None, n=0):
    """Interventions only. A forged flag replaces the four cells on a control."""
    seed(mode, a)
    if n < 0:
        raise ValueError("negative distance")
    q = Q+41*n
    if edit is None:
        return ()
    if edit == "mark":
        return ((18, q+18+29),)
    if edit == "read" and a:
        return ((382, q+382+23),)
    if (a and edit in WORDS) or (not a and edit == "forge"):
        word = edit if a else FLAG
        before = CONTACTS[mode, a][-1][6:]
        return tuple((5774, q+5774+j) for j, old, bit in zip(TAPS[6:], before, word)
                     if old != bit)
    raise ValueError("unsupported input and edit")


def expected(a, edit, n):
    return REPORT+129*n if a and edit in (None, FLAG) else None


def launch(mode, a, edit=None, n=0, backend="auto", *, preview=False):
    """Read all ten aligned sites before each edit, then find a pulse or lock."""
    flips = changes(mode, a, edit, n)
    inv, row = install(mode, a, n, backend, preview=preview)
    q, b = Q+41*n, 41*(K+n)
    probes = [(0, q+37, 5)] + [(t, q+t+j, 1) for t in TIMES for j in TAPS]
    windows = probes + [(T+d, b-41, 58) for d in range(386)]
    engine, data = sample(row, windows, backend, flips=flips)
    if data[0] != "1"+FLAG:
        raise AssertionError("incorrect initial rules")
    for i, t in enumerate(TIMES):
        if flips and t > flips[0][0]:
            break
        cells = "".join(data[1+10*i:11+10*i])
        if cells != CONTACTS[mode, a][i]:
            raise AssertionError(("incorrect literal taps", t, cells))
    retreat = 0
    for d, w in enumerate(data[len(probes):]):
        while retreat < 2:
            index = 42-41*retreat
            phase = (4+d+retreat) % 13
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
                raise AssertionError((mode, a, edit, retreat, d, hit))
            return Result(inv, engine, retreat, d, hit)
    raise AssertionError("missing pulse or lock")


def scan(mode, a, edit=None, n=0, backend="auto"):
    """Check sites 0 and 1 at every tick through the positive date."""
    flips = changes(mode, a, edit, n)
    inv, row = install(mode, a, n, backend)
    engine, found = first(row, "01", REPORT+129*n, backend, flips=flips)
    if found != expected(a, edit, n):
        raise AssertionError((mode, a, edit, found))
    return inv, engine, found


def trials(mode):
    for a in (0, 1):
        yield mode, a, None
        yield mode, a, "mark"
    yield mode, 0, "forge"
    yield mode, 1, "read"
    for word in WORDS:
        if word != FLAG:
            yield mode, 1, word


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=MODES)
    p.add_argument("input", choices=("0", "1", "all"))
    p.add_argument("--edit", choices=(*WORDS, "forge", "mark", "read"))
    p.add_argument("--extra", type=int, default=0)
    p.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--scan", action="store_true", help="observe the detector on every tick")
    group.add_argument("--preview", action="store_true", help="build only the launch neighborhood")
    args = p.parse_args()
    if args.extra < 0 or (args.edit and args.input == "all"):
        p.error("invalid distance or edit")
    if not (EXE.is_file() and INVERSE.is_file()):
        p.error("run make orbit_fast preload_fast")
    print("Positive commands", commands(args.mode), flush=True)
    jobs = trials(args.mode) if args.input == "all" else [(args.mode, int(args.input), args.edit)]
    for mode, a, edit in jobs:
        params = mode, a, edit, args.extra, args.backend
        try:
            result = scan(*params) if args.scan else launch(*params, preview=args.preview)
        except ValueError as e:
            p.error(str(e))
        print(mode, a, edit or "ordinary", result, flush=True)


if __name__ == "__main__":
    main()
