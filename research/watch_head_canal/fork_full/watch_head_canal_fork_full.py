"""Rebuild the entire common Fork patch, then check absolute sites 0 and 1."""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from subprocess import run

from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE, WALL
from research.watch_head_canal.lane.watch_head_canal_lane import digits, hop
from research.watch_head_canal.lane_full.watch_head_canal_lane_full import INVERSE

T = 7090
K = 8192
N = 15
SEED = 0x4449D07
WIDTH = 41*(T+13)+N-T
TAP = ((0, 22), (6, 17), (770, 17), (770, 7), (818, 7), (T, 0))

# (word, intervention) -> (intervention index, stations used, delay, local state)
# State is the 16-bit relay packet or an 11-bit lock. Low bit is west.
CASES = {
    ("00", None): (None, 209, 12, 0x55C),
    ("01", None): (None, 216, 55, PACKET),
    ("11", None): (None, 215, 69, PACKET),
    ("10", None): (None, 1, 140, PACKET),
    ("01", "early"): (1, 207, 1, 0x55C),
    ("11", "bypass"): (2, 215, 69, PACKET),
    ("10", "miss"): (2, 187, 8, 0x45C),
    ("10", "birth"): (3, 187, 8, 0x45C),
    ("10", "parent"): (4, 181, 1, 0x45C),
    ("10", "child"): (5, 1, 194, 0x05C),
}


def target(width=WIDTH):
    if width < N:
        raise ValueError("need room for the terminal word")
    return (WALL[::-1]*((width-N+532)//533))[N-width:]+digits(4564, N)


@lru_cache(maxsize=3)
def west(backend="auto", width=WIDTH):
    """The inverse depends only on the fixed reference, before choosing the input."""
    drive = []
    z = SEED
    for _ in range(T):
        drive.append(str(z & 3))
        z = hop(z)
    process = run([INVERSE, backend], input=f"{T} {''.join(drive)} {target(width)}\n",
                  text=True, capture_output=True, check=True)
    engine, pre = process.stdout.splitlines()
    if len(pre) != width or z != 0x4868A23:
        raise AssertionError("incorrect reference evolution or dimensions")
    return engine, pre


def install(tape, n=0, backend="auto"):
    if (tape, None) not in CASES or n < 0:
        raise ValueError("need two binary digits and a nonnegative extension")
    inv, pre = west(backend)
    z = SEED ^ (int(tape[0] == "0") << 22) ^ (int(tape[1]) << 17)
    start = 41*(K+n-T-13)+1
    return inv, Row(pre+digits(z, 27), start, WALL, "0")


def timing(tape, edit=None, n=0):
    if (tape, edit) not in CASES or n < 0:
        raise ValueError("invalid trial")
    flip, used, delay, state = CASES[tape, edit]
    q = 41*(K+n)+1+N-T
    station = 41*(K+n-used)
    tick = T+delay
    change = None
    if flip is not None:
        u, j = TAP[flip]
        change = (u, q+u+j)
    return q, station, tick, change, state


def alarm_time(tape, edit=None, n=0):
    _, station, tick, _, state = timing(tape, edit, n)
    return tick+129*(station//41) if state == PACKET else None


def replay(tape, edit=None, n=0, backend="auto", scan=False):
    q, station, tick, change, state = timing(tape, edit, n)
    inv, row = install(tape, n, backend)
    if row.start+WIDTH != q or (row[q+22], row[q+17]) != tuple(map(int, tape)):
        raise AssertionError("wrong input placement")
    taps = [(u, q+u+j, 1) for u, j in TAP]
    width = 16 if state == PACKET else 11
    local = (tick, station+1, width)
    engine, bits = sample(row, taps+[local], backend, flip=change)
    samples = "".join(bits[:-1])
    value = int(bits[-1][::-1], 2)
    if value != state or (state != PACKET and state not in SAFE):
        raise AssertionError(f"wrong packet or lock {value:#x}")
    expected = alarm_time(tape, edit, n)
    if scan:
        through = alarm_time("10", n=n)
        _, observed = first(row, "01", through, backend, flip=change)
        if observed != expected:
            raise AssertionError(f"expected {expected}, first match {observed}")
    return inv, engine, sha256(row.data.encode()).hexdigest(), samples, value, expected


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("tape", choices=("00", "01", "10", "11", "all"))
    p.add_argument("--edit", choices=tuple(b for _, b in CASES if b))
    p.add_argument("--extra", type=int, default=0)
    p.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    p.add_argument("--scan", action="store_true", help="test every tick up to the latest predicted alarm")
    a = p.parse_args()
    if not (INVERSE.is_file() and EXE.is_file()):
        p.error("run make preload_fast orbit_fast")
    if a.extra < 0 or (a.tape, a.edit) not in CASES and (a.tape, a.edit) != ("all", None):
        p.error("choose a supported tape and intervention and nonnegative extra distance")
    trials = CASES if a.tape == "all" else [(a.tape, a.edit)]
    print("Complete patch length", WIDTH+27, "ticks checked through" if a.scan else "scan off",
          alarm_time("10", n=a.extra) if a.scan else "")
    for tape, edit in trials:
        inv, engine, digest, samples, value, hit = replay(tape, edit, a.extra, a.backend, a.scan)
        _, station, tick, flip, _ = timing(tape, edit, a.extra)
        print(tape, edit or "base", inv, engine, "flip", flip, "patch SHA-256", digest)
        print("  taps", samples, "station", station, "tick", tick, hex(value),
              "observed first" if a.scan else "predicted first", hit, flush=True)


if __name__ == "__main__":
    main()
