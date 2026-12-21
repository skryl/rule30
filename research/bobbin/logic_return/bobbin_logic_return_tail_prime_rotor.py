"""Sample the four simultaneous bits and the earlier one-bit wrap pulse.

The longer board is an independent way to recover the compact 3012
cells. Both have the same literal period-14 left tail and right zeros.
"""

from argparse import ArgumentParser

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_scan as scan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

RUNS = (23, 28, 30, 33, 34, 43, 62, 67, 72, 92, 101, 106,
        127, 168, 194, 236, 300, 329, 349, 409, 457, 587, 704)
# One B tile between successive nonempty A runs.
WORD = "1".join("0"*n for n in RUNS)
WARMUP = 12*(33+3438)
PERIOD = f"{0x3e28:014b}"[::-1]
OFFSETS = (872, 497, 578, 5)
WIDTH = 3012
SEED = int(
    "f8a1cde9270cd89c35828fb5c6702e33489c375578706a729c7901f7b24872b2659f3a17"
    "04043662474307ac239efc1ac89dfcf331c085cc11ee1397e63d433038f653e0e4d14328"
    "d2d8be0a7abef7396d8005fe542e5d8e604c0c930f4f55c549ce8be9428e0cf221425140"
    "be15e338a458cb30acd29a6c1594b4afb5b1b9d5e657fdc3dc92dd72658f30758445d611"
    "696b2956eeec692d145a20bbe27bdcf2c6ecf7be7384e686272211724f7a9e7d3f1689c7"
    "676c8278c88531b32bb23721214962538270f3672e029f6be9e96f074e912084ddd879c9"
    "8f0622a2c3169717ba43af46d14e3d846d572cf85744054f5b2bc7cbc720aa04906b0290"
    "3567a0211da615002b08cd3a85bc57d04ebee9180cd1e778f8285954f295fb86f92ff695"
    "fdda728a4ede23426ae54f3dba4483d2f65d79a871f01266ac94413eee581957ae1b0314"
    "b0413578147a716ee07e1bf500cfd6e609b125ff1551a01142eaee9fb1e7b882557981e2"
    "952123c7613effae5dd75a5975b0f0d9e", 16)


def original():
    bits = f"{scan.trigger.HEAD[0]:016b}"[::-1]
    fields = (scan.prime.FIELDS[int(c)] for c in scan.SHORT_PREFIX+WORD)
    bits += "".join(f"{raw:0{w}b}"[::-1] for w, raw in fields)
    return Row(bits[::-1], 1-len(bits), left=PERIOD)


def compact():
    return Row(f"{SEED:0{WIDTH}b}", 1-WIDTH, left=PERIOD)


def recover(backend="auto"):
    """Cut out exactly the cells used by the independent Lean certificate."""
    row = original()
    site = row.start+WARMUP
    engine, (seed,) = sample(row, [(WARMUP, site, WIDTH)], backend)
    if int(seed, 2) != SEED:
        raise ValueError("long orbit did not regenerate the compact seed")
    return engine, seed


def trace(backend="auto"):
    """The trit at the right-facing cut is 2 for a high and 0/1 otherwise."""
    engine, cells = sample(compact(), [(t, t-WIDTH+1, 2) for t in range(1506)], backend)
    return engine, "".join("2" if a == "1" else b for a, b in cells)


def read(count=64, *, extended=False, backend="auto"):
    """Return (engine, [(value, wrap), ...]) from one ordinary orbit."""
    if count <= 0:
        raise ValueError("expected at least one visit")
    row = original() if extended else compact()
    base = WARMUP if extended else 0
    shift = base-len(row.data)
    windows = []
    for i in range(count):
        windows.append((base+1401+9*i, shift+1401-5*i-304, 1, i, 4))
        for j, d in enumerate(OFFSETS):
            windows.append((base+1463+9*i, shift+1463-5*i-d, 1, i, j))
    windows.sort()
    engine, cells = sample(row, [w[:3] for w in windows], backend)
    values = [0]*count
    for (_, _, _, i, j), bit in zip(windows, cells):
        values[i] |= int(bit) << j
    return engine, [(v & 15, v >> 4) for v in values]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=64)
    parser.add_argument("--extended", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.extended:
        recover(args.backend)
    engine, values = read(args.count, extended=args.extended, backend=args.backend)
    for i, (value, wrap) in enumerate(values):
        if value != (i+11) % 16 or wrap != (value == 0):
            raise RuntimeError((i, value, wrap))
    print(engine, "visits", len(values), "wraps", sum(w for _, w in values))
    for i, (value, wrap) in enumerate(values[:16]):
        print(i, f"{value:04b}", wrap)


if __name__ == "__main__":
    main()
