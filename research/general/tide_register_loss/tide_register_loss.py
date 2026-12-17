"""A stationary receiver under repeated writes and whole-packet erasure.

Use '-' for no write, '0' for idle, and '1' for request. The supplied
string or an external source drives writes to sites 33 through 40.
No autonomy claim is made for this sender.
"""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.tide_register.tide_register import PORT, expanded, step_set
from research.general.tide_watch.tide_watch import LIVE, TONE, alarm, board, driven

IDLE = 213
REQUEST = 212
WIDTHS = (
    35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 34, 34, 34, 34, 34, 34, 34, 34,
    34, 33, 32, 32, 32, 32, 32, 31, 31, 31, 31, 30, 30, 30, 29, 29, 29, 29,
    29, 28, 28, 28, 27, 27, 27, 27, 27, 27, 26, 25, 25, 25, 25, 24, 24, 24,
    24, 24, 24, 23, 23, 22, 21, 20, 20, 20, 20, 20, 20, 20, 20, 20, 19, 18,
    18, 17, 16, 15, 14, 14, 14, 13, 12, 12, 11, 10, 10, 10, 9, 8, 8, 8,
    8, 7, 7, 6, 6, 6, 5, 4, 3, 3, 2, 1,
)


def visit(n):
    return 385+22*n


def code(b):
    return {"0": IDLE, "1": REQUEST}[b]


def advance_packet(z, symbol):
    return (z % 2**27) | (symbol << 27)


def certificate():
    """Regenerate the reduced prefix sets with either eastern bit."""
    low = next(iter(expanded()[11])) % 2**27
    pending = {advance_packet(low, REQUEST)}
    for j, width in enumerate(WIDTHS):
        w = 1 << width
        pending = {z % w for z in pending}
        if j and j % 22 == 0:
            pending |= {advance_packet(z, b) % w for z in pending for b in (IDLE, REQUEST)}
        target = 1 if j == 101 else int(TONE[(11+j) % 22])
        if any(z & 1 != target for z in pending):
            raise AssertionError(("unexpected output", j, pending))
        yield width, pending
        pending = step_set(11+j, pending, width)


def replay(wire, backend="auto", *, noise=False):
    """Compile the external writes to flips and cross-check raw Rule 30."""
    if any(b not in "-01" for b in wire):
        raise ValueError("expected a string of '-', '0' and '1'")
    z = LIVE
    changes = []
    before = []
    times = {}
    for t in range(visit(len(wire))):
        if t >= visit(0) and t % 22 == 11:
            b = wire[(t-385)//22]
            raw = z >> 27 & 255
            times[t] = raw
            before.append(f"{raw:08b}"[::-1])
            if b != "-":
                delta = raw ^ code(b)
                changes.extend((t, PORT+j) for j in range(8) if delta >> j & 1)
                z ^= delta << 27
        if noise and t > 374 and t % 17 == 0:
            changes.append((t, 42))
            z ^= 1 << 36
        z = driven(z, t)
    target = visit(wire.index("1"))+101 if "1" in wire else None
    end = visit(len(wire))+110
    windows = [(t, 6, 1) for t in range(end+1)]
    windows.extend((t, PORT, 8) for t in times)
    windows.sort()
    name, raw = sample(board(1), windows, backend, flips=changes)
    observed = "".join(v for v in raw if len(v) == 1)
    if before != [v for v in raw if len(v) == 8]:
        raise AssertionError("packed and raw contact words disagree")
    mismatch = next((j for j, v in enumerate(observed) if v != TONE[j % 22]), None)
    if (alarm(observed), mismatch) != (target, target):
        raise AssertionError((wire, target, alarm(observed), mismatch))
    return name, target, changes


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--wire", default="-"*19+"111111")
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--noise", action="store_true")
    args = cli.parse_args()
    print("prefix states", sum(len(s) for w, s in certificate()))
    name, target, changes = replay(args.wire, args.backend, noise=args.noise)
    print(name, "wire", args.wire, "first mark", target, "flips", len(changes))
    print("first four flips", changes[:4])
