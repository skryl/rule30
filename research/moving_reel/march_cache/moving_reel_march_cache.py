"""Replay a hidden bit stored, held and returned on a moving Rule 30 orbit."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# (west trace, arm, constrained east trace) in Drive.Command order.
TRANSFER = ((0x3529f5a, 0x14b5, 0x804001), (0x34b1f5a, 0x14b5, 0x84c001))
STORE = (0x2b12080, 0x74, 0x81c7c)
KEEP = (0x3563e54, 0x87, 0x800023)
SENSE = (0x4ad550, 0x82, 0x201220e)


def field(commands, width, loop=False):
    """Western field in order -1, -2, ... . Never inspects input data."""
    if width < 13 or (loop and not commands):
        raise ValueError("need width >= 13 and a nonempty loop")
    if loop:
        rows = list(commands)
        result = bytearray((rows[0][1] >> i) & 1 for i in reversed(range(13)))
        for _ in range(width-13):
            result.append(rows[0][0] & 1)
            rows = [((a | b) ^ (a >> 1) ^ ((rows[(i+1) % len(rows)][1] >> 12) << 25),
                     ((h << 1) & 8191) | (a & 1), a)
                    for i, (a, h, b) in enumerate(rows)]
        return result
    result = bytearray(bit(251-i) for i in range(width))
    for a, h, b in reversed(commands):
        new = bytearray((h >> i) & 1 for i in reversed(range(13)))
        for i in range(width-13):
            new.append(a & 1)
            a, b = (a | b) ^ (a >> 1) ^ (result[i] << 25), a
        result = new
    return result


def install(k, op, b, rounds, *, loop=False, full=False, east=""):
    if k < 0 or rounds < 0 or b not in (0, 1) or op not in (0, 1) or set(east) - {"0", "1"}:
        raise ValueError("use nonnegative counts and binary values")
    if loop and full:
        raise ValueError("full exterior is for finite programs")
    block = [TRANSFER[op], STORE] + [KEEP]*k + [SENSE]
    n = len(block)*rounds
    width = max(64, 845*n) if full else 39*n+64
    west = field(block if loop else block*rounds, width, loop)
    init = "".join(str(j) for j in west[::-1]) + f"{0x61d | (b << 12):013b}"[::-1]
    left = "".join(str(bit(251-width-j)) for j in range(143))
    return Row(init+east, -width, left, "0")


class Reading(NamedTuple):
    backend: str
    ports: str
    passes: int
    final_site: int


def replay(k, op, b, rounds, backend="auto", *, loop=False, full=False, east="", edit=None):
    """Edit (round, hold) toggles one hidden cell just after sampling it."""
    row = install(k, op, b, rounds, loop=loop, full=full, east=east)
    commands = ([TRANSFER[op], STORE] + [KEEP]*k + [SENSE])*rounds
    n = len(commands)
    flip = None
    if edit is not None:
        r, j = edit
        if not (0 <= r < rounds and 0 <= j <= k):
            raise ValueError("edit outside a stored interval")
        i = r*(k+3)+2+j
        flip = (26*i, (14 if j % 2 else 17)-13*i)
    windows = [(26*i, -13*i-13, 32) for i in range(n+1)]
    windows += [(26*i+t, -13*i-14, 1) for i in range(n) for t in range(26)]
    name, samples = sample(row, sorted(windows), backend, flip=flip)
    visits = [int(s[::-1], 2) for s in samples if len(s) == 32]
    assert "".join(s for s in samples if len(s) == 1) == "".join(
        f"{q:026b}"[::-1] for q, _, _ in commands)
    ports = []
    for i, x in enumerate(visits):
        r, j = divmod(i, k+3)
        arm = commands[i][1] if i < n else (TRANSFER[op][1] if loop else 0x20f)
        assert x & 8191 == arm
        y = x >> 13
        if j == 0:
            assert y & 8191 == 0x61d | (b << 12)
            ports.append(str((y >> 12) & 1))
        elif j == 1:
            b ^= op
            assert y & 8191 == (0x12d2, 0x17d2)[b]
        else:
            assert y == (0x798f7, (0x598f7, 0x7d8f7)[j % 2])[b]
            if edit == (r, j-2):
                b ^= 1
    return Reading(name, "".join(ports), n, 12-13*n)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("wait", type=int)
    parser.add_argument("rounds", type=int)
    parser.add_argument("--bit", type=int, choices=(0, 1), default=0)
    parser.add_argument("--invert", action="store_true")
    parser.add_argument("--loop", action="store_true")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--edit", type=int, nargs=2, metavar=("ROUND", "HOLD"))
    args = parser.parse_args()
    print(replay(args.wait, args.invert, args.bit, args.rounds, loop=args.loop, full=args.full,
                 edit=tuple(args.edit) if args.edit else None))
