"""A growing Queue and one stationary period-13 break over any distance."""
from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, permits
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE, verify_safe
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk
from research.watch_head_canal.prime_wire.watch_head_canal_prime_wire import IDLE, PRIME, REQUEST

POSITIVE = 0x1F5CBA9268729C
NEGATIVE = POSITIVE ^ (1 << 48)
TAPS = (49, 47, 46, 40, 38)
DATES = (0, 18, 118, 254)
SITES = ((49,), (65,), (164, 158), (294, 292))
ALL = tuple("".join(v) for v in product("01", repeat=6))


class Result(NamedTuple):
    assigned: str
    edits: tuple[tuple[int, int], ...]
    first_loss: int | None
    lock: int | None


def raw():
    """Verify the first four genuine launches and the start of the fifth."""
    for x in (POSITIVE, NEGATIVE):
        assert x >> 50 == 7 == walk(x, 2) >> 50
        assert (x ^ walk(x, 4)).bit_length() == 49
    assert tuple((POSITIVE ^ walk(POSITIVE, 2 << j)).bit_length() for j in range(1, 6)) == TAPS
    tape = "1"
    for k, (t, sites) in enumerate(zip(DATES, SITES, strict=True)):
        assert tape == "1"*(k//2+1)
        assert t == 2*(age(k, tape)-age(0, "1"))
        assert tuple(t+j for j in TAPS[k:k+len(tape)]) == sites
        y = walk(POSITIVE, t)
        assert "".join(str(y >> (j-1-t) & 1) for j in sites) == tape
        tape = tape[1:] + ("1", "11")[k % 2]
    assert tape == "111" and 2*(age(4, tape)-age(0, "1")) == 1038


def replay(n, a="1", *, tests=None, pin=None, east=None):
    """Ordinary light cone with five optional assignments after time zero.

    The input a changes site 49 at tick zero. The five test sites are
    written only if tests is specified. The readout always checks all
    ticks. A certified lock controls the infinite remainder. Optional
    pin overrides site 6 at contact on positive station distances.
    A separate diagnostic callback east(t) sets the upper tail at
    sender+521 and above from t=1038 on.
    """
    if n < 0 or a not in ("0", "1") or tests is not None and a+tests not in ALL:
        raise ValueError("expected nonnegative distance, one input bit and five optional assignments")
    if pin not in (None, 0, 1) or pin is not None and (not n or east is not None):
        raise ValueError("pin 0 or 1 requires a positive distance and a natural tail")
    contact = 1421 + 129*n
    end = max(1547, contact+39)
    row, sender = load(POSITIVE if a == "1" else NEGATIVE, end + 41*n)
    origin = sender - 41*n
    edits = []
    assigned = a
    saved = [None]*13
    lock = None
    override = False
    for t in range(end + 1):
        if t in DATES[1:]:
            for j in SITES[DATES.index(t)]:
                old = row >> (sender+j) & 1
                new = old if tests is None else int(tests[len(assigned)-1])
                if old != new:
                    row ^= 1 << (sender+j)
                    edits.append((t, j))
                assigned += str(new)
        if east is not None and t >= 1038:
            hi = east(t)
            if hi < 0:
                raise ValueError("tail must be nonnegative")
            row = (row & ((1 << (sender+521))-1)) | hi << (sender+521)
        if (not override and t >= 254 and t % 13 == 0 and lock is None
                and (t < 1441 or assigned != "111111")):
            if row >> (sender+1) & 2047 in SAFE:
                lock = t
        if not override and (t < 1441 or assigned != "111111"):
            assert row >> sender & 3 != 2
        if t == 1441 and assigned == "111111":
            assert row >> (sender+1) & 65535 == PACKET
        p = (t+n) % 13
        panel = row >> (origin+4) & 31
        if n and p == 4 and t < contact:
            assert panel == IDLE
        if t == contact:
            assert permits(panel) and ((panel >> 2 & 1) == int(assigned != "111111"))
            if n:
                assert panel == (PRIME if assigned == "111111" else IDLE)
            if pin is not None and pin != panel >> 2 & 1:
                row ^= 1 << (origin+6)
                override = True
                lock = None
        if override and p == 0 and lock is None and row >> (origin+1) & 2047 in SAFE:
            lock = t
        if t == contact+13 and n and not override:
            assert panel == (REQUEST if assigned == "111111" else IDLE)
        face = row >> (origin-3) & 15
        loss = t >= 13 and saved[p] != face >> 3
        low3 = t >= 2 and saved[(p-2) % 13] == saved[(p-1) % 13] == (face >> 3) == 0
        low2 = t >= 9 and saved[(p-9) % 13] == (face >> 3) == 0
        assert low2 == low3 == loss
        if loss or face == BREAK or face != NORMAL[p]:
            if not loss or face != BREAK or lock is not None:
                raise AssertionError(("unexpected break", t, assigned))
            return Result(assigned, tuple(edits), t, None)
        saved[p] = face >> 3
        row = step(row)
    if lock is None:
        raise AssertionError(("no lock", assigned))
    return Result(assigned, tuple(edits), None, lock)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stations", type=int, nargs="?", default=1)
    parser.add_argument("--all", action="store_true", help="replay all 64 schedules")
    args = parser.parse_args()
    raw()
    verify_safe()
    print("Sender site", 41*args.stations, "initial patches", hex(POSITIVE), hex(NEGATIVE))
    print("Unedited positive", replay(args.stations))
    print("Unedited negative", replay(args.stations, "0"))
    if args.all:
        for bits in ALL:
            print(replay(args.stations, bits[0], tests=bits[1:]))
