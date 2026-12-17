"""Binary Queue with a literal program bit and two literal data bits.

An independent fixed-face monitor runs on a packed Rule 30 cone. The moving
clock is useful for checking contacts on the ordinary orbit.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.duo.compass_bell_aperture_seven_sound_duo import moving, Result
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, permits, step
from research.watch_head_canal.overview.watch_head_canal import SAFE


def payload(bits):
    """Use p,a,b at sites 43,40,38. Eastern bit zero is site 1."""
    if len(bits) != 3 or set(bits) - set("01"):
        raise ValueError("expected three binary digits pab")
    p, a, b = map(int, bits)
    return 0xA81D3C8F269C ^ (p << 42) ^ (a << 39) ^ (b << 37)


def age(i, w):
    return (5 + 2*sum((1+int(b)) << k for k, b in enumerate(w))) << i


def tap(x, k):
    return (x ^ moving(x, 2 << k)).bit_length()


class Contact(NamedTuple):
    index: int
    tape: str
    tick: int
    site: int
    bit: int


def contacts(bits, limit=5):
    """Follow the raw program and moving contacts from the unedited patch."""
    if not 0 <= limit <= 10:
        raise ValueError("display at most ten launches")
    x = payload(bits)
    w = str((x >> 39) & 1) + str((x >> 37) & 1)
    e = age(0, w)
    out = []
    for i in range(limit):
        t = 2*(age(i, w)-e)
        y = moving(x, t)
        table = f"{y >> 42:06b}"[::-1]
        if table != bits[0]+"10101":
            raise AssertionError("changed program")
        rule = (table[0], table[1], table[2:4], "", table[4:])[i % 5]
        r = tap(x, i+1)
        if r == 0:
            raise AssertionError("tap outside finite eastern word")
        out.append(Contact(i, w, t, r+t, (y >> (r-1)) & 1))
        if not w:
            break
        w = w[1:] + (rule if w[0] == "1" else "")
    return tuple(out)


def gap(bits, event):
    """An independent witness of a discrepancy strictly between taps."""
    x = payload(bits)
    i, t = event.index, event.tick
    n = t//2
    e = age(0, bits[1:])
    y = moving(x, t) ^ (1 << (event.site-t-1))
    for rank in range(i, i*6 + e.bit_length()+2):
        if rank > 12:
            break
        upper, lower = tap(x, rank), tap(x, rank+1)
        if (y ^ moving(x, 2*n)).bit_length() == upper:
            n += 1 << rank
        point = (y ^ moving(x, 2*n)).bit_length()
        if lower < point < upper and not (e+n) % (1 << i):
            return rank, n, upper, point, lower
    raise ValueError("no eastern gap found within the search range")


def monitor(x, edit=None, horizon=1000):
    """Sample every tick. Optionally invert one cell at (tick, absolute site)."""
    if edit is not None and not (0 <= edit[0] <= horizon and edit[1] > 0):
        raise ValueError("need an eastern edit inside the replay")
    row, origin = load(x, horizon)
    count = 0
    operand = lock = trigger = None
    for t in range(horizon+1):
        if edit is not None and edit[0] == t:
            row ^= 1 << (origin+edit[1])
        east = row >> (origin+1)
        if lock is None and t % 13 == 0 and east % 2048 in SAFE:
            lock = t
        if t >= 17 and t % 13 == 4:
            if east % 8 != 3:
                raise AssertionError(("bad entrance", t))
            z = (east >> 3) & 31
            if permits(z):
                count += 1
            else:
                operand, trigger = z, t
        face = (row >> (origin-3)) & 15
        if face != NORMAL[t % 13]:
            if face != BREAK or trigger != t-8:
                raise AssertionError(("unexpected departure", t, face))
            return Result(count, operand, t, lock)
        row = step(row)
    return Result(count, operand, None, lock)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pab", help="program bit followed by two data bits")
    parser.add_argument("--edit", type=int, nargs=2, metavar=("TICK", "SITE"))
    parser.add_argument("--horizon", type=int, default=1000)
    args = parser.parse_args()
    seed = payload(args.pab)
    print("seed", hex(seed))
    for event in contacts(args.pab):
        print("unmodified", event)
    print("edit", args.edit, "horizon", args.horizon)
    print(monitor(seed, args.edit, args.horizon))
