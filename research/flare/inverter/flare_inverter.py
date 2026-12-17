"""A physical inverter on the earlier Veil singleton contact.

The two public coordinates are common. The western support still depends
on the preceding histories, which differ across the two source tapes.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass.tally.compass_tally import Board, evolve
from research.flare.first.flare_first import bit, step
from research.flare.pin.flare_pin import KEY, place
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def past(z, t):
    """Time columns on the contact ray and its eastern neighbor, excluding t."""
    a = bytearray((t+7)//8)
    b = bytearray((t+7)//8)
    for j in range(t):
        a[j//8] |= (z & 1) << (j % 8)
        b[j//8] |= ((z >> 1) & 1) << (j % 8)
        z = step(z)
    return int.from_bytes(a, "little"), int.from_bytes(b, "little")


def back(v, w, target, t):
    """Invert one moving column. The terminal value is given at tick t."""
    level = v | w
    for i in range((t-1).bit_length() if t else 0):
        level ^= level >> (1 << i)
    return level ^ ((1 << t)-1 if target else 0)


def location(t):
    return place(t+1)+1


def build(z, t):
    if z < 0 or t < 0:
        raise ValueError("expected nonnegative packed data and tick")
    a = location(t)
    start = a-t
    v, w = past(z, t)
    v, w = back(v, w, 0, t), v
    r, v = back(v, w, 1, t), v
    # The two inner columns end in 10, left to right.
    extra = str(((r & 1) if t else 1))+str(v & 1)
    v, w = r | (1 << t), v
    n = t+1
    western = bytearray()

    @lru_cache(maxsize=143)
    def clock(p):
        s = "".join(str(bit(p+40*u)) for u in range(143))
        return int((s*((n+142)//143))[:n][::-1], 2)

    for d in range(1, 31*n+10):
        dest = int(KEY[9-d]) if d <= 9 else bit(92-d)
        v, w = back(v, w, dest, n), v
        western.append(48+(v & 1))
        j = start-2-d
        # Earlier columns are forced when two entire histories already
        # coincide with the pure western clock, at its correct phase.
        if d >= 11 and v == clock((38+j) % 143) and w == clock((39+j) % 143):
            break
    left = "".join(str(bit(38+j-1-i)) for i in range(143))
    return Row(western[::-1].decode("ascii")+extra+f"{z:b}"[::-1], j, left)


@dataclass(frozen=True)
class Report:
    tick: int
    site: int
    raw: int
    inverted: int
    support_start: int
    through: int
    first_pair: int | None
    flipped: int | None
    backend: str


def inspect(x, z, t, backend="auto", *, scan=True):
    """Check original contact, its complement and the intervention."""
    a = location(t)
    w = f"{z:b}"[::-1]
    name, (initial, before, after) = sample(x, [(0, a-t, len(w)), (t, a-2, 3),
                                               (t+1, a-10, 10)], backend)
    high = evolve(z, t) & 1
    if initial != w or before != "10"+str(high) or after != KEY+str(1-high):
        raise AssertionError(("aperture", initial, before, after))
    _, (changed,) = sample(x, [(t+1, a-10, 10)], name, flip=(t, a))
    if changed != KEY+str(high):
        raise AssertionError("contact intervention did not change only the receiver bit")
    through = t+2*a-4
    normal = flipped = None
    if scan:
        _, normal = first(x, "00", through, name, site=2, vertical=True)
        _, flipped = first(x, "00", through, name, site=2, vertical=True, flip=(t, a))
        if (normal, flipped) != ((None, through) if high else (through, None)):
            raise AssertionError(("inverter", normal, flipped))
    return Report(t, a, high, 1-high, x.start, through, normal, flipped, name)


TICK = 97120
RAY = 39


def source(raw):
    """Two Veil load phases on the one-zero Chime header. Length is given."""
    if raw not in ("01", "10"):
        raise ValueError("expected one of the two tapes 01 and 10")
    q = Board(0, "0")
    seed = 16 if raw == "01" else 18
    z = evolve(int(q.header[::-1], 2) << RAY, 1+seed*q.P)
    if q.P != 32 or q.distance(10) != RAY:
        raise AssertionError("incorrect board")
    # Both tape letters must be independently present on their input rays.
    data = ""
    for j in range(2):
        period = 4*8**j
        offset = period-37 % period
        data += str(evolve(z >> (RAY-q.distance(3*j+1)), q.P*offset) & 1)
    if data != raw:
        raise AssertionError("mask initialization mismatch")
    return z


def replay(x, raw, backend="auto", *, contact_site=None):
    """Perform the adaptive head and mask visits in the installed full row."""
    q = Board(0, "0")
    delta = (location(TICK) if contact_site is None else contact_site)-TICK+RAY
    visits = []

    def read(k, u):
        site = delta+q.P*u-q.distance(3*k+1)
        _, (b,) = sample(x, [(q.P*u, site, 1)], backend)
        visits.append((q.P*u, site, b))
        return int(b)

    t = 18
    extent = 2
    queue = raw
    for k in range(4):
        at = t+8**k
        b = read(k, at)
        if str(b) != queue[0]:
            raise AssertionError(("wrong head", queue, k, b))
        if k == 3:
            if len(queue) != 1 or q.P*at != TICK or b != int(raw == "01"):
                raise AssertionError("incorrect singleton")
            break
        append = ("01" if k % 2 else "00") if b else ""
        queue = queue[1:]+append
        cost = 0
        if append:
            key = 4*8**(extent+len(append)-1)-37
            for i, digit in enumerate(append):
                mask = read(extent+i, key)
                cost += (6 if mask == int(digit) else 4)*8**i
        t += (3 if (t//(8**k)) % 8 == 4 else 1)*8**k+8**extent*cost
        extent += len(append)
    return visits


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--full", action="store_true",
                     help="also scan every tick through 6,313,280, twice per installation")
    args = cli.parse_args()
    previous = None
    for raw in ("01", "10"):
        z = source(raw)
        x = build(z, TICK)
        print(raw, replay(x, raw, args.backend), flush=True)
        print(inspect(x, z, TICK, args.backend, scan=args.full), flush=True)
        if previous is not None:
            if previous.start != x.start or len(previous.data) != len(x.data):
                raise AssertionError("different strip extents")
            western = location(TICK)-TICK-x.start
            print("different western bits", sum(a != b for a, b in
                  zip(previous.data[:western], x.data[:western])))
        previous = x
    if not args.full:
        print("Checked both ports only. Use --full for the detector scans.")


if __name__ == "__main__":
    main()
