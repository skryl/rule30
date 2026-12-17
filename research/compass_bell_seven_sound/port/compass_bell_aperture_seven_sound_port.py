"""Unrestricted waiting at a five-input, period-13 Rule 30 receiver.

Use a finite patch giving exactly k quiet trials before the break request,
or --remote to test a one-bit difference out at the requested period.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL, SLAB
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step


def slab(n):
    """Exactly n copies of the 533-site period, starting at site 1."""
    if n < 0:
        raise ValueError("negative period count")
    return SLAB * (((1 << (533*n))-1)//((1 << 533)-1))


def pair(m):
    """Two finite eastern words. Their bit zero denotes site 1."""
    if m < 0:
        raise ValueError("negative period index")
    x = slab(m+1) | (36 << (533*(m+1)))
    return x, x ^ (1 << (533*m+18))


def load(x, ticks):
    """Include enough stationary western substrate for every observation."""
    if min(x, ticks) < 0:
        raise ValueError("negative patch or duration")
    n = (ticks+3)//533+1
    return slab(n) | (x << (533*n)), 533*n-1


def at_date(k):
    """Generate the finite Word atDate from a 13-tick restart and a cut."""
    if k < 0:
        raise ValueError("negative number of quiet trials")
    m = (k+124)//129
    age = 13*(4+129*m-k)
    row, origin = load(pair(m)[1], age)
    for _ in range(age):
        row = step(row)
    return (row >> (origin+1)) & ((1 << (25+13*k))-1)


def permits(z):
    """Read sites 4 through 8 in increasing order of significance."""
    return bool((z & 1) and ((z & 6) or not (z & 24)))


class Result(NamedTuple):
    ignored: int
    request: int | None
    operand: int | None
    first_0010: int | None
    first_loss: int | None


def replay(x, ticks, edit=None):
    """Follow one packed light cone. If given, edit one quiet trial on a copy."""
    row, origin = load(x, ticks)
    if edit is not None and (edit < 0 or 17+13*edit > ticks):
        raise ValueError("diagnostic outside replay")
    previous = [None]*13
    request = operand = None
    count = 0
    for t in range(ticks+1):
        if t >= 17 and t % 13 == 4:
            front = (row >> (origin+1)) & 7
            if front != 3:
                raise AssertionError(("entrance not restored", t, front))
            if count == edit:
                z = (row >> (origin+4)) & 31
                if not permits(z):
                    raise ValueError("only edit a quiet trial")
                row ^= 1 << (origin+4)
            z = (row >> (origin+4)) & 31
            if permits(z):
                count += 1
            else:
                request, operand = t, z
        face = (row >> (origin-3)) & 15
        saved = previous[t % 13]
        if face != NORMAL[t % 13]:
            if face != BREAK or t < 13 or saved == face >> 3:
                raise AssertionError(("not a first phase loss", t, face, saved))
            if request != t-8:
                raise AssertionError(("wrong arrival", request, t))
            return Result(count, request, operand, t, t)
        previous[t % 13] = face >> 3
        row = step(row)
    return Result(count, request, operand, None, None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("--remote", action="store_true", help="use a one-bit pair at period k")
    parser.add_argument("--edit", type=int, help="flip site 4 on this zero-based quiet trial")
    args = parser.parse_args()
    if args.remote:
        silent, positive = pair(args.k)
        last = 77+1677*args.k
        print("only differing site", (silent ^ positive).bit_length())
        print("through tick", last)
        print("control", replay(silent, last, args.edit))
        print("positive", replay(positive, last, args.edit))
    else:
        last = 25+13*args.k
        print("through tick", last)
        print(replay(at_date(args.k), last, args.edit))
