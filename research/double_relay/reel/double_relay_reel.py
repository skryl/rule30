"""Direct Rule 30 replays of the guarded Reel return and the two-cell strip.

All integers on a spatial interval are low bit first. A single left
profile works for all inputs, interventions and run lengths of each mode.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row

SCAN = 7234849
STORE = 8124574
CATCH = (231515177, 231515166)
SWEEP = 49117


def rule(a, b, c):
    return (110 >> (4*a+2*b+c)) & 1


def field(a, b, c):
    if any(i not in (0, 1) for i in (a, b, c)):
        raise ValueError("expected three bits")
    return 64*a + 8*b + c


def update(l, a, b):
    """Two consecutive Rule 110 windows with boundaries l and 0."""
    return rule(l, a, b), rule(a, b, 0)


def _profile(q, width, ticks, prefix, period, seed=0, target=None):
    """Grow the left half backwards until an entire 2*ticks context repeats.

    In outward order the next bit belongs at site -1-width-i. It must
    produce target[-1-i], or its own translated copy if target is absent.
    The command shield permits any one legal eastern continuation.
    """
    x = q | (seed << width)
    mask = (1 << (2*ticks))-1
    bits = [f"{q:0{width}b}"]
    for i in range(prefix+period):
        if i == prefix:
            context = x
        goal = (x >> (width-1)) & 1 if target is None else target[-1-i]
        bit = (evolve(x << 1, ticks) ^ goal) & 1
        x = ((x << 1) | bit) & mask
        bits.append(str(bit))
    if x != context:
        raise AssertionError("left context did not close")
    tail = "".join(bits)
    k = width+prefix
    while k and tail[k-1] == tail[k+period-1]:
        k -= 1
    return tail[:k][::-1], tail[k:k+period]


@lru_cache(maxsize=3)
def profile(kind):
    """Return the finite west patch and the outward left period."""
    if kind == "sweep":
        return _profile(SWEEP, 16, 10, 22, 627)
    if kind == "store":
        target = strip(0, 0)
        return _profile(STORE, 24, 15, 665, 627, target=target)
    if kind == "catch":
        return _profile(CATCH[1], 29, 21, 3449, 99492, seed=137)
    raise ValueError("unknown strip kind")


def strip(a, b, l=None, right="0"):
    """A direct two-cell strip, or a first store with independent left input l."""
    if l is None:
        patch, left = profile("sweep")
        initial = field(a, b, 0)
    else:
        patch, left = profile("store")
        initial = field(l, a, b)
    return Row(patch + f"{initial:07b}"[::-1], -len(patch), left, right)


def catcher(a, right="0"):
    patch, left = profile("catch")
    return Row(patch + f"{128+field(a, 1, 1):08b}"[::-1], -len(patch), left, right)


def _window(row, lo, hi):
    return int("".join(str(row[j]) for j in range(hi, lo-1, -1)), 2)


def _check(count, edit):
    if count < 1 or (edit is not None and not 0 <= edit < count):
        raise ValueError("need a positive count and an edit inside the run")


@dataclass(frozen=True)
class Sweep:
    tick: int
    origin: int
    pair: tuple[int, int]
    contacts: tuple[int, int]
    result: tuple[int, int]


def sweep(row, count, *, store=False, edit=None, mask=(1, 0)):
    """Read all visits on the same orbit. An optional comparison flips
    one or both internal contacts during the chosen visit only.
    """
    _check(count, edit)
    if len(mask) != 2 or any(i not in (0, 1) for i in mask):
        raise ValueError("expected a two-bit mask")
    lo = -16*count - (24 if store else 0)
    hi = 6 + 4*count + (6 if store else 0)
    x = _window(row, lo, hi)
    t = j = 0
    if store:
        t, j = 15, -9
        if (x >> (-lo-24)) & ((1 << 24)-1) != STORE:
            raise AssertionError("missing initial store")
        x = evolve(x, t)
    for k in range(count):
        i = j-lo-t
        if (x >> (i-16)) & 65535 != SWEEP:
            raise AssertionError(f"missing sweep command at {t}")
        a, b = (x >> (i+6)) & 1, (x >> (i+3)) & 1
        if (x >> i) & 127 != field(a, b, 0):
            raise AssertionError(f"invalid input station at {t}")
        x = evolve(x, 5)
        if edit == k and mask[0]:
            x ^= 1 << (i-2)
        u = (x >> (i-2)) & 1
        x = evolve(x, 4)
        if edit == k and mask[1]:
            x ^= 1 << (i-13)
        v = (x >> (i-13)) & 1
        x = evolve(x, 1)
        z = (x >> (i-16)) & 127
        if z != field(u ^ 1, v ^ 1, 0):
            raise AssertionError(f"failed to store both contacts at {t+10}")
        yield Sweep(t, j, (a, b), (u, v), (z >> 6, (z >> 3) & 1))
        t, j = t+10, j-6


@dataclass(frozen=True)
class Catch:
    tick: int
    origin: int
    high: int
    emitted: int
    ninth: int
    result: int


def catches(row, count, edit=None):
    """Follow the retimed pulse, optionally reversing the emission once."""
    _check(count, edit)
    lo = -29*count
    x = _window(row, lo, 7+13*count)
    for k in range(count):
        i = -lo-29*k
        if (x >> (i-29)) & ((1 << 29)-1) != CATCH[1]:
            raise AssertionError(f"missing catch command on visit {k}")
        high = (x >> (i+6)) & 1
        if (x >> i) & 255 != 137+64*high:
            raise AssertionError(f"invalid catch station on visit {k}")
        x = evolve(x, 11)
        if k == edit:
            x ^= 1 << (i-12)
        emitted = (x >> (i-12)) & 1
        x = evolve(x, 4)
        ninth = (x >> (i-16)) & 1
        x = evolve(x, 6)
        result = (x >> (i-29)) & 255
        if ninth != emitted or result != 137+64*(1-emitted):
            raise AssertionError(f"lost contact on visit {k}")
        yield Catch(21*k, -8*k, high, emitted, ninth, (result >> 6) & 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="A for catch, AB for sweep or LAB for store then sweep")
    parser.add_argument("-n", type=int, default=5)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--mask", choices=("00", "01", "10", "11"), default="10")
    args = parser.parse_args()
    if len(args.word) not in (1, 2, 3) or set(args.word)-{"0", "1"}:
        parser.error("expected one, two or three bits")
    p = tuple(map(int, args.word))
    if len(p) == 1:
        visits = catches(catcher(*p), args.n, args.edit)
    else:
        l = p[0] if len(p) == 3 else None
        visits = sweep(strip(*p[-2:], l), args.n, store=l is not None,
                       edit=args.edit, mask=tuple(map(int, args.mask)))
    for visit in visits:
        print(visit)


if __name__ == "__main__":
    main()
