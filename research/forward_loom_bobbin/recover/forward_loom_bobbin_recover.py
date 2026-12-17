"""A uniform Bobbin compiler and a polynomial-size reset suffix.

The running FIFO needs no external phases. The histories describe
the future boundary of the prefix that must be erased.
"""
from functools import cache

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import control, delay, encode, guard
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import key
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


@cache
def odd_timer(n, k):
    """Deliver k shift digits after exactly 2n+1 sweeps at four."""
    if n == 0:
        return (3,)*4+(0,)*k+(3,)
    j = n//2
    return delay(j, odd_timer(n-1-j, k))


def sides(s, t):
    """Two timing words, for use on either side of a passive payload."""
    if len(s) != len(t) or len(s) < 2:
        raise ValueError("expected two histories of the same length, at least two")
    n = len(s)-2
    timer = odd_timer if n % 2 else guard
    return control(s)+timer(n//2, 2), timer(n//2, 3)+control(t, True)


def code(s, t, target):
    """Uniform upper bound of 60 ceil(n/2)^3 plus five per target digit."""
    if len(s) != len(t):
        raise ValueError("phase histories must have equal length")
    if not s:
        return target
    if len(s) == 1:
        payload = tuple(map(int, key(4, 4, target)))
        return control(s)+payload+control(t, True)
    left, right = sides(s, t)
    return left+encode(len(s)-2, target)+right


def time(w):
    return 24*len(w)**2+10*len(w)+2


def erase(p, w):
    """Choose an erasing history, with the first phase fixed.

    Prefer a strict decrease in the next normalized length. If all
    five rotations tie, rotate the leading digit to four and keep
    choosing phase four until a strict decrease becomes possible.
    This follows the expansion argument of Suffix.shrink.
    """
    limit = time(w)
    path = [p]
    w = send(p, w).ones
    tied = False
    while w:
        z = send(0, w).ones
        if not z:
            path.append(4)
            break
        # A 4 creates two letters and a 3 none. All others create one.
        sizes = [z.count((4-d) % 5)-z.count((3-d) % 5) for d in range(5)]
        if min(sizes) < 0:
            q = sizes.index(min(sizes))
            tied = False
        else:
            q = 4 if tied else (4-z[0]) % 5
            tied = True
        path.append(q)
        w = tuple((q+r) % 5 for r in z)
    if len(path) > limit:
        raise AssertionError("exceeded the polynomial erasure bound")
    return tuple(path)


def suffix(path, w, target):
    """Append the result to w to reach target after len(path) sweeps."""
    if not path:
        raise ValueError("expected a nonempty erasing history")
    phases, remaining = drive(path, w)
    if remaining:
        raise ValueError("given history leaves descendants of the prefix")
    q, word = target
    return code(phases, path[1:]+(q,), word)


def reset(p, w, target, sweeps=None):
    """Return the sweep count and the complete appended controller."""
    path = erase(p, w)
    if sweeps is not None:
        if sweeps < len(path):
            raise ValueError("chosen erasure requires more sweeps")
        path += (4,)*(sweeps-len(path))
    return len(path), suffix(path, w, target)
