"""Exact cursor histories and self-contained frames for the five-rule Bobbin FIFO."""
from itertools import count
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.recover.forward_loom_bobbin_recover import code
from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import ROUTES

PUSH = tuple(map(int, ROUTES["push"][0]))
POP = tuple(map(int, ROUTES["pop"][0]))


def mass(w):
    """Number of highs produced on one sweep, at every entering cursor."""
    return len(w) + w.count(4) - w.count(3)


def digits(m):
    return next(k for k in count() if 5**k > m)


def drop(w):
    """Seek a strict mass drop. Never restart a growth path on a tie."""
    m = mass(w)
    if m == 0:
        raise ValueError("no productive high")
    first = (-1-send(0, w).ones[0]) % 5
    k = digits(m)
    path = []
    for q in ((first,)+PUSH*k)[:36*k]:
        children = [send(i, w).ones for i in range(5)]
        values = list(map(mass, children))
        assert sum(values) == 5*m
        if min(values) < m:
            i = values.index(min(values))
            return tuple(path), w, i
        path.append(q)
        w = children[q]
    raise AssertionError("the growth path should already have broken a tie")


def erase(w):
    """History with no surviving high."""
    path = []
    while mass(w):
        before, w, q = drop(w)
        path.extend(before+(q,))
        w = send(q, w).ones
    return tuple(path)+(0,)


def normalize(w):
    """History leaving one 4, descended from the original word."""
    if not mass(w):
        raise ValueError("no productive high")
    path = []
    while w != (4,):
        before, v, i = drop(w)
        path.extend(before)
        m = mass(v)
        w = send(i, v).ones
        if mass(w):
            path.append(i)
            continue
        # Replace an all-3 output by an all-4 output.
        q = (i+1) % 5
        path.append(q)
        w = send(q, v).ones
        assert w == (4,)*m
        if m == 1:
            break
        t = POP if m % 5 == 0 else (0, (3-m) % 5)
        path.extend(t)
        w = drive(t, w)[1]
        assert 0 < mass(w) < m
    return tuple(path)


def period(w, exponent):
    """One path of exact orbit size 5**exponent."""
    if exponent < 1 or not mass(w):
        raise ValueError("expected a productive word and a positive exponent")
    u = w * 5**(exponent-1)
    path = normalize(u)+(0, 0)
    for index, q in enumerate(path):
        j, u = send(q, u)
        if j != q:
            return path[:index+1]
    raise AssertionError("the section at 4 must move the two-symbol continuation")


class Frame(NamedTuple):
    left: tuple[int, ...]
    data: tuple[int, ...]
    right: tuple[int, ...]
    history: tuple[int, ...]

    @property
    def word(self):
        return self.left+self.data+self.right


def frame(p, w, d, n=None):
    """Surround w by controllers returning the cursor to p on every sweep.

    The two controllers disappear. Concatenating frames with equal duration
    and p leaves one high at its programmed phase per frame.
    """
    if p not in range(5) or d not in range(5):
        raise ValueError("expected residues modulo five")
    path = normalize(w)
    if n is None:
        n = len(path)+3
    if n < len(path)+3:
        raise ValueError("insufficient padding")
    path += (0, 4)+(0,)*(n-len(path)-3)+(d,)
    exits, child = drive(path, w)
    assert child == (d,)
    return Frame(code((p,)*n, path, ()), w, code(exits, (p,)*n, ()), path)


def amplify(p, w, exponent):
    """Output 5**exponent consecutive 4s from each original copy of w."""
    if p not in range(5) or exponent < 0:
        raise ValueError("expected a residue and a nonnegative exponent")
    path = normalize(w)+PUSH*exponent
    exits, child = drive(path, w)
    assert child == (4,)*5**exponent
    return Frame(code((p,)*len(path), path, ()), w,
                 code(exits, (p,)*len(path), ()), path)
