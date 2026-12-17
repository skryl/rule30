"""Moving NOR commands after a delayed, physically computed two-input gate.

The fixed detector receives the final signal from an installed program.
A separate three-input replay changes a single stored operand at tick zero.
That variant certifies the selected raw gate visits only.
"""
from functools import lru_cache
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet_anchor_wave.double_relay_bobbin_track_quiet_anchor_wave import Fork, TWO, depth, seed
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.watch.ray.watch_ray import BLOCK, FINISH, commands, inverse, left_cone, outward, unit, wire


def level(m):
    if m < 0:
        raise ValueError("negative gate budget")
    return (1 << (2*m+2))-4


def evaluate(word, q):
    for c in word:
        q = 1-(c | q)
    return q


@lru_cache(maxsize=8)
def common(k, word):
    """The western half depends on the program and depth alone."""
    if any(c not in (0, 1) for c in word):
        raise ValueError("expected bits")
    n = depth(k)
    f = Fork(2, n, len(word))
    margin = f.due+65
    size = margin+f.east(0)
    wall = left_cone(commands(f.blocks-2, ""), size)
    terminal = (outward(BLOCK, 12)*f.blocks+wall)[:size]
    program = tuple((bytes([c]), b"\1") for c in word)+unit(0, 0, FINISH)
    cable = inverse(program, terminal)
    left = wire(((0, 1), (1, 1))*(n//2), cable)
    return Row(left[::-1].translate(bytes.maketrans(b"\0\1", b"01")).decode(), -margin)


def board(k, word, a, b, z=0):
    west = common(k, tuple(word))
    x = seed(k, a, b, z)
    return Row(west.data+format(x, f"0{2*depth(k)+1}b")[::-1], west.start)


class Trace(NamedTuple):
    launch: tuple
    visits: tuple
    final: int
    due: int
    alarm: int | None


def replay(k, word, a, b, z=0, backend="auto", edit=None):
    """An optional edit (stage, operand_flip, carry_flip) uses only raw sites."""
    n = depth(k)
    word = tuple(word)
    f = Fork(2, n, len(word))
    j = f.split
    row = board(k, word, a, b, z)
    requested = [(n+i, j-i-2, 3) for i in range(len(word))]+[(n+len(word), j-len(word), 1)]
    flips = []
    if edit is not None:
        t, r, s = edit
        if not 0 <= t < len(word) or (r, s) not in TWO:
            raise ValueError("invalid gate edit")
        flips = [(n+t, j-t-i) for i, bit in ((1, r), (0, s)) if bit]
    _, observed = sample(row, requested, backend, flips=flips)
    q = (1-a) & b
    visits = []
    for i, c in enumerate(word):
        # sample returns the row just before edits to that tick.
        if observed[i] != f"1{c}{q}":
            raise AssertionError("raw NOR gate failed")
        if edit is not None and i == t:
            c ^= r
            q ^= s
        visits.append((n+i, j-i-1, c, q))
        q = 1-(c | q)
    if observed[-1] != str(q):
        raise AssertionError("wrong result at final moving tip")
    _, alarm = first(row, "01", f.due+64, backend, flips=flips)
    if alarm != (f.due if q else None):
        raise AssertionError("wrong stationary detector")
    return Trace((n, j), tuple(visits), q, f.due, alarm)


def prestored(m, later, a, b, c, z=0, backend="auto"):
    """One parent row, three literal initial-site inputs, no later edits."""
    later = tuple(later)
    if len(later) > m or (a, b) not in TWO or c not in (0, 1):
        raise ValueError("invalid input or insufficient gate budget")
    k = level(m)
    n = depth(k)
    f = Fork(2, n, 1+len(later))
    j = f.split
    parent = board(k, (0,)+later, 0, 0, z)
    pins = j+n-9, j+n-2, j-n-1
    if any(parent[i] for i in pins):
        raise AssertionError("expected blank initial input sites")
    flips = [(0, i) for i, b0 in zip(pins, (a, b, c)) if b0]
    windows = [(n+i, j-i-2, 3) for i in range(1+len(later))]
    windows += [(n+1+len(later), j-1-len(later), 1)]
    _, raw = sample(parent, windows, backend, flips=flips)
    q = (1-a) & b
    for i, bit in enumerate((c,)+later):
        if raw[i] != f"1{bit}{q}":
            raise AssertionError("stored operand or moving carry failed")
        q = 1-(bit | q)
    if raw[-1] != str(q):
        raise AssertionError("wrong final gate")
    return pins, (n, j), raw


if __name__ == "__main__":
    print(replay(5, (0, 0, 0, 0), 0, 1))
    for a, b in TWO:
        for c in (0, 1):
            print(a, b, c, prestored(1, (0,), a, b, c))
