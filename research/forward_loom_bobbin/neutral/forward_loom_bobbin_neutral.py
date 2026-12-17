"""Check moving insertion cuts in Gear and Rotor on the five-rule FIFO.

A phase-preserving payload deposits a word of new residues at each
sweep. See the accompanying theorem for the two restrictions under
which such a payload cannot build an unbounded controller.
"""
from collections import Counter
from functools import cache
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import PUT, send
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES, PLATE
from research.forward_loom_bobbin.rotor.forward_loom_bobbin_rotor import cut
from research.general.rule30.rule30 import binary


def drive(phases, w):
    positions = []
    for p in phases:
        q, w = send(p, w)
        positions.append(q)
    return tuple(positions), w


@cache
def rows():
    table = []
    w = tuple(map(int, PLATE))
    for j, p in enumerate(PHASES):
        table.append(w)
        q, w = send(p, w)
        if q != PHASES[j-1]:
            raise AssertionError("wrong plate phase")
    if w != table[0]:
        raise AssertionError("no Gear cycle")
    return tuple(table)


def clock(bits):
    digits = binary(bits)
    if len(digits) % 2:
        raise ValueError("expected pairs of bits")
    w, x, y, z = rows()
    frames = []
    for i in range(0, len(digits), 2):
        a, b = map(int, digits[i:i+2])
        frames.append((1,)*b+w+(2,)*(1-a+509*b)+z+y+x+(1,)*(a+510*(1-b)))
    return tuple(r for one in frames for r in one)+w+z+y


def rotor():
    pages = [state for _, state in cut()]
    if len(pages) != 8 or pages[0] != pages[-1]:
        raise AssertionError("wrong Rotor return")
    return tuple(s.write for s in pages[:7]), tuple(s.ones for s in pages[:7])


def sweep(p, w):
    """Check the actual local phase condition, including the final cursor."""
    q = p
    children = []
    for r in w:
        if r == 3:
            q = (q+1) % 5
        else:
            if q != p:
                raise ValueError("productive high received a changed phase")
            children.extend((p+d) % 5 for d in PUT[r])
    if q != p:
        raise ValueError("payload changed the outgoing phase")
    return tuple(children)


@cache
def safe(positions):
    """Digits whose descendants need no 3 through this many sweeps."""
    good = set(range(5))
    for p in reversed(positions):
        good = {r for r in (0, 1, 2, 4) if all((p+d) % 5 in good for d in PUT[r])}
    return frozenset(good)


def allowed(p, w):
    """Can some entering phase give every productive high phase p?"""
    for start in range(5):
        q = start
        for r in w:
            if r == 3:
                q = (q+1) % 5
            elif q != p:
                break
        else:
            return True
    return False


def aligned(phases):
    """A lineage may start within a run of 3s crossing its boundary."""
    for r in range(5):
        w = (r,)
        for j, p in enumerate(phases*4):
            if not allowed(p, w):
                break
            if j == len(phases)*3:
                third = w
            w = tuple((p+d) % 5 for c in w for d in PUT[c])
        else:
            if w != third:
                return False
    return True


class Report(NamedTuple):
    cuts: int
    surviving: int
    stationary: int
    longest_motion: int


def inspect(phases, word, gear):
    """Follow every prefix one full period. Its next length is the new cut."""
    n = 10 if gear else 8
    k = len(phases)
    pos = (phases*n)[:n]
    motion = []
    cursor = 0
    live = 0
    stationary = 0
    for j in range(len(word)+1):
        motion.append(cursor)
        options = safe(pos)
        if (gear and (4 in safe(pos[:9]) or len(options) > 1)) or (not gear and options):
            raise AssertionError("unexpected viable insertion")
        live += bool(options)
        if cursor == j:
            if not aligned(pos[:k]):
                raise AssertionError("unsettled lineage at a stationary cut")
            stationary += 1
        if j < len(word):
            _, children = drive(pos[:k], (word[j],))
            cursor += len(children)
            pos, _ = drive(pos, (word[j],))
    if drive(phases, word)[1] != word:
        raise AssertionError("not a returning carrier")
    delays = Counter()
    for j in range(len(motion)):
        v = j
        count = 0
        while motion[v] != v:
            count += 1
            v = motion[v]
            if count > len(word):
                raise AssertionError("nonmonotone cut trajectory")
        delays[count] += 1
    return Report(len(motion), live, stationary, max(delays))


def all_cuts():
    phases, wheel = rotor()
    for name, order, pages in (("Gear", PHASES, rows()), ("Rotor", phases, wheel)):
        for j, w in enumerate(pages):
            yield name, j, inspect(order[j:]+order[:j], w, name == "Gear")


if __name__ == "__main__":
    for name, j, r in all_cuts():
        print(f"{name} {j}: {r.cuts} cuts, {r.surviving} with a candidate, "
              f"{r.stationary} stationary, at most {r.longest_motion} periods of motion")
