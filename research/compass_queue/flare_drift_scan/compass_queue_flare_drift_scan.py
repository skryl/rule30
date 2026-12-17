"""Scan the physical stations on one autonomous Flare orbit.

The site-2 alarm is checked every tick. The separate tape decoder uses
only the width and a set of raw pins on the current row.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end, natural
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("0", "01"))
LEFT = "".join(bit(63-i) for i in range(143))
RIGHT = "".join(bit(64+i) for i in range(143))
FILL = RIGHT*4


def tape(m, mark=None):
    if natural(m) < (0 if mark is None else natural(mark)):
        raise ValueError("mark must be in the range 0 through m")
    return "".join("11" if j == mark else "01" for j in range(m+1))


def install(word):
    """Copy each first bit into a separate inverting slot."""
    if not binary(word) or len(word) % 2 or "0" in word[1::2]:
        raise ValueError("expected one or more pairs of the form b1")
    m = len(word)//2-1
    patch = "".join(str(1-int(b))+FILL[1:] for b in word[::2])
    return Row(patch, 26+286*(5*m+6), LEFT, RIGHT)


def pin(q):
    return 2+286*q+q % 2


def spin(k):
    return "1"*(k % 2)+"01"*(k//2)


def state(m, q):
    """Unpack a station number as a tape. No tag steps are run here."""
    if not 0 <= q <= 7*m+6:
        raise ValueError("station outside grid")
    if q <= m+1:
        return "0"*q
    if q <= 3*m+1:
        k = q-(m+1)
        return spin(k)+"0"*(m+1-(k+1)//2)
    if q == 3*m+2:
        return "1"+"01"*m
    if q == 3*m+3:
        return "01"*(m+1)
    if q <= 5*m+4:
        k = q-(3*m+4)
        return spin(k)+"001"+"01"*(m-(k+1)//2)
    if q == 5*m+5:
        return "1"+"01"*m+"0"
    k = q-(5*m+6)
    return spin(k)+"11"+"01"*(m-(k+1)//2)


def view(m, x):
    """Probe from the west. A shield stops the search at its boundary."""
    high = x[0]
    phase = (m+1-high) % 2
    for q in range(7*m+7):
        if (q+high) % 2 and not x[pin(q)]:
            return q, phase, state(m, q)
        if x[7+286*q] == high or x[11+286*q]:
            break
    return None, phase, ("01"*(m+1))[phase:]


@dataclass(frozen=True)
class Contact:
    tick: int
    station: int | None
    phase: int
    tape: str


@dataclass(frozen=True)
class Reading:
    runner: str
    contacts: tuple[Contact, ...]
    clock: str
    first: int | None


def replay(m, mark=None, *, backend="auto"):
    seed = tape(m, mark)
    row = install(seed)
    cap = 7*m+6
    end = 50+572*cap
    sites = {0}
    for q in range(cap+1):
        sites.update((pin(q), 7+286*q, 11+286*q))
    # The set of requested samples uses only the width. Timing decisions
    # below use the actual raw column.
    windows = [(t, 2, 1) for t in range(end+1)]
    windows += [(t+572*j, s, 1) for j in range(cap+1) for t in (49, 50) for s in sites]
    windows.sort()
    runner, bits = sample(row, windows, backend)
    d = {(t, s): value for (t, s, _), value in zip(windows, bits)}
    clock = "".join(d[t, 2] for t in range(end+1))
    alarm = first_end(clock, "00")
    ref = (BEAT*(end//11+1))[:end+1]
    assert clock[:alarm] == ref[:alarm]

    t = 50-m % 2
    cells = []
    for _ in range(cap+1):
        q, p, word = view(m, {s: int(d[t, s]) for s in sites})
        cells.append(Contact(t, q, p, word))
        if not word:
            break
        t += 571 if clock[t] == "1" else 573

    expected = list(PROGRAM.states(seed, cap))
    assert [(e.phase, e.tape) for e in cells] == expected
    if cells[-1].tape:
        assert alarm is None
    else:
        assert alarm == cells[-1].tick and ref[alarm] == "1"
    return Reading(runner, tuple(cells), clock, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    result = replay(args.m, args.mark, backend=args.backend)
    print(result.runner, tape(args.m, args.mark))
    print("command tick station phase tape")
    for j, e in enumerate(result.contacts):
        print(j, e.tick, e.station, e.phase, e.tape or "ε")
    print("first 00 at site 2", result.first)
