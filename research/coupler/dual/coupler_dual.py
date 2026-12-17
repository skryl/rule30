"""Ternary vertical traces for the phase-two Wicket, low times first."""

from research.coupler.wicket.coupler_wicket import LEFT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


TARGET = "11020200111"
TABLE = ("100", "200", "022")


def symbol(pair):
    return "0" if pair[0] == "1" else "1" if pair[1] == "1" else "2"


def advance(word):
    """The ternary local rule on adjacent times. Drops the last letter."""
    return "".join(TABLE[int(a)][int(b)] for a, b in zip(word, word[1:]))


def side(row, n, backend="auto"):
    """Read the far side of a 2n-symbol triangle on one physical orbit."""
    if n <= 0:
        raise ValueError("positive triangle depth required")
    used, data = sample(row, [(t, row.start+n, 2) for t in range(2*n)], backend)
    return used, "".join(map(symbol, data))


def project(word, steps):
    """Propagate two bit planes and save the time-zero bit of each layer."""
    if steps < 0 or steps >= len(word) or set(word) - set("012"):
        raise ValueError("expected a ternary word longer than the depth")
    center = int("".join("1" if d == "0" else "0" for d in reversed(word)), 2)
    active = int("".join("1" if d != "2" else "0" for d in reversed(word)), 2)
    cells = [str(center & 1)]
    for _ in range(steps):
        new = (center >> 1) ^ active
        center, active = new, new | center
        cells.append(str(center & 1))
    out = "".join("0" if center >> i & 1 else "1" if active >> i & 1 else "2"
                  for i in range(len(word)-steps))
    return out, "".join(reversed(cells))


def compile_row(word, right="0"):
    """Mount the exact binary patch on Flare after checking the triangle."""
    if len(word) % 2:
        raise ValueError("expected two symbols per layer")
    n = len(word)//2
    out, cells = project(word, n)
    if out != (TARGET*((n+10)//11))[:n]:
        raise ValueError("the requested trace has no such triangle")
    return Row(cells, 14, LEFT, right)


def verify(word, right="0", backend="auto"):
    """Independently replay the constructed patch, with no interventions."""
    row = compile_row(word, right)
    n = len(word)//2
    used, lines = sample(row, [(t, row.start, 7) for t in range(n)], backend)
    for t, line in enumerate(lines):
        if symbol(line) != TARGET[t % 11]:
            raise AssertionError(("pair mismatch", t, line))
        if t >= 11 and t % 11 == 0 and t+6 <= n and line[3] != "1":
            raise AssertionError(("unexpected release", t, line))
    return used, row
