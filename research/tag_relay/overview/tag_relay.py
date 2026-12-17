"""Feed a physical borrow into the six-rule Holly queue on one Rule 30 orbit."""

from functools import lru_cache

from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD, SPIN, load, turn, word
from research.hidden_tile.holly_six.hidden_tile_holly_six import (
    ANCHOR, MARK, RULES, SENSOR, SPATIAL, START, TAPES, VERTICAL, Trace, command,
    positions, source,
)
from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row

PINS = (54, 57)
WRITE = (4, 53)
DELAY = 95


@lru_cache(maxsize=1)
def tape(turns, backend):
    """Program only. Include one extra turn to cover the entire sensor cone."""
    if turns < 1:
        raise ValueError("expected a positive number of turns")
    y = ""
    for k in reversed(range(turns+1)):
        y = turn(command(RULES[k % len(RULES)]), y, backend)
    batch = load((SPIN,)*8, y, backend)
    # The base ends at 47 and has a blank continuation. Advance nine
    # ticks, then retain the common prefix strictly west of site 46.
    width = len(batch)-11
    return word(evolve(packed(batch), 9) & ((1 << width)-1), width)


def pins(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two input bits")
    return word(155 + 256*a + 2048*b, 13)


def board(a, b, turns, backend="auto", right="0"):
    raw = pins(a, b)
    y = tape(turns, backend)
    return Row(y+raw, 46-len(y), right=right)


def replay(a, b, turns=4, *, edit=False, backend="auto", right="0"):
    """Read the generated bit before any edit and scan every complete alarm window."""
    x = board(a, b, turns, backend, right)
    windows = [(t, SENSOR, 1) for t in range(DELAY+turns*PERIOD)]
    windows.extend(((0, 54, 4), (1, 54, 3), (2, 55, 2), (3, 54, 2), (4, 42, 13)))
    for k in range(turns):
        t = DELAY+k*PERIOD
        windows.extend(((t, 4, 4), (t+ANCHOR, START, len(SPATIAL)), (t+MARK-1, -851, 3)))
    windows.append((DELAY+turns*PERIOD, 4, 4))
    windows.sort(key=lambda x: x[0])
    name, data = sample(x, windows, backend, flip=WRITE if edit else None)
    column = "".join(s for s in data if len(s) == 1)
    first, operands, sign, guard, field, *events = [s for s in data if len(s) > 1]
    q = (1-a) & b
    if (first[0]+first[3], operands, sign[0], guard, field) != (
            f"{int(a)}{int(b)}", f"{1-a}{int(a)}{int(b)}", str(1-q),
            f"{1-q}1", word(5016+2048*q, 13)):
        raise AssertionError(("guard transfer", first, operands, sign, guard, field))
    # Reference comparison happens only after running the physical seed.
    expected = source("101" if q ^ edit else "111", turns)
    actual = tuple(TAPES[int(s[0]+s[2]+s[3], 2)] for s in events[::3])
    if actual != expected:
        raise AssertionError((actual, expected))
    for k, (v, p, g) in enumerate(zip(actual, events[1::3], events[2::3])):
        if (p == SPATIAL) != (v == ""):
            raise AssertionError(("horizontal word", k))
        if (g, column[DELAY+PERIOD*k+MARK]) != (("100", "1") if v else ("101", "0")):
            raise AssertionError(("heartbeat", k))
    alarms = tuple(positions(column, VERTICAL))
    if alarms != tuple(DELAY+PERIOD*k+ANCHOR for k, w in enumerate(actual[:-1]) if not w):
        raise AssertionError(("vertical word", alarms))
    return Trace(name, actual, column, alarms)


if __name__ == "__main__":
    normal, changed = [replay(1, 1, edit=edit) for edit in (False, True)]
    for label, result in (("ordinary", normal), ("edited", changed)):
        print(label, " -> ".join(w or "ε" for w in result.tapes), result.alarms)
    print("Differences at site -850", [t for t, p in enumerate(zip(normal.sensor, changed.sensor))
                                       if p[0] != p[1]])
