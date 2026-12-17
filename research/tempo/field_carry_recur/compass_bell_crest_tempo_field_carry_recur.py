"""An indefinitely returning pair of generated tag heads and a stationary sensor."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.tempo.field_carry import compass_bell_crest_tempo_field_carry as carry
from research.hidden_tile.ash.hidden_tile_ash import _put
from research.hidden_tile.oak.hidden_tile_oak import DRIVE, STATION, found, _wave
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.two.five_rearm.two_five_rearm import compile_program
from research.watch_head.fork.watch_head_fork import undo

PERIOD = 149221


def block(a, b):
    return str(a)+str(b)+"0"*(30 if b else 14)


H = block(0, 0)+block(1, 0)
TABLE = {
    0: block(0, 1), 1: block(0, 0), 2: H, 3: block(0, 1)[:16], 4: "10"+"0"*30,
    5: "001"+"0"*37, 6: "0"*16, 9: H,
    16: block(1, 1), 17: block(1, 0), 18: block(1, 0), 24: H+H, 25: H,
}
PROGRAM = Program(tuple(TABLE.get(i, "") for i in range(32)))


def literal(word):
    return ("".join("000"+str(1-int(b))+b+"0"*27 for b in binary(word))
            + "000001"+"0"*26 + "".join("0"*6+str(1-int(b))+"0"*25 for b in word))


def menu(tape, turns):
    m = len(binary(tape))//64
    return "".join(tape[32*i+4] if i < m else "0" for i in range(turns))


def source(word, turns):
    """Read the unmodified literal tag table through every requested turn."""
    start = 96*len(word)+72
    path = list(PROGRAM.states(literal(word), start+32*turns))
    t = start
    positions = []
    for _ in range(turns):
        p, w = path[t]
        q, u = path[t+1]
        a, b = int(w[0]), int(u[0])
        if p != 8+16*a or q != p+1 or w[1] != u[0]:
            raise AssertionError(("bad tag pair", t, p, w))
        positions.append((t, a, b))
        t += 32 if b else 16
    actual = [i for i, (p, w) in enumerate(path[:t]) if p == 25 and w[0] == "1"]
    if actual != [i+1 for i, a, b in positions if a and b]:
        raise AssertionError(("unmatched source mark", actual))
    return tuple(positions)


def extend(text, t, edge, backend):
    return undo(t, text, edge[0], backend)+edge[1]


def load(b, text, backend):
    """One card followed by the 7514-tick guarded transfer."""
    text = undo(7514, text, "0", backend)+"0"*15028
    text = _put(_put(text, 0, backend), 1, backend)
    text = extend(text[:-1], 568, carry.field(), backend)+f"{carry.MASKS[9][b]:011b}"[::-1]
    return extend(text, 1100, carry.inlet(b), backend)


@lru_cache(maxsize=8)
def supply(controls, backend):
    """Finite part of the infinite menu reaching the requested cone."""
    if not controls:
        return ""
    text = compile_program([DRIVE], supply(controls[1:], backend), backend)
    data = load(int(controls[0]), text, backend)
    if len(data) != PERIOD*len(controls):
        raise AssertionError("wrong installed width")
    return data


def prefix(word, turns, backend="auto"):
    if turns < 1:
        raise ValueError("at least one turn is needed")
    data = supply(menu(literal(word), turns), backend)
    return Row(data+"01", -len(data))


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    source: tuple
    changes: tuple
    selectors: str
    second: tuple
    marks: tuple
    words: tuple
    reports: tuple


def replay(word, turns, *, edit=None, backend="auto"):
    """edit=(turn, toggle first, toggle second) is a separate diagnostic replay."""
    row = prefix(word, turns, backend)
    pairs = source(word, turns)
    if edit is not None and not 0 <= edit[0] < turns:
        raise ValueError("edit outside the replay")
    flips = []
    if edit:
        k, e, f = edit
        t = PERIOD*k+1100
        if e:
            flips.append((t, -1063))
        if f:
            d = 1 if pairs[k][1] else 3
            flips.append((t+d, -1067+d))
    windows = []
    for i in range(turns):
        t = PERIOD*i
        windows += [(t, 0, 2), (t+1100, -1100, 45), (t+1101, -1100, 45),
                    (t+1103, -1100, 45), (t+1668, -1181, 1), (t+1670, -1183, 2),
                    (t+9184, -8697, 2)]
    mode, results = sample(row, windows, backend, flips=flips)
    s = 0
    selectors, second, markers, emits = "", [], [], []
    for i, (_, expected, b) in enumerate(pairs):
        pin, x, early, late, val, guard, out = results[7*i:7*i+7]
        a = 1-int(x[37])
        d, y = (1, early) if a else (3, late)
        if (pin != str(a)+"1" or a != s or x[24:41] != carry.expected(2*a+16*b)):
            raise AssertionError(("incorrect first job", i, x))
        e, f = edit[1:] if edit and i == edit[0] else (0, 0)
        if edit is None and a != expected:
            raise AssertionError(("head disagrees with tag tape", i, expected, a))
        if int(y[33+d]) != b:
            raise AssertionError(("wrong second raw tap", i))
        if not e:
            if (y[24+d:41+d] != carry.expected(3+16*b) or y[28:30] != str(a)+str(1-b)
                    or int(y[34]) != (a & b)):
                raise AssertionError(("wrong second command", i, y))
        selectors += str(a)
        second.append(PERIOD*i+1100+d)
        if y[34] == "1":
            markers.append(second[-1])
        s = 1 ^ a ^ b ^ int(e) ^ int(f)
        if val != str(s) or guard != str(1-s)+"1" or out != guard:
            raise AssertionError(("incorrect transmission", i, val, guard, out))
        emits.append(s)
    end = PERIOD*(turns-1)+41000
    _, bits = sample(row, ((t, STATION, 1) for t in range(end)), mode, flips=flips)
    column = "".join(bits)
    for i, s in enumerate(emits):
        t = PERIOD*i+9184
        if column[t:t+121715] != _wave(s, min(121715, end-t)):
            raise AssertionError(("bad stationary interval", i))
    hits = tuple(found(column))
    if hits != tuple(PERIOD*i+9229 for i, s in enumerate(emits) if s):
        raise AssertionError(("wrong temporal word", hits))
    reports = tuple(t+31290 for t in hits if t-PERIOD in hits)
    if edit is None and reports != tuple(t+39418 for t in markers):
        raise AssertionError(("incorrect tag report", reports, markers))
    return Result(mode, len(row.data), pairs, tuple(flips), selectors, tuple(second),
                  tuple(markers), hits, reports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("turns", type=int)
    parser.add_argument("--edit", type=int, nargs=3, metavar=("TURN", "FIRST", "SECOND"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, args.turns, edit=args.edit, backend=args.backend))
