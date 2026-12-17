"""Recurring reports of the live 100 suffix at a stationary Rule 30 sensor."""
from argparse import ArgumentParser
from dataclasses import dataclass, field

from research.tempo.field_carry import compass_bell_crest_tempo_field_carry as carry
from research.tempo.field_carry_recur import compass_bell_crest_tempo_field_carry_recur as recur
from research.hidden_tile.oak.hidden_tile_oak import STATION, found, _wave
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PERIOD = recur.PERIOD


def loop(a):
    return str(a)+"1"+"0"*32+str(a)+"0"*17+str(1-a)+"0"*11


TABLE = {
    0: recur.block(0, 1), 1: recur.block(0, 0), 2: loop(0),
    3: "01"+"0"*14, 4: "10"+"0"*30, 5: "001"+"0"*37, 6: "0"*16,
    16: recur.block(1, 1), 17: recur.block(1, 0), 18: loop(1),
    26: loop(1)*2, 28: loop(0)*2,
}
PROGRAM = Program(tuple(TABLE.get(i, "") for i in range(32)))


def twin(s):
    """The two short literal tapes use a common western half-line."""
    high = (6, 17, 34) if s else (1, 18)
    return "".join(str(int(i in high)) for i in range(40))


def menu(tape, turns):
    m = len(binary(tape))//64
    return "".join(tape[32*i+4] if i < m else "100"[(i-m)%3] for i in range(turns))


def source(word, turns, *, use_twin=False):
    """Step the literal table in order, checking all visits through the horizon."""
    if use_twin and word not in ("0", "1"):
        raise ValueError("twin needs a single input bit")
    tape = twin(int(word)) if use_twin else recur.literal(word)
    start = 40+16*int(tape[6]) if use_twin else 96*len(word)+72
    path = list(PROGRAM.states(tape, start+34*turns))
    t = start
    positions = []
    for i in range(turns):
        p, w = path[t]
        q, u = path[t+1]
        a, b = int(w[0]), int(u[0])
        lane = max(0, i-len(word))%3
        if p != 8+16*a+2*lane or q != p+1 or w[1] != u[0]:
            raise AssertionError(("bad tag pair", t, p, w))
        positions.append((t, a, b))
        if i < len(word):
            t += 32 if b else 16
        else:
            count = (i-len(word))//3
            if not lane and w != loop(a)*(1+count):
                raise AssertionError(("bad growing suffix", t))
            t += (34, 18, 12)[lane]
    actual = [i for i, (p, w) in enumerate(path[:t]) if p == 25 and w[0] == "1"]
    if actual != [i+1 for i, a, b in positions if a and b]:
        raise AssertionError(("unmatched source mark", actual))
    return tuple(positions)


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
    column: str = field(repr=False)


def replay(word, turns, *, use_twin=False, edit=None, backend="auto"):
    """The row uses only the input bits, or the one selector for a twin."""
    if turns < 1:
        raise ValueError("at least one turn is needed")
    if use_twin and word not in ("0", "1"):
        raise ValueError("twin needs a single input bit")
    s = int(twin(int(word))[6]) if use_twin else 0
    data = recur.supply(menu(recur.literal("0" if use_twin else word), turns), backend)
    row = Row(data+str(s)+"1", -len(data))
    pairs = source(word, turns, use_twin=use_twin)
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
                  tuple(markers), hits, reports, column)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("turns", type=int)
    parser.add_argument("--edit", type=int, nargs=3, metavar=("TURN", "FIRST", "SECOND"))
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--twin", action="store_true")
    args = parser.parse_args()
    print(replay(args.word, args.turns, edit=args.edit, backend=args.backend, use_twin=args.twin))
