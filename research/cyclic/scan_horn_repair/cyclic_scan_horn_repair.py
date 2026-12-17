"""Erase a high bit or a whole generated Siren flag on the physical output row."""

from argparse import ArgumentParser
from functools import lru_cache

from research.cyclic.scan_horn_siren.cyclic_scan_horn_siren import BOOK as SHARED
from research.cyclic.scan_horn_siren.cyclic_scan_horn_siren import (ANCHOR, FLAG, PERIOD, POP, REPORT, SENSOR, SPATIAL, START,
                                   VERTICAL, WRITE, Report, encode, starts)
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import pack_turn, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

RULES = ("10000000", FLAG, FLAG, "", FLAG, FLAG, FLAG, "")
BOOK = dict(SHARED)
BOOK.update({
    2: ((), (0, 2, 0), False), 7: ((0,), (2, 0), False),
    11: ((2,), (0, 0), False), 13: ((0, 2), (0,), False),
    16: ((0, 0, 2), (), False), 24: ((0,), (2,), True),
    27: ((2,), (0,), True), 28: ((0, 0, 0, 0), (), True),
})
STARTUP, IDLE, FIRE, OTHER = range(4)
LINKS = {
    (STARTUP, IDLE): (0, 23), (IDLE, IDLE): (3, 23),
    (IDLE, FIRE): (7, 28), (IDLE, OTHER): (2, 30),
    (OTHER, IDLE): (27, 3), (OTHER, FIRE): (11, 5),
    (FIRE, IDLE): (2, 13), (FIRE, FIRE): (4, 2),
}


def first(p):
    return 8*p+4


def key(p, k):
    if k == 0:
        return STARTUP
    if k == first(p) or (k >= first(p)+8 and k % 4 in (1, 2)):
        return FIRE
    if k > first(p) and k % 8 == 0:
        return OTHER
    return IDLE


def commands(p, k):
    return 0, 24, 23, 26, 16, *LINKS[key(p, k), key(p, k+1)]


def edits(p, b, pop):
    if pop is None:
        return ()
    if b == 1 and pop == first(p):
        return (5,)
    if b == 1 and pop >= first(p)+10 and pop % 4 == 2:
        return (2, 3, 5, 6, 7)
    raise ValueError("edit the first flag or a second twin on the live branch")


def source(p, b, pops, edit=None):
    """All queue bits are explicit. Only the indicated appendant changes."""
    if p < 0 or b not in (0, 1) or pops < 1:
        raise ValueError("expected nonnegative p, one bit and a positive pop count")
    sites = edits(p, b, edit)
    w = encode("1" + "0"*(2*p+1-b))
    for k in range(pops):
        push = RULES[k % 8] if w[0] == "1" else ""
        if k == edit:
            if push != FLAG:
                raise AssertionError("target is not a flag")
            push = "0010" if len(sites) == 1 else ""
        yield w, push
        w = w[1:]+push


def payload(s):
    if s[10] == "1":
        return ""
    return s[7]+s[12:14]+s[9]+(s[:4] if s[7] == "1" else "")


@lru_cache(maxsize=2)
def west(p, pops, backend):
    y = ""
    for k in reversed(range(pops)):
        for op in reversed(commands(p, k)):
            y = pack_turn(*BOOK[op], y, backend)
    return y


def replay(p, b, pops, *, edit=None, right="0", backend="auto"):
    if p < 0 or b not in (0, 1) or pops < 1 or (edit is not None and edit >= pops):
        raise ValueError("invalid input or edit time")
    flips = tuple((POP*edit+WRITE, j) for j in edits(p, b, edit))
    y = west(p, pops, backend)
    row = Row(y+packet(1 if b else 4), -len(y), right=right)
    end = POP*(pops-1)+REPORT+len(VERTICAL)
    points = [(t, SENSOR, 1) for t in range(end)]
    points.extend((POP*k, 5, 1) for k in range(pops))
    points.extend((POP*k+WRITE, -7, 15) for k in range(pops))
    points.extend((n*PERIOD+ANCHOR, START, len(SPATIAL)) for n in range(7*pops-2))
    points.sort()
    name, values = sample(row, points, backend, flips=flips)
    column = "".join(v for (_, j, _), v in zip(points, values) if j == SENSOR)
    hits = tuple(starts(column))
    spatial = tuple(t for (t, j, _), v in zip(points, values) if j == START and v == SPATIAL)
    raw = {(t, j): v for (t, j, _), v in zip(points, values) if j in (5, -7)}
    heads, outputs, expected = [], [], []
    for k, (w, push) in enumerate(source(p, b, pops, edit)):
        h = raw[k*POP, 5]
        s = list(raw[k*POP+WRITE, -7])
        if k == edit:
            if "".join(s[11:15]) != FLAG:
                raise AssertionError("physical flag absent at edit")
            for _, i in flips:
                s[i+7] = str(1-int(s[i+7]))
        s = "".join(s)
        v = payload(s)
        if (h, v) != (w[0], push) or (s[11:15] == FLAG) != (push == FLAG):
            raise AssertionError((k, w, h, push, s, v))
        heads.append(h)
        outputs.append(v)
        if v == FLAG:
            expected.append(k*POP+REPORT)
    if spatial != hits or tuple(expected) != hits:
        raise AssertionError((hits, spatial, expected))
    return Report(name, "".join(heads), tuple(outputs), hits, len(column))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--pops", type=int, default=19)
    parser.add_argument("--edit", type=int)
    a = parser.parse_args()
    result = replay(a.p, a.b, a.pops, edit=a.edit)
    print(f"{result.sample_count} samples ({result.backend})")
    print("Heads", result.heads)
    print("Output", " ".join(v or "-" for v in result.outputs))
    print("Alarms", result.alarms)
