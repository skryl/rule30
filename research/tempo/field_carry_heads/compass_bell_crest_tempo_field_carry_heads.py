"""Two consecutive generated tag heads at each physical Queue job."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.tempo.field_carry import compass_bell_crest_tempo_field_carry as carry
from research.tempo.field_carry_phase.compass_bell_crest_tempo_field_carry_phase import glyph
from research.compass_queue.flare_column.compass_queue_flare_column import clock_break, watch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary


H = "1"+"0"*31
S = "00001"+"0"*27
PIECE = ("01"+"0"*30, "10"+"0"*14)


def block(a, b):
    return str(a)+str(b)+"0"*(14 if b else 30)


def trailer(a):
    return "000"+str(a)+"1"+"0"*27+H


TABLE = {
    0: block(0, 1), 1: block(0, 0), 2: trailer(0), 3: PIECE[0], 4: PIECE[1],
    5: "001"+"0"*37, 6: "0"*16, 8: H+H, 9: H+H, 12: S,
    16: block(1, 1), 17: block(1, 0), 18: trailer(1), 24: H, 25: H,
}
PROGRAM = Program(tuple(TABLE.get(i, "") for i in range(32)))


def literal(word):
    return ("".join("000"+str(1-int(b))+b+"0"*27 for b in binary(word))
            + "000001"+"0"*26 + "".join("0"*6+b+"0"*25 for b in word))


def configure(tape):
    """No phase, selector, or intermediate tape enters installation."""
    m = len(binary(tape))//64
    n = m//10+m
    return ((12, 0),)*(n//128) + ((6, 0),)*(m//10) + tuple(
        (6, int(tape[32*i+4])) for i in range(m)) + ((8, 1),)


def source(word):
    """Read consecutive heads directly from the stepped tag table."""
    tape = literal(word)
    start = len(tape)+32*len(word)+40
    t = start
    dates = []
    for b in word:
        dates.append(t)
        t += len(PIECE[int(b)])
    dates.append(t+3)
    path = list(PROGRAM.states(tape, t+4))
    if any(p == 28 and w.startswith("1") for p, w in path[:-1]):
        raise AssertionError("early source mark")
    if path[start][0] != 8:
        raise AssertionError("unaligned generation")
    result = []
    for i in dates:
        p, w = path[i]
        q, u = path[i+1]
        if u[0] != w[1] or q != p+1:
            raise AssertionError("not consecutive")
        result.append((i, p, int(w[0]), q, int(u[0])))
    if path[-1][0] == 12:
        p, w = path[t]
        n = len(w)//32-1
        if w != S+H*n or n < 1 or list(PROGRAM.states(w, len(w), p))[-1] != (8, S+H*(2*n)):
            raise AssertionError("failed to renew")
    return tuple(result)


def read(row, cards, m, backend, *, flip=None):
    windows = []
    k = len(cards)
    for i in range(k-m-1, k):
        t = carry.PERIOD*i+1100
        j = 159+15637*k-carry.STRIDE*i
        windows += [(t, j-1103, 44), (t+1, j-1100, 44), (t+3, j-1100, 44)]
    windows.append((carry.PERIOD*k, 142+14456*k, 18))
    mode, steps = sample(row, windows, backend, flip=flip)
    records = []
    for i in range(m+1):
        x, early, late = steps[3*i:3*i+3]
        t, j, _ = windows[3*i]
        q, a = int(x[0]), 1-int(x[40])
        if (x[2:4] != str(q)+str(a) or q != int(i == m)):
            raise AssertionError(("bad first command", x, q, a))
        d, y = (1, early) if a else (3, late)
        b = int(y[33+d])
        if x[27:] != carry.expected(2*a+16*b):
            raise AssertionError(("bad initial parse", i, x))
        disturbed = flip is not None and t <= flip[0] <= t+d
        if not disturbed:
            if y[24+d:41+d] != carry.expected(3+16*b):
                raise AssertionError(("bad second parse", i, y))
            if glyph(y[:7]) != (4*a+3*q, b):
                raise AssertionError(("bad second command", i, y))
        records.append((t, t+d, j, 8+16*a+3*q, a, 9+16*a+3*q, b))
    if int(steps[-1][:17][::-1], 2) != 9937:
        raise AssertionError("bad key")
    return mode, tuple(records), int(steps[-1][-1])


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    source: tuple
    launches: tuple
    flip: tuple | None
    key: int
    missing: int | None
    alarm: int | None


def replay(word, *, edit=None, tap="head", backend="auto", short=False):
    cards = configure(literal(word))
    row = carry.board(0, cards)
    mode, launches, key = read(row, cards, len(word), backend)
    commands = source(word)
    if [x[3:] for x in launches] != [x[1:] for x in commands]:
        raise AssertionError(("head mismatch", commands, launches))
    if key != int(commands[-1][3:] == (28, 1)):
        raise AssertionError("bad ordinary verdict")
    flip = None
    if edit is not None:
        if not 0 <= edit <= len(word):
            raise ValueError("edit outside the job list")
        t, u, j = launches[edit][:3]
        flip = {"class": (t, j), "head": (t, j+40), "phase": (u, j+9),
                "second": (u, j+36+(u-t))}[tap]
        old = key
        mode, launches, key = read(row, cards, len(word), backend, flip=flip)
        if key != (0 if tap == "second" and edit == len(word) else 1-old):
            raise AssertionError("wrong edited key")
        if edit < len(word):
            alt = source(word[:edit]+str(1-int(word[edit]))+word[edit+1:])
            if [x[3:] for x in launches[edit+1:]] != [x[1:] for x in alt[edit+1:]]:
                raise AssertionError("edited continuation disagrees with alternate input")
    lost = alarm = None
    if not short:
        d = 314+30580*len(cards)
        _, steps = sample(row, [(i, -2, 5) for i in range(d+23)], backend, flip=flip)
        y = "".join(w[4] for w in steps)
        if y[:11] != "01111011111" or clock_break(y) != ((d, "1", "0") if key else None):
            raise AssertionError(("bad heartbeat", y[:11], clock_break(y), key))
        lost = watch(y)
        alarm = next((i for i, w in enumerate(steps) if w[:4] == "0011"), None)
        if (lost, alarm) != ((d, d+1) if key else (None, None)):
            raise AssertionError(("wrong detector", lost, alarm))
    return Result(mode, len(row.data), commands, launches, flip, key, lost, alarm)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--edit", type=int)
    parser.add_argument("--tap", choices=["class", "head", "phase", "second"], default="head")
    parser.add_argument("--short", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, edit=args.edit, tap=args.tap, backend=args.backend, short=args.short))
