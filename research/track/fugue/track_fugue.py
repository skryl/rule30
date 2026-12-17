"""Replay a restricted recurrent orbit of the eight-appendant 101 program.

The constructor only permutes letters and substitutes fixed raw blocks.
A reference tag program is used exclusively for checking the observations.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import chain

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.track.signal.track_signal import encode, table


TILES = ("01011010", "10110100")
PROGRAM = Program(table("101"))
SLOT = 230
GROUP = 8*SLOT
CYCLE = 954
WRITE = 145
SOCKET = (0, 4, 3, 6, 1, 5, 2, 7)
ORDER = tuple(SOCKET.index(i) for i in range(8))
START = 1113
# The literal 219-bit marker in increasing physical site order.
TARGET = f"{467737509216000005669934215333810964458937892889778090666319152912:0219b}"[::-1]

# Twelve temporal bits per column. Each column follows one rightward
# diagonal. A closes on its input phase. B displaces phase by six.
A = (693, 682, 810, 716, 3403, 1397, 1621, 2649, 2966, 661, 3354, 2794, 2732, 843)
B = (693, 3413, 1369, 1641, 1454, 1354, 1716, 2731, 2858, 717)
PATH = {"0": "B"*7+"AABAAAB"+"B"*7, "1": "A"*5+"AABAAAB"+"A"*5,
        "end": "AAAABBBBABBBBBBBBBBBB"}


def wave(kind, tick=0):
    """Return one block in coordinates translated by tick cells."""
    phase = (tick+4) % 12
    cells = []
    for label in PATH[kind]:
        cells.extend(str((word >> phase) & 1) for word in (A if label == "A" else B))
        if label == "B":
            phase = (phase+6) % 12
    if len(cells) != SLOT or phase != (tick+4) % 12:
        raise AssertionError("path did not close")
    return "".join(reversed(cells))


BLOCK = {label: wave(label) for label in PATH}


def letters(word):
    """Expand one independently chosen motif per symbol."""
    return "".join(TILES[int(b)] for b in binary(word))


def layout(z):
    """The same permutation applies to every complete group of eight."""
    end = len(binary(z)) // 8 * 8
    return "".join(z[i+j] for i in range(0, end, 8) for j in ORDER)+z[end:]


def install(z):
    """Build the initial row for arbitrary literal letters."""
    return Row("".join(BLOCK[b] for b in layout(z)), 0, BLOCK["0"][::-1], BLOCK["end"])


def ports(i):
    """X and Y offsets relative to a translated 1,840-cell group."""
    if i not in range(8):
        raise ValueError("expected a group-local index from 0 through 7")
    x0 = {0: 375, 3: 38, 7: 53}.get(i, 121)
    x1 = {3: 210, 7: 21}.get(i, 159)
    y0 = {0: 374, 3: 21, 7: 21}.get(i, 121)
    y1, y2, y3 = (57, 30, 190) if i % 4 == 3 else (158, 159, 157)
    x = (x0, x1, 70, 71, 72, 80, 144, 157)
    y = (60, 70, y0, y1, 74, 77, 80, 84, 87, 90, y2, 94, 98, 101, 104,
         108, 112, 115, 118, y3, 122, 126, 129, 132, 136, 139, 142, 146)
    return tuple(tuple(SLOT*SOCKET[i]+v for v in part) for part in (x, y))


X, Y = zip(*(ports(i) for i in range(8)))


def pick(raw, sites):
    return "".join(raw[j] for j in sites)


def member(z):
    return z == "1" or (len(z) > 0 and len(z) % 8 == 0 and
                        all(z[i:i+8] in TILES for i in range(0, len(z), 8)))


def source(z, rounds):
    """Read literal CTS states after each full pass through the current tape."""
    tape, phase, n = encode(z), 4, 0
    yield n, phase, tape
    for _ in range(2*rounds):
        if not tape:
            return
        steps = len(tape)
        for phase, tape in PROGRAM.states(tape, steps, phase=phase):
            pass
        n += steps
        yield n, phase, tape


def decode(raw, n, middle):
    result = []
    for j in range(n):
        sites = (Y if middle else X)[j % 8]
        word = pick(raw[GROUP*(j//8):], sites)
        if middle:
            length = 28 if word[3] == "1" else 12
            if "1" in word[length:]:
                raise AssertionError("nonzero padding on the short branch")
            result.append(word[:length])
        elif "1" in word:
            result.append(word)
    return "".join(result)


@dataclass(frozen=True)
class Replay:
    backend: str
    # Each record is (Rule 30 tick, CTS command count, phase, complete tape).
    records: tuple[tuple[int, int, int, str], ...]
    alarms: tuple[int, ...]


def replay(z, rounds=2, backend="auto"):
    """Compare all boundaries and monitor a single fixed pattern every tick."""
    if not member(z) or rounds < 1:
        raise ValueError("expected one or more motifs or the singleton 1, and positive rounds")
    if z == "1":
        rounds = 1
    row = install(z)
    ticks = [k*CYCLE+d for k in range(rounds) for d in (0, WRITE)]+[rounds*CYCLE]
    width = max(2*SLOT, SLOT*len(z))
    name, rows = sample(row, [(t, t, width) for t in ticks], backend)
    records = []
    for ix, (t, raw, step) in enumerate(zip(ticks, rows, source(z, rounds), strict=True)):
        n, phase, expected = step
        tape = decode(raw, len(z), ix % 2 == 1)
        if tape != expected:
            raise AssertionError((t, n, phase, tape, expected))
        records.append((t, n, phase, tape))
    alarms = reports(row, ticks[-1], backend)
    if alarms != ((CYCLE,) if z == "1" else ()):
        raise AssertionError(("unexpected detector times", alarms))
    return Replay(name, tuple(records), alarms)


def reports(row, through, backend="auto", *, flip=None):
    windows = [(t, START, len(TARGET)) for t in range(through+1)]
    _, raw = sample(row, windows, backend, flip=flip)
    return tuple(t for t, value in enumerate(raw) if value == TARGET)


@dataclass(frozen=True)
class Intervention:
    # Source letter, physical X high, physical Y high, child number or None,
    # changed meaningful child rails. Position fields are absolute.
    owner: int
    x: int
    y: int
    child: int | None
    changed: tuple[int, ...]


def contacts(z, k=0, group=0, backend="auto"):
    """Test one X edit per letter and one Y edit per emitted X child.

    Every change starts a separate diagnostic orbit. The owner and rank
    come from the unedited raw observations and the CTS phase.
    """
    if not member(z) or group not in range(len(z)//8) or k < 0:
        raise ValueError("expected a complete live group and a nonnegative turn")
    row = install(z)
    t, base = CYCLE*k, GROUP*group
    points = [(t+d, base+t+d, GROUP) for d in (0, WRITE, CYCLE)]
    _, (x, y, target) = sample(row, points, backend)
    phase, child, result = 4, 0, []
    for i in range(8):
        raw = pick(x, X[i])
        if raw not in (encode("0"), encode("1")):
            raise AssertionError(("invalid X", raw))
        sx = base+t+X[i][raw.index("1")]
        _, (edited,) = sample(row, [points[1]], backend, flip=(t, sx))
        slot = pick(y, Y[i])
        body = slot if slot[3] == "1" else slot[:12]
        if body != PROGRAM.rules[4+raw.index("1")]:
            raise AssertionError(("invalid Y", body))
        for offset, v in enumerate(body):
            if v == "0":
                continue
            sy = base+t+WRITE+Y[i][offset]
            if edited[Y[i][offset]] != "0":
                raise AssertionError(("missing fan-out", i, sx, sy))
            append = PROGRAM.rules[(phase+offset) % 8]
            if not append:
                result.append(Intervention(i, sx, sy, None, ()))
                continue
            sites = X[child]
            if pick(target, sites) != append:
                raise AssertionError(("incorrect child", child))
            _, (altered,) = sample(row, [points[2]], backend, flip=(t+WRITE, sy))
            changed = tuple(base+t+CYCLE+j for j in sites[:2] if altered[j] != target[j])
            if not changed:
                raise AssertionError(("insensitive child", i, child, sy))
            result.append(Intervention(i, sx, sy, child, changed))
            child += 1
        phase = (phase+len(body)) % 8
    if (phase, child, len(result)) != (4, 8, 16):
        raise AssertionError("wrong number or order of events")
    return tuple(result)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("z", help="literal source letters, e.g. 01011010 or 1")
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--contacts", action="store_true")
    parser.add_argument("--tapes", action="store_true")
    args = parser.parse_args()
    out = replay(args.z, args.rounds, args.backend)
    print("backend", out.backend)
    for t, n, phase, tape in out.records:
        print("tick", t, "command", n, "phase", phase, "length", len(tape),
              "ones", tape.count("1"), tape if args.tapes else "")
    print("alarm ticks", out.alarms)
    if args.contacts:
        if args.z == "1":
            for change in ((0, 159), (WRITE, WRITE+159)):
                hits = reports(install("1"), CYCLE, args.backend, flip=change)
                if hits:
                    raise AssertionError((change, hits))
                print("edit", change, "alarm ticks", hits)
        else:
            tests = chain.from_iterable(contacts(args.z, k, g, args.backend)
                                        for k in range(args.rounds) for g in range(len(args.z)//8))
            for test in tests:
                print(test)


if __name__ == "__main__":
    main()
