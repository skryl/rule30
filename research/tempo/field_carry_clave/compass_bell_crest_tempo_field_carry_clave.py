"""Replay Siren-generated returns and a stationary, continuously armed Rule 30 receiver."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.compass_bell.overview.compass_bell import Target
from research.compass.siren.compass_siren import FLAG, encode, target
from research.hidden_tile.mast.hidden_tile_mast import CLOCK, FIXED
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

NEGATIVE = "01100000"
POSITIVE = "01101100"
SOURCE = Target(Program(("", "", NEGATIVE*2, "", "", "", NEGATIVE, POSITIVE)), 5)
COMPILED = target(SOURCE)
SEED = 0x1D0CE6BF
PERIOD = 728
HEADERS = {"11111", "00101", "10001"}


def writer(word):
    return "".join("00000010" if b == "0" else "00000001" for b in "0"+binary(word))


def clock(p, n):
    """The first n western symbols, indexed outwards from site -1."""
    a, b = CLOCK, 0
    for _ in range(n):
        yield a >> p & 1
        a, b = ((a >> 1) | ((a & 1) << 13)) ^ (a | b), a


EXTERIOR = "".join(map(str, clock(4, 2*PERIOD)))[PERIOD:]


def tick(j):
    return 14*j+10


def guard(word, width):
    """Install the first-tap column. Compute the second tap only in the forward orbit."""
    stop = 14*(len(word)+1)+4
    mask = (1 << stop)-1

    def column(site):
        return int("".join(str(FIXED[1][(4+t) % 14] >> site & 1)
                           for t in range(stop, -1, -1)), 2)

    current, right = column(0), column(1)
    for j, b in enumerate(word, 1):
        current ^= int(b) << tick(j)
    for top in clock(8, width):
        current, right = (((current >> 1) ^ (current | right)) & mask) | (top << stop), current
        yield current & 1


def install(word, guarded=False):
    """Assemble a literal word on the original period-728 exterior, with blank east."""
    binary(word)
    if guarded:
        width = PERIOD*(len(word)+2)
        west = list(guard(word, width))
    else:
        width = PERIOD*(tick(len(word))//PERIOD+1)
        west = list(clock(4, width))
        for j, b in enumerate(word, 1):
            west[tick(j)-1] ^= int(b)
    return Row("".join(map(str, reversed(west))) + f"{SEED:032b}"[::-1], -width, EXTERIOR)


@dataclass(frozen=True)
class Source:
    mark: int | None
    written: int | None
    front: int | None
    pairs: tuple


def source(word, turns):
    """Run both literal tag programs on independent queues. Count adjacent ones at every pop."""
    if turns <= 0:
        raise ValueError("expected a positive number of turns")
    initial = writer(word)
    q = deque(initial)
    mark = None
    for i in range(len(initial)+8*turns):
        p = i % SOURCE.size
        if i >= len(initial) and p == 0 and len(q) != i:
            raise AssertionError(("source size", i, len(q)))
        if q.popleft() == "1":
            if p == SOURCE.mark and mark is None:
                mark = i
            q.extend(SOURCE.program.rules[p])

    u = encode(initial)
    if "11" in u:
        raise AssertionError("initial marker")
    q = deque(u)
    heads = []
    written = front = None
    count = 0
    for i in range(8*(len(initial)+8*turns)+4):
        if (count > 0) != (written is not None):
            raise AssertionError(("lost or spurious marker", i))
        high = q[0] == q[1] == "1"
        if high and front is None:
            front = i
        count -= int(high)
        b = q.popleft()
        heads.append(b)
        if b == "1":
            v = COMPILED.program.rules[i % COMPILED.size]
            if v == FLAG and written is None:
                written = i+1
            count += ((q[-1] if q else "") + v).count("11")
            q.extend(v)

    first = word.find("1")+1
    n = turns if not first or first >= turns else first+1
    expected = None if not first or first >= turns else len(initial)+8*first+5
    if mark != expected or written != (None if mark is None else 4*mark+1):
        raise AssertionError(("write", mark, written, expected))
    if front != (None if mark is None else 8*(mark-5)+65):
        raise AssertionError(("return", front, mark))
    pairs = []
    for j in range(n):
        start = 8*(len(initial)+8*j)+32
        actual = tuple("".join(heads[start+k:start+k+2]) for k in (3, 8, 33))
        end = "".join(heads[start+32:start+36])
        if actual[:2] != ("01", "10") or end != (FLAG if first == j and first else "0000"):
            raise AssertionError(("compiled heads", j, actual, end))
        pairs.append(actual)
    return Source(mark, written, front, tuple(pairs))


def lag(rows, site):
    return next((t for t in range(14, len(rows)) if rows[t][site] != rows[t-14][site]), None)


def first_flag(rows):
    for t in range(len(rows)-3):
        if "".join(rows[t+i][20+i] for i in range(4)) == FLAG:
            return t
    return None


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    first_append: int | None
    first_heads: int | None
    site_two: int | None
    first_flag: int | None
    site_24: int | None
    samples: int
    flips: tuple


def replay(word, *, guarded=False, first=(), second=(), invert=None, extra=8, backend="auto"):
    """Edits name one-based literal positions. invert changes site 20 before its marker sample."""
    if extra < 0:
        raise ValueError("negative tail")
    row = install(word, guarded)
    turns = len(word)+1+extra
    src = source(word, turns)
    a, b = set(first), set(second)
    if (a or b) and not guarded:
        raise ValueError("tap diagnostics require the guarded patch")
    if any(j < 1 or j > len(word) or word[j-1] != "1" for j in a | b):
        raise ValueError("tap diagnostics use high literal positions")
    hit = next((j for j, c in enumerate(word, 1)
                if int(c) ^ (j in a) ^ (j in b)), None)
    end = hit if hit is not None else turns-1
    flips = [(tick(j), 0) for j in a]+[(tick(j)+1, 1) for j in b]
    if invert is not None:
        if not 0 <= invert <= end:
            raise ValueError("inversion must precede or coincide with the first true candidate")
        end = invert
        flips.append((tick(end)+20, 20))
    stop = tick(end)+24
    mode, rows = sample(row, ((t, 0, 26) for t in range(stop+1)), backend, flips=flips)
    expected = hit if hit == end else None
    gate = lag(rows[:tick(end)+3], 2)
    if gate != (None if expected is None else tick(expected)+2):
        raise AssertionError(("site two", gate, expected))
    if invert is not None:
        stamp = tick(end)+20
        z = rows[stamp]
        rows[stamp] = z[:20]+str(1-int(z[20]))+z[21:]
        expected = invert if hit != invert else None

    marker = first_flag(rows[:-1])
    alarm = lag(rows, 24)
    if marker != (None if expected is None else tick(expected)+20):
        raise AssertionError(("first diagonal", marker, expected))
    if alarm != (None if marker is None else marker+4):
        raise AssertionError(("first site 24 break", alarm, marker))
    for t in range(tick(end)+2):
        h = "".join(rows[t][k] for k in (2, 3, 4, 5, 7))
        if (h in HEADERS) != (t % 14 in (0, 5, 10)):
            raise AssertionError(("launch", t, h))

    for j in range(end+1):
        t = tick(j)
        selector = 1-int(rows[t][0])
        leg = int(rows[t+1][1])
        original = int(("0"+word)[j]) if j <= len(word) else 0
        if selector != original or leg != original ^ (j in a):
            raise AssertionError(("physical taps", t, selector, leg))
        if j < len(src.pairs):
            def read(s):
                u = 1-int(rows[s][0])
                return str(u)+rows[s+(1 if u else 3)][1]
            actual = read(14*j), read(14*j+5), read(t)
            compiled = src.pairs[j]
            if j in a:
                compiled = compiled[:2]+("10",)
            if actual != compiled:
                raise AssertionError(("source pair", t, actual, compiled))
    return Result(mode, len(row.data), src.written, src.front, gate, marker, alarm, len(rows),
                  tuple(sorted(flips)))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--guarded", action="store_true")
    cli.add_argument("--first", type=int, action="append", default=[])
    cli.add_argument("--second", type=int, action="append", default=[])
    cli.add_argument("--invert", type=int)
    cli.add_argument("--extra", type=int, default=8)
    cli.add_argument("--backend", default="auto")
    print(replay(**vars(cli.parse_args())))
