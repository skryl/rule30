"""A Binary Queue and a fixed detector on a common phase-aligned Rule 30 row."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.flare.forest import flare_forest as forest
from research.flare.intercept.flare_intercept import clocks, PERIOD
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary


def age(j, tape):
    return (5+2*sum((1+int(b)) << i for i, b in enumerate(tape))) << j


def period(program):
    h = (sum(map(len, program))+1)//2
    return 1 << (h+max(1, h.bit_length()))


def space(p, q, n):
    return ((period(p)*(5 << forest.allot(q, n))+PERIOD-1)//PERIOD)*len(q)


def mount(p, q, w, max_cells=2_000_000):
    """p is the raw moving program. q is the aligned mask program."""
    if not p:
        raise ValueError("empty program")
    raw = "".join(map(binary, p))
    n = len(binary(w))
    if max_cells is not None and forest.allot(q, n) > max_cells.bit_length()+10:
        raise ValueError("patch exceeds replay limit")
    k = n+space(p, q, n)
    length = 286*forest.allot(q, k)+2*k+23+len(raw)
    if max_cells is not None and length > max_cells:
        raise ValueError("patch exceeds replay limit")
    x = forest.encode(q, w+"0"*(k-n))
    return Row(x.data+raw, x.start, x.left, x.right)


def encode(program, word):
    return mount(program, program, word)


def unage(a):
    j = (a & -a).bit_length()-1
    if a <= 0 or a >> j < 5:
        raise ValueError("invalid binary age")
    body, tape = ((a >> j)-5)//2, []
    while body:
        tape.append(str((body-1) % 2))
        body = (body-1)//2
    return j, "".join(tape)


def band(row, header, stride, precision):
    """Index a finite moving band by low strobe bits, using integer rays."""
    if stride << precision > 1 << 20:
        raise ValueError("band exceeds replay limit")
    end = row.start+len(row.data)
    width = 32
    while True:
        first = int(cone(row, header-width, max(header+1, end))[::-1], 2)
        value = first
        snapshots = []
        for _ in range(1 << precision):
            snapshots.append(value)
            for _ in range(stride):
                value ^= (value >> 1) | (value >> 2)
        change = (value ^ first).bit_length()
        if change:
            index = {x >> change: n for n, x in enumerate(snapshots)}
            if len(index) != len(snapshots):
                raise AssertionError("dyadic residue collision")
            lo = header-width+change
            return lo, max(header+1, end)-lo, index
        width *= 2


@dataclass(frozen=True)
class Launch:
    tick: int
    tape: str
    width: int


def read(row, shape, header, stride, initial, count, backend="auto"):
    """Follow moving launches using the current physical band and raw header."""
    tick, out = 0, []
    for j in range(count):
        capacity = initial.bit_length()-1+j*max(0, sum(shape)-1)
        precision = j+capacity+3
        lo, width, index = band(row, header, stride, precision)
        _, (strip,) = sample(row, [(tick, tick+lo, width)], backend)
        residue = index[int(strip[::-1], 2)]
        a = (initial+residue) % (1 << precision)
        launch, tape = unage(a)
        if launch != j or len(tape) > capacity:
            raise AssertionError("not a valid launch")
        out.append(Launch(tick, tape, width))
        if not tape:
            break
        offset = header-lo+sum(shape[:j % len(shape)])
        rule = strip[offset:offset+shape[j % len(shape)]]
        delay = (1 if tape[0] == "1" else 3) << j
        if tape[0] == "1":
            delay += (age(0, rule)-5) << (j+len(tape))
        tick += stride*delay
    return out


def replay(program, word, count=4, backend="auto"):
    row = encode(program, word)
    n = len(word)+space(program, program, len(word))
    k = forest.allot(program, n)
    header = row.start+len(row.data)-sum(map(len, program))
    pinword = "".join(str(row[i]) for i in forest.positions(program, n)[:len(word)])
    if pinword != word:
        raise AssertionError("incorrect pin assignment")
    seen = read(row, list(map(len, program)), header, period(program),
                age(0, pinword), count, backend)
    for j, point in enumerate(seen):
        _, tape = forest.source(program, word, j)
        if tape != point.tape or (age(j, tape)-age(0, word))*period(program) != point.tick:
            raise AssertionError((point, tape))
    date = PERIOD*k+39
    signals = clocks(row, date+1, backend)
    stop, _ = forest.source(program, word, forest.allot(program, len(word)))
    if signals != ((date, date+1) if stop is not None else (None, None)):
        raise AssertionError((stop, signals))
    return seen, signals


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--rules", default="00,")
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.rules.split(","), args.word, args.count, args.backend))
