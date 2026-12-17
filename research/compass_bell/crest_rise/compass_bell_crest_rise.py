"""A two-site physical alarm, one comparison per growing signed generation."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_dial import compass_bell_crest_dial as dial
from research.compass_bell.crest_padded import compass_bell_crest_padded as padded
from research.compass_bell.crest_uniform.compass_bell_crest_uniform import source
from research.general.rule30.rule30 import Program, binary
from research.general.orbits.orbits import sample

UP, DOWN, END = "100", "010", "001000"
P = Program((UP*2, DOWN*3, END, UP*3, DOWN*2, ""))
MARK = 5


def seed(w):
    return "".join(UP if b == "1" else DOWN for b in binary(w))+END


def tests(w):
    q, r = binary(w).count("1"), w.count("0")
    return [(q >> i & 1, r >> i & 1) for i in range(max(1, len(w).bit_length()))]


def walk(w):
    return "".join(b*(3 if int(b) == i % 2 else 2) for i, b in enumerate(w))


def rank(x, q):
    return sum((1, -1, 0)[(i+q) % 3] for i, b in enumerate(x) if b == "1")


def slot(tape, depth, i):
    """Follow one signed prefix rank, including negative ranks, down one base-nine path."""
    if depth < 0 or i < 0:
        raise ValueError("negative depth or address")
    root, pos = divmod(i, 9**depth)
    if root >= len(tape):
        return "-"
    b, q = tape[root], root % 6
    r = rank(tape[:root], 0)
    for d in reversed(range(depth)):
        if b == "0":
            return "-"
        rule = P.rules[q]
        digit, pos = divmod(pos, 9**d)
        if digit >= len(rule):
            return "-"
        b = rule[digit]
        start = (5*r)//2
        q = 3*(start % 2)
        r = start+rank(rule[:digit], q)
        q = (q+digit) % 6
    return b


def project(tape, depth):
    if depth < 0:
        raise ValueError("negative depth")
    return 0, "".join(slot(tape, depth, i) for i in range(len(tape)*9**depth))


def diagnostic(w, backend="auto"):
    """Change only site 2 at tick 300 of the last comparison, in a separate orbit."""
    stream = tests(w)
    row = dial.board(stream, seed(w))
    t = 400*(len(stream)-1)+300
    windows = [(i, 0, 3) for i in range(t+501)]
    _, live = sample(row, windows, backend)
    _, flip = sample(row, windows, backend, flip=(t, 2))

    def first(xs):
        return next((i for i, x in enumerate(xs) if x[:2] == "01"), None)

    if (a := first(live)) is not None and a <= t:
        raise ValueError("a comparison already fired")
    if sorted(i for i in (a, first(flip)) if i is not None) != [t+1]:
        raise AssertionError(("isolated contact", a, first(flip)))
    return t, int(live[t][2]), a, first(flip)


@dataclass(frozen=True)
class Result:
    backend: str
    patch: int
    command: int | None
    first: int | None
    operands: tuple
    lengths: tuple


def replay(w, depth=2, backend="auto"):
    tape = seed(w)
    stream = tests(w)
    raw = dial.replay(stream, tape, depth, backend)
    command, first = source(P, MARK, tape, len(stream))
    if raw.first != (None if first is None else 400*first+301):
        raise AssertionError(("alarm", command, first, raw))
    lengths = []
    for d, (archive, age) in enumerate(raw.recovered):
        q, slots = project(archive, age)
        if (q, slots) != padded.frame(P, archive, age):
            raise AssertionError(("direct path", d))
        if age != d or q or slots.replace("-", "") != seed(w):
            raise AssertionError(("generation", q, d, archive))
        lengths.append(3*len(w)+6)
        if first != d:
            later = walk(w)
            if not (2*len(w) <= len(later) <= 3*len(w)):
                raise AssertionError(("growth", d))
            w = later
    return Result(raw.backend, raw.patch, command, raw.first, raw.operands, tuple(lengths))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="11111100")
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    print(replay(args.word, args.depth, args.backend))
    if args.diagnostic:
        print(diagnostic(args.word, args.backend))
