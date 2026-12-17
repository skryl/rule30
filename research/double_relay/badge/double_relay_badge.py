"""All-tick self-timed queue head and empty reports from one Rule 30 column."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.mealy.double_relay_mealy import pairs
from research.double_relay.port.double_relay_port import intervention
from research.double_tape_pent.overview.double_tape_pent import install as seed, table, tape
from research.double_tape_pent.five_read.double_tape_pent_five_read import column, events
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.rule30.rule30 import Program, binary

ROWS = (
    (4, 3, 1, 0, 2),
    (4, 3, 1, 2, 0),
    (4, 3, 0, 1, 2),
    (2, 3, 4, 1, 0),
    (4, 0, 3, 2, 1),
    (1, 4, 3, 2, 0),
    (4, 0, 3, 1, 2),
    (2, 4, 3, 1, 0),
    (4, 2, 1, 0, 3),
    (3, 2, 1, 4, 0),
    (4, 2, 0, 1, 3),
    (3, 2, 4, 1, 0),
    (4, 2, 3, 0, 1),
    (1, 2, 3, 4, 0),
    (1, 2, 3, 4, 0),
    (4, 2, 3, 1, 0),
)


def label(mask, q):
    """Only 1110 needs to exchange two live labels."""
    return 7-q if mask == 14 and q in (3, 4) else q


def read(x, y):
    if x == 0:
        return None
    return int(y == (2, 3, 1, 0)[x-1])


def instructions(mask, move, following):
    row = ROWS[mask]
    return (tuple(range(5)), row,
            tuple(label(following, move[label(mask, row.index(y))]) for y in range(5)))


@dataclass(frozen=True)
class Book:
    """Each phase specifies four nonempty words and four successor labels.

    Index zero is reserved for the empty word. The program is used only
    for validating the local transitions against ordinary tag deletion.
    """
    tag: Program
    words: tuple[tuple[str, ...], ...]
    moves: tuple[tuple[int, ...], ...]

    def __post_init__(self):
        size = len(self.words)
        if not size or size != len(self.moves) or size % len(self.tag.rules):
            raise ValueError("period must be a positive multiple of the rule count")
        for words, move in zip(self.words, self.moves):
            if len(words) != 4 or not all(binary(w) for w in words):
                raise ValueError("expected four nonempty words")
            if len(move) != 4 or any(x not in range(5) for x in move):
                raise ValueError("expected four destinations")
        for i, (words, move) in enumerate(zip(self.words, self.moves)):
            appendant = self.tag.rules[i % len(self.tag.rules)]
            next_row = ("",)+self.words[(i+1) % size]
            for word, q in zip(words, move):
                if word[1:]+(appendant if word[0] == "1" else "") != next_row[q]:
                    raise ValueError(f"incorrect queue successor for phase {i} and word {word}")

    def mask(self, i):
        return int("".join(w[0] for w in self.words[i % len(self.words)]), 2)

    def passes(self, steps):
        yield table(range(5))
        for i in range(steps):
            move = (0,)+self.moves[i % len(self.moves)]
            for mapping in instructions(self.mask(i), move, self.mask(i+1)):
                yield table(mapping)


@lru_cache(maxsize=4)
def _tape(book, steps, backend):
    return tape(book.passes(steps), backend)


def install(book, q, steps, *, backend="auto"):
    if q not in range(5) or type(steps) is not int or steps <= 0:
        raise ValueError("expected one of five labels and a positive step count")
    return Installation(seed(_tape(book, steps, backend), label(book.mask(0), q)), 10, 3*steps)


def reports(samples):
    for t, x, y in pairs(events(samples)):
        yield t, read(x, y)


def observe(part, *, edit=None, backend="auto"):
    flip = None if edit is None else intervention(3*edit+1)
    return list(reports(column(part.row, part.end, flip=flip, backend=backend)))


CYCLE = Book(Program(("0", "10", "1")),
             (("01", "11", "10", "00"), ("1", "10", "00", "0"), ("10", "010", "0", "0")),
             ((1, 2, 3, 4), (1, 2, 3, 0), (1, 3, 0, 0)))


def demo(steps, lap=None, backend="auto"):
    for q in ((1,) if lap is not None else (1, 2, 3, 4)):
        part = install(CYCLE, q, steps, backend=backend)
        got = observe(part, edit=None if lap is None else 3*lap, backend=backend)
        text = "".join("-" if b is None else str(b) for t, b in got)
        yield CYCLE.words[0][q-1], text, next((t for t, b in got if b is None), None)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--steps", type=int, default=8)
    cli.add_argument("--lap", type=int)
    args = cli.parse_args()
    if args.lap is not None and not 0 <= 3*args.lap < args.steps:
        cli.error("the edit must occur in the observed prefix")
    for word, text, tick in demo(args.steps, args.lap):
        print("Input", word, "column", text, "first empty report", tick)
